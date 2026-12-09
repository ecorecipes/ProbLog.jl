# Range-restriction safety checking, Tarjan SCC stratification, and stratified grounding.

# ─── Grounding & Stratification Result Types ──────────────────────────────────

"""
    StratificationResult

Result of predicate-level stratification via Tarjan's strongly connected components
algorithm (returned by [`stratify_program`](@ref)).

# Fields
- `pred_stratum::Dict{Symbol, Int}`: non-negative stratum index for every predicate.
- `max_stratum::Int`: largest stratum index (`>= 0`).
- `sccs::Vector{Vector{Symbol}}`: strongly connected components in topological order.
"""
struct StratificationResult
    pred_stratum::Dict{Symbol, Int}
    max_stratum::Int
    sccs::Vector{Vector{Symbol}}
end

struct _GroundClause
    prob::Rational{BigInt}
    head::ProbAtom
    body::Vector{ProbAtom}
end

struct _GroundDisjunction
    heads::Vector{Tuple{Rational{BigInt}, ProbAtom}}
    body::Vector{ProbAtom}
    stratum::Int
end

"""
    GroundedProgram

Output of [`ground_program`](@ref), containing all ground clauses and annotated
disjunctions (after causal `do`-surgery), resolved ground queries, stratification
metadata, and the grounded Herbrand base.
"""
struct GroundedProgram
    clauses::Vector{_GroundClause}
    disjunctions::Vector{_GroundDisjunction}
    resolved_queries::Vector{ProbAtom}
    stratification::StratificationResult
    interventions::Dict{ProbAtom, Bool}
    ground_atoms::Dict{Symbol, Set{ProbAtom}}
    known_atoms::Dict{Symbol, Set{ProbAtom}}
end

# ─── Range-Restriction Safety Check ───────────────────────────────────────────

function _collect_bound_vars(
        body::Vector{ProbAtom},
        constraints::Vector{ProbConstraint},
    )::Set{String}
    bound = Set{String}()
    for atom in body
        atom.negated && continue
        for arg in atom.args
            _is_variable(arg) && push!(bound, arg)
        end
    end
    # Propagate bindings through equality constraints X = constant or X = Y.
    changed = true
    while changed
        changed = false
        for con in constraints
            con.kind === :eq || continue
            lhs_var = _is_variable(con.lhs)
            rhs_var = _is_variable(con.rhs)
            if lhs_var && !(con.lhs in bound) && (!rhs_var || con.rhs in bound)
                push!(bound, con.lhs)
                changed = true
            elseif rhs_var && !(con.rhs in bound) && (!lhs_var || con.lhs in bound)
                push!(bound, con.rhs)
                changed = true
            end
        end
    end
    return bound
end

function _check_unit_safety(
        head_atoms::Vector{ProbAtom},
        body::Vector{ProbAtom},
        constraints::Vector{ProbConstraint},
        context_str::AbstractString,
    )
    bound = _collect_bound_vars(body, constraints)
    for h in head_atoms
        for arg in h.args
            if _is_variable(arg) && !(arg in bound)
                throw(
                    ProbLogSafetyError(
                        "Unsafe variable $(arg) in head of $(context_str): " *
                            "every head variable must be bound by a positive body literal or equality",
                    ),
                )
            end
        end
    end
    for atom in body
        atom.negated || continue
        for arg in atom.args
            if _is_variable(arg) && !(arg in bound)
                throw(
                    ProbLogSafetyError(
                        "Unsafe variable $(arg) in negated literal $(atom) of $(context_str): " *
                            "every variable in a negated literal must be positively bound",
                    ),
                )
            end
        end
    end
    for con in constraints
        if _is_variable(con.lhs) && !(con.lhs in bound)
            throw(
                ProbLogSafetyError(
                    "Unsafe variable $(con.lhs) in constraint ($(con)) of $(context_str)",
                ),
            )
        end
        if _is_variable(con.rhs) && !(con.rhs in bound)
            throw(
                ProbLogSafetyError(
                    "Unsafe variable $(con.rhs) in constraint ($(con)) of $(context_str)",
                ),
            )
        end
    end
    return nothing
end

function _check_program_safety(prog::ProbLogProgram)
    for clause in prog.clauses
        _check_unit_safety(
            ProbAtom[clause.head],
            clause.body,
            clause.constraints,
            string(clause),
        )
    end
    for ad in prog.disjunctions
        heads = ProbAtom[h for (_, h) in ad.heads]
        _check_unit_safety(heads, ad.body, ad.constraints, string(ad))
    end
    for cq in prog.conditional_queries
        _check_unit_safety(
            ProbAtom[cq.atom],
            cq.body,
            cq.constraints,
            string(cq),
        )
    end
    for (ev_atom, _) in prog.evidence
        is_ground(ev_atom) || throw(
            ProbLogSafetyError(
                "Evidence atom must be ground, got $(ev_atom)",
            ),
        )
    end
    for (iv_atom, _) in prog.interventions
        is_ground(iv_atom) || throw(
            ProbLogSafetyError(
                "Intervention atom must be ground, got $(iv_atom)",
            ),
        )
    end
    return nothing
end

# ─── Tarjan Strongly Connected Components & Stratification ────────────────────

mutable struct _TarjanState
    index::Int
    indices::Dict{Symbol, Int}
    lowlink::Dict{Symbol, Int}
    on_stack::Set{Symbol}
    stack::Vector{Symbol}
    sccs::Vector{Vector{Symbol}}
end

function _tarjan_visit!(
        state::_TarjanState,
        v::Symbol,
        adj::Dict{Symbol, Dict{Symbol, Bool}},
    )
    state.index += 1
    state.indices[v] = state.index
    state.lowlink[v] = state.index
    push!(state.stack, v)
    push!(state.on_stack, v)

    neighbors = get(adj, v, nothing)
    if neighbors !== nothing
        # Sort neighbor symbols for deterministic SCC ordering.
        for w in sort!(collect(keys(neighbors)))
            if !haskey(state.indices, w)
                _tarjan_visit!(state, w, adj)
                if state.lowlink[w] < state.lowlink[v]
                    state.lowlink[v] = state.lowlink[w]
                end
            elseif w in state.on_stack
                if state.indices[w] < state.lowlink[v]
                    state.lowlink[v] = state.indices[w]
                end
            end
        end
    end

    if state.lowlink[v] == state.indices[v]
        comp = Symbol[]
        while true
            w = pop!(state.stack)
            delete!(state.on_stack, w)
            push!(comp, w)
            w === v && break
        end
        push!(state.sccs, comp)
    end
    return nothing
end

function _find_cycle_path(
        start::Symbol,
        target::Symbol,
        comp_set::Set{Symbol},
        adj::Dict{Symbol, Dict{Symbol, Bool}},
    )::Vector{Symbol}
    start === target && return Symbol[start, start]
    parent = Dict{Symbol, Symbol}()
    queue = Symbol[start]
    visited = Set{Symbol}([start])
    found = false
    while !isempty(queue)
        curr = popfirst!(queue)
        neighbors = get(adj, curr, nothing)
        neighbors === nothing && continue
        for nxt in sort!(collect(keys(neighbors)))
            nxt in comp_set || continue
            if nxt === target
                parent[nxt] = curr
                found = true
                break
            end
            if !(nxt in visited)
                push!(visited, nxt)
                parent[nxt] = curr
                push!(queue, nxt)
            end
        end
        found && break
    end
    !found && return Symbol[target, start, target]
    path = Symbol[target]
    cur = target
    while cur !== start
        cur = parent[cur]
        pushfirst!(path, cur)
    end
    pushfirst!(path, target)
    return path
end

"""
    stratify_program(prog::ProbLogProgram) -> StratificationResult

Compute a strict predicate-level stratification of `prog` using Tarjan's strongly
connected components algorithm on the predicate dependency graph.

An edge `u -> v` (body predicate `u` to head predicate `v`) is marked negative whenever
`u` appears negated (`\\+u`) in the body or the rule head is inhibitory (`\\+v`).
If any strongly connected component contains a negative edge, throws
[`UnstratifiableProbLogError`](@ref).
"""
function stratify_program(prog::ProbLogProgram)::StratificationResult
    preds = Set{Symbol}()
    # adj[src][dst] = is_neg (true if any dependency src -> dst is negative)
    adj = Dict{Symbol, Dict{Symbol, Bool}}()

    for clause in prog.clauses
        dst = clause.head.predicate
        push!(preds, dst)
        head_neg = clause.head.negated
        for b in clause.body
            src = b.predicate
            push!(preds, src)
            is_neg = b.negated || head_neg
            nbrs = get!(Dict{Symbol, Bool}, adj, src)
            nbrs[dst] = get(nbrs, dst, false) || is_neg
        end
    end
    for ad in prog.disjunctions
        for (_, h) in ad.heads
            dst = h.predicate
            push!(preds, dst)
            for b in ad.body
                src = b.predicate
                push!(preds, src)
                nbrs = get!(Dict{Symbol, Bool}, adj, src)
                nbrs[dst] = get(nbrs, dst, false) || b.negated
            end
        end
    end
    for q in prog.queries
        push!(preds, q.predicate)
    end
    for cq in prog.conditional_queries
        push!(preds, cq.atom.predicate)
        for b in cq.body
            push!(preds, b.predicate)
        end
    end
    for (ev, _) in prog.evidence
        push!(preds, ev.predicate)
    end
    for (iv, _) in prog.interventions
        push!(preds, iv.predicate)
    end

    state = _TarjanState(
        0,
        Dict{Symbol, Int}(),
        Dict{Symbol, Int}(),
        Set{Symbol}(),
        Symbol[],
        Vector{Symbol}[],
    )
    for p in sort!(collect(preds))
        if !haskey(state.indices, p)
            _tarjan_visit!(state, p, adj)
        end
    end

    # Tarjan emits SCCs in reverse topological order; reverse so sources come first.
    sccs = reverse(state.sccs)
    scc_of = Dict{Symbol, Int}()
    for (cid, comp) in enumerate(sccs)
        for p in comp
            scc_of[p] = cid
        end
    end

    # Check for negative edges inside any SCC (including negative self-loops).
    for (cid, comp) in enumerate(sccs)
        comp_set = Set{Symbol}(comp)
        for u in comp
            nbrs = get(adj, u, nothing)
            nbrs === nothing && continue
            for (v, is_neg) in nbrs
                if is_neg && scc_of[v] == cid
                    cycle = _find_cycle_path(v, u, comp_set, adj)
                    throw(
                        UnstratifiableProbLogError(
                            cycle,
                            "Program contains a cycle through negation involving predicate :$(u)",
                        ),
                    )
                end
            end
        end
    end

    # Compute minimal stratum index for each SCC in topological order.
    scc_stratum = zeros(Int, length(sccs))
    for cid in 1:length(sccs)
        base = scc_stratum[cid]
        for u in sccs[cid]
            nbrs = get(adj, u, nothing)
            nbrs === nothing && continue
            for (v, is_neg) in nbrs
                dst_cid = scc_of[v]
                if dst_cid != cid
                    req = base + (is_neg ? 1 : 0)
                    if req > scc_stratum[dst_cid]
                        scc_stratum[dst_cid] = req
                    end
                end
            end
        end
    end

    pred_stratum = Dict{Symbol, Int}()
    max_s = 0
    for (cid, comp) in enumerate(sccs)
        s = scc_stratum[cid]
        s > max_s && (max_s = s)
        for p in comp
            pred_stratum[p] = s
        end
    end

    return StratificationResult(pred_stratum, max_s, sccs)
end

# ─── Substitution & Matching Helpers ──────────────────────────────────────────

function _try_match_atom(
        pattern::ProbAtom,
        fact::ProbAtom,
        subst::Dict{String, String},
    )::Union{Nothing, Dict{String, String}}
    length(pattern.args) == length(fact.args) || return nothing
    new_subst = copy(subst)
    for (p_arg, f_arg) in zip(pattern.args, fact.args)
        if _is_variable(p_arg)
            existing = get(new_subst, p_arg, nothing)
            if existing === nothing
                new_subst[p_arg] = f_arg
            elseif existing != f_arg
                return nothing
            end
        elseif p_arg != f_arg
            return nothing
        end
    end
    return new_subst
end

function _apply_subst(atom::ProbAtom, subst::Dict{String, String})::ProbAtom
    isempty(atom.args) && return atom
    new_args = Vector{String}(undef, length(atom.args))
    for (i, a) in enumerate(atom.args)
        new_args[i] = get(subst, a, a)
    end
    return ProbAtom(atom.predicate, new_args, atom.negated)
end

function _apply_eq_constraints(
        substs::Vector{Dict{String, String}},
        constraints::Vector{ProbConstraint},
    )::Vector{Dict{String, String}}
    has_eq = any(c -> c.kind === :eq, constraints)
    !has_eq && return substs

    current = substs
    # Repeat until equality chain bindings stabilize.
    changed = true
    while changed
        changed = false
        next_subs = Dict{String, String}[]
        for subst in current
            ok = true
            s_work = copy(subst)
            for con in constraints
                con.kind === :eq || continue
                v1 = _is_variable(con.lhs) ? get(s_work, con.lhs, nothing) : con.lhs
                v2 = _is_variable(con.rhs) ? get(s_work, con.rhs, nothing) : con.rhs
                if v1 === nothing && v2 === nothing
                    continue
                elseif v1 === nothing
                    s_work[con.lhs] = v2::String
                    changed = true
                elseif v2 === nothing
                    s_work[con.rhs] = v1::String
                    changed = true
                elseif v1 != v2
                    ok = false
                    break
                end
            end
            ok && push!(next_subs, s_work)
        end
        current = next_subs
        isempty(current) && return current
    end
    return current
end

function _filter_neq_constraints(
        substs::Vector{Dict{String, String}},
        constraints::Vector{ProbConstraint},
    )::Vector{Dict{String, String}}
    has_neq = any(c -> c.kind === :neq, constraints)
    !has_neq && return substs
    filtered = Dict{String, String}[]
    for subst in substs
        ok = true
        for con in constraints
            con.kind === :neq || continue
            v1 = _is_variable(con.lhs) ? get(subst, con.lhs, con.lhs) : con.lhs
            v2 = _is_variable(con.rhs) ? get(subst, con.rhs, con.rhs) : con.rhs
            if v1 == v2
                ok = false
                break
            end
        end
        ok && push!(filtered, subst)
    end
    return filtered
end

function _find_body_substitutions(
        body::Vector{ProbAtom},
        constraints::Vector{ProbConstraint},
        ground_atoms::Dict{Symbol, Set{ProbAtom}},
    )::Vector{Dict{String, String}}
    substs = Dict{String, String}[Dict{String, String}()]
    for atom in body
        atom.negated && continue
        facts_set = get(ground_atoms, atom.predicate, nothing)
        facts_set === nothing && return Dict{String, String}[]
        isempty(facts_set) && return Dict{String, String}[]
        facts = sort!(collect(facts_set); by = string)
        next_subs = Dict{String, String}[]
        for subst in substs
            for fact in facts
                m = _try_match_atom(atom, fact, subst)
                m !== nothing && push!(next_subs, m)
            end
        end
        substs = next_subs
        isempty(substs) && return substs
    end
    substs = _apply_eq_constraints(substs, constraints)
    isempty(substs) && return substs
    substs = _filter_neq_constraints(substs, constraints)
    return substs
end

function _ordered_vars(
        heads::Vector{ProbAtom},
        body::Vector{ProbAtom},
        constraints::Vector{ProbConstraint},
    )::Vector{String}
    vars = Set{String}()
    for h in heads
        for a in h.args
            _is_variable(a) && push!(vars, a)
        end
    end
    for b in body
        for a in b.args
            _is_variable(a) && push!(vars, a)
        end
    end
    for c in constraints
        _is_variable(c.lhs) && push!(vars, c.lhs)
        _is_variable(c.rhs) && push!(vars, c.rhs)
    end
    return sort!(collect(vars))
end

function _subst_key(vars::Vector{String}, subst::Dict{String, String})::Vector{String}
    return String[get(subst, v, "") for v in vars]
end

function _build_intervention_map(prog::ProbLogProgram)::Dict{ProbAtom, Bool}
    iv_map = Dict{ProbAtom, Bool}()
    for (raw_atom, raw_val) in prog.interventions
        is_ground(raw_atom) || throw(
            ProbLogSafetyError("Intervention atom must be ground, got $(raw_atom)"),
        )
        pos = positive_atom(raw_atom)
        val = raw_atom.negated ? !raw_val : raw_val
        if haskey(iv_map, pos) && iv_map[pos] != val
            throw(
                ProbLogDomainError(
                    "Conflicting causal interventions for atom $(pos)",
                ),
            )
        end
        iv_map[pos] = val
    end
    return iv_map
end

function _ad_body_stratum(
        ad::AnnotatedDisjunction,
        pred_stratum::Dict{Symbol, Int},
    )::Int
    isempty(ad.body) && return 0
    s = 0
    for b in ad.body
        req = pred_stratum[b.predicate] + (b.negated ? 1 : 0)
        req > s && (s = req)
    end
    return s
end

function _record_known!(known_atoms::Dict{Symbol, Set{ProbAtom}}, atom::ProbAtom)
    pos = positive_atom(atom)
    pset = get!(Set{ProbAtom}, known_atoms, pos.predicate)
    push!(pset, pos)
    return nothing
end

function _record_ground!(
        ground_atoms::Dict{Symbol, Set{ProbAtom}},
        known_atoms::Dict{Symbol, Set{ProbAtom}},
        atom::ProbAtom,
    )::Bool
    pos = positive_atom(atom)
    _record_known!(known_atoms, pos)
    pset = get!(Set{ProbAtom}, ground_atoms, pos.predicate)
    if !(pos in pset)
        push!(pset, pos)
        return true
    end
    return false
end

function _check_ground_budget(count::Int, limit::Int)
    if count > limit
        throw(
            ProbLogBudgetError(
                :ground_clauses,
                limit,
                "Grounding exceeded maximum of $(limit) ground clauses/disjunctions",
            ),
        )
    end
    return nothing
end

"""
    ground_program(prog::ProbLogProgram; max_ground_clauses::Int = 100_000) -> GroundedProgram

Validate range-restriction safety and stratification of `prog`, apply causal `do`-surgery
for `prog.interventions`, ground all clauses and annotated disjunctions stratum by stratum
to fixed point, and resolve all queries and conditional queries against the full grounded
Herbrand base.
"""
function ground_program(
        prog::ProbLogProgram;
        max_ground_clauses::Int = 100_000,
    )::GroundedProgram
    max_ground_clauses >= 1 || throw(
        ProbLogDomainError("max_ground_clauses must be >= 1, got $(max_ground_clauses)"),
    )
    _check_program_safety(prog)
    strat = stratify_program(prog)
    iv_map = _build_intervention_map(prog)

    ground_atoms = Dict{Symbol, Set{ProbAtom}}()
    known_atoms = Dict{Symbol, Set{ProbAtom}}()

    # Seed Herbrand base with true causal interventions; record false ones as known.
    for (atom, val) in iv_map
        if val
            _record_ground!(ground_atoms, known_atoms, atom)
        else
            _record_known!(known_atoms, atom)
        end
    end

    # Partition source clauses and disjunctions by stratum with stable source indices.
    n_strata = strat.max_stratum + 1
    clauses_by_stratum = [Tuple{Int, ProbClause, Vector{String}}[] for _ in 1:n_strata]
    for (idx, cl) in enumerate(prog.clauses)
        s = strat.pred_stratum[cl.head.predicate]
        vars = _ordered_vars(ProbAtom[cl.head], cl.body, cl.constraints)
        push!(clauses_by_stratum[s + 1], (idx, cl, vars))
    end

    ads_by_stratum = [Tuple{Int, AnnotatedDisjunction, Vector{String}, Int}[] for _ in 1:n_strata]
    for (idx, ad) in enumerate(prog.disjunctions)
        s = _ad_body_stratum(ad, strat.pred_stratum)
        heads = ProbAtom[h for (_, h) in ad.heads]
        vars = _ordered_vars(heads, ad.body, ad.constraints)
        push!(ads_by_stratum[s + 1], (idx, ad, vars, s))
    end

    ground_clauses = _GroundClause[]
    ground_ads = _GroundDisjunction[]
    seen_clause_insts = Set{Tuple{Int, Vector{String}}}()
    seen_ad_insts = Set{Tuple{Int, Vector{String}}}()

    # Ground strictly stratum by stratum.
    for s in 0:strat.max_stratum
        s_clauses = clauses_by_stratum[s + 1]
        s_ads = ads_by_stratum[s + 1]

        changed = true
        while changed
            changed = false

            for (c_idx, cl, vars) in s_clauses
                substs = _find_body_substitutions(cl.body, cl.constraints, ground_atoms)
                for subst in substs
                    key = (c_idx, _subst_key(vars, subst))
                    key in seen_clause_insts && continue
                    push!(seen_clause_insts, key)

                    g_head = _apply_subst(cl.head, subst)
                    pos_head = positive_atom(g_head)
                    _record_known!(known_atoms, pos_head)

                    # Causal surgery: remove incoming clauses defining an intervened atom.
                    haskey(iv_map, pos_head) && continue

                    g_body = ProbAtom[_apply_subst(b, subst) for b in cl.body]
                    push!(ground_clauses, _GroundClause(cl.prob, g_head, g_body))
                    _check_ground_budget(
                        length(ground_clauses) + length(ground_ads),
                        max_ground_clauses,
                    )

                    if cl.prob > 0 && !g_head.negated
                        if _record_ground!(ground_atoms, known_atoms, pos_head)
                            changed = true
                        end
                    end
                end
            end

            for (ad_idx, ad, vars, ad_s) in s_ads
                substs = _find_body_substitutions(ad.body, ad.constraints, ground_atoms)
                for subst in substs
                    key = (ad_idx, _subst_key(vars, subst))
                    key in seen_ad_insts && continue
                    push!(seen_ad_insts, key)

                    g_heads = Tuple{Rational{BigInt}, ProbAtom}[
                        (p, _apply_subst(h, subst)) for (p, h) in ad.heads
                    ]
                    g_body = ProbAtom[_apply_subst(b, subst) for b in ad.body]
                    push!(ground_ads, _GroundDisjunction(g_heads, g_body, ad_s))
                    _check_ground_budget(
                        length(ground_clauses) + length(ground_ads),
                        max_ground_clauses,
                    )

                    for (p, gh) in g_heads
                        _record_known!(known_atoms, gh)
                        haskey(iv_map, gh) && continue
                        if p > 0
                            if _record_ground!(ground_atoms, known_atoms, gh)
                                if strat.pred_stratum[gh.predicate] == s
                                    changed = true
                                end
                            end
                        end
                    end
                end
            end
        end
    end

    # Resolve all explicit queries and post-grounding conditional queries.
    resolved_queries = ProbAtom[]
    seen_queries = Set{ProbAtom}()

    for q in prog.queries
        if is_ground(q)
            if !(q in seen_queries)
                push!(seen_queries, q)
                push!(resolved_queries, q)
            end
        else
            pos_q = positive_atom(q)
            candidates = get(known_atoms, pos_q.predicate, nothing)
            if candidates !== nothing
                for cand in sort!(collect(candidates); by = string)
                    if _try_match_atom(pos_q, cand, Dict{String, String}()) !== nothing
                        gq = q.negated ? negate_atom(cand) : cand
                        if !(gq in seen_queries)
                            push!(seen_queries, gq)
                            push!(resolved_queries, gq)
                        end
                    end
                end
            end
        end
    end

    for cq in prog.conditional_queries
        substs = _find_body_substitutions(cq.body, cq.constraints, ground_atoms)
        ground_qs = ProbAtom[_apply_subst(cq.atom, subst) for subst in substs]
        for gq in sort!(ground_qs; by = string)
            if !(gq in seen_queries)
                push!(seen_queries, gq)
                push!(resolved_queries, gq)
            end
        end
    end

    return GroundedProgram(
        ground_clauses,
        ground_ads,
        resolved_queries,
        strat,
        iv_map,
        ground_atoms,
        known_atoms,
    )
end
