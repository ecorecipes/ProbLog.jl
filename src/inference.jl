# Stratified ROBDD compilation, annotated disjunction encoding, exact WMC, and high-level API.

struct _CompiledRule
    var_node::Int32 # Int32(0) when prob == 1
    body::Vector{ProbAtom}
    is_neg_head::Bool
end

struct _CompiledADTarget
    body::Vector{ProbAtom}
    switch_node::Int32
end

struct _DeferredADContribution
    head::ProbAtom
    body::Vector{ProbAtom}
    switch_node::Int32
end

struct _CompiledProgram
    mgr::BDDManager
    var_probs::Vector{Rational{BigInt}}
    atom_bdd::Dict{ProbAtom, Int32}
    evidence_bdd::Int32
    has_evidence::Bool
    resolved_queries::Vector{ProbAtom}
    n_strata::Int
    n_ground_clauses::Int
    grounded::GroundedProgram
end

function _new_prob_var!(
        mgr::BDDManager,
        var_probs::Vector{Rational{BigInt}},
        p::Rational{BigInt},
    )::Int32
    node = bdd_var!(mgr)
    push!(var_probs, p)
    return node
end

function _compile_ad_switches!(
        mgr::BDDManager,
        var_probs::Vector{Rational{BigInt}},
        heads::Vector{Tuple{Rational{BigInt}, ProbAtom}},
    )::Vector{Tuple{ProbAtom, Int32}}
    remaining = one(Rational{BigInt})
    prefix_bdd = BDD_TRUE
    switches = Vector{Tuple{ProbAtom, Int32}}(undef, length(heads))

    for (i, (p, h)) in enumerate(heads)
        if p == 0
            switches[i] = (h, BDD_FALSE)
        elseif p == remaining
            # Exact conditional probability q_i = p / remaining == 1: no extra variable needed.
            switches[i] = (h, prefix_bdd)
            prefix_bdd = BDD_FALSE
            remaining = zero(Rational{BigInt})
        else
            q = p // remaining
            v = _new_prob_var!(mgr, var_probs, q)
            sw = bdd_and!(mgr, prefix_bdd, v)
            switches[i] = (h, sw)
            prefix_bdd = bdd_and!(mgr, prefix_bdd, bdd_not!(mgr, v))
            remaining -= p
        end
    end
    return switches
end

function _eval_body_bdd!(
        mgr::BDDManager,
        body::Vector{ProbAtom},
        atom_bdd::Dict{ProbAtom, Int32},
    )::Int32
    res = BDD_TRUE
    for lit in body
        pos = positive_atom(lit)
        b = get(atom_bdd, pos, BDD_FALSE)
        if lit.negated
            b = bdd_not!(mgr, b)
        end
        res = bdd_and!(mgr, res, b)
        res == BDD_FALSE && return BDD_FALSE
    end
    return res
end

function _compile_program(
        prog::ProbLogProgram;
        max_iterations::Int = 1000,
        max_bdd_nodes::Int = 500_000,
        max_ground_clauses::Int = 100_000,
    )::_CompiledProgram
    max_iterations >= 1 ||
        throw(ProbLogDomainError("max_iterations must be >= 1, got $(max_iterations)"))
    grounded = ground_program(prog; max_ground_clauses = max_ground_clauses)
    strat = grounded.stratification
    iv_map = grounded.interventions

    mgr = BDDManager(; max_nodes = max_bdd_nodes)
    var_probs = Rational{BigInt}[]

    atom_bdd = Dict{ProbAtom, Int32}()
    base_pos_bdd = Dict{ProbAtom, Int32}()
    base_neg_bdd = Dict{ProbAtom, Int32}()

    # Step 1: clamp causally intervened ground atoms deterministically.
    for (atom, val) in iv_map
        b = val ? BDD_TRUE : BDD_FALSE
        atom_bdd[atom] = b
        base_pos_bdd[atom] = b
    end

    n_strata = strat.max_stratum + 1
    stratum_atoms = [Set{ProbAtom}() for _ in 1:n_strata]
    rules_by_stratum = [Dict{ProbAtom, Vector{_CompiledRule}}() for _ in 1:n_strata]
    ads_same_stratum = [Dict{ProbAtom, Vector{_CompiledADTarget}}() for _ in 1:n_strata]
    ads_deferred = [_DeferredADContribution[] for _ in 1:n_strata]

    # Step 2: compile ground facts and index ground rules by stratum.
    for gc in grounded.clauses
        pos_h = positive_atom(gc.head)
        haskey(iv_map, pos_h) && continue
        s = strat.pred_stratum[pos_h.predicate]
        push!(stratum_atoms[s + 1], pos_h)

        if isempty(gc.body)
            gc.prob == 0 && continue
            contrib = gc.prob == 1 ? BDD_TRUE : _new_prob_var!(mgr, var_probs, gc.prob)
            if gc.head.negated
                prev = get(base_neg_bdd, pos_h, BDD_FALSE)
                base_neg_bdd[pos_h] = bdd_or!(mgr, prev, contrib)
            else
                prev = get(base_pos_bdd, pos_h, BDD_FALSE)
                base_pos_bdd[pos_h] = bdd_or!(mgr, prev, contrib)
            end
        else
            gc.prob == 0 && continue
            var_node = gc.prob == 1 ? Int32(0) : _new_prob_var!(mgr, var_probs, gc.prob)
            s_dict = rules_by_stratum[s + 1]
            rvec = get!(Vector{_CompiledRule}, s_dict, pos_h)
            push!(rvec, _CompiledRule(var_node, gc.body, gc.head.negated))
        end
    end

    # Step 3: compile switch variables for all ground annotated disjunctions up front.
    for gad in grounded.disjunctions
        switches = _compile_ad_switches!(mgr, var_probs, gad.heads)
        if isempty(gad.body)
            # Ground fact AD: body is unconditionally TRUE.
            for (h, sw) in switches
                haskey(iv_map, h) && continue
                s_h = strat.pred_stratum[h.predicate]
                push!(stratum_atoms[s_h + 1], h)
                sw == BDD_FALSE && continue
                prev = get(base_pos_bdd, h, BDD_FALSE)
                base_pos_bdd[h] = bdd_or!(mgr, prev, sw)
            end
        else
            ad_s = gad.stratum
            for (h, sw) in switches
                haskey(iv_map, h) && continue
                s_h = strat.pred_stratum[h.predicate]
                push!(stratum_atoms[s_h + 1], h)
                sw == BDD_FALSE && continue
                if s_h == ad_s
                    tdict = ads_same_stratum[ad_s + 1]
                    tvec = get!(Vector{_CompiledADTarget}, tdict, h)
                    push!(tvec, _CompiledADTarget(gad.body, sw))
                else
                    # s_h > ad_s: body converges by end of stratum ad_s.
                    push!(ads_deferred[ad_s + 1], _DeferredADContribution(h, gad.body, sw))
                end
            end
        end
    end

    # Step 4: strict stratum-by-stratum monotone ROBDD fixed-point compilation.
    for s in 0:strat.max_stratum
        atoms_s = sort!(collect(stratum_atoms[s + 1]); by = string)
        s_rules = rules_by_stratum[s + 1]
        s_ads = ads_same_stratum[s + 1]

        # Initialize each stratum atom from its base positive/negative facts.
        for a in atoms_s
            p_b = get(base_pos_bdd, a, BDD_FALSE)
            n_b = get(base_neg_bdd, a, BDD_FALSE)
            atom_bdd[a] = n_b == BDD_FALSE ? p_b : bdd_and!(mgr, p_b, bdd_not!(mgr, n_b))
        end

        has_rules_or_ads = !isempty(s_rules) || !isempty(s_ads)
        if has_rules_or_ads
            converged = false
            for _ in 1:max_iterations
                changed = false
                for a in atoms_s
                    old_b = get(atom_bdd, a, BDD_FALSE)
                    pos_b = get(base_pos_bdd, a, BDD_FALSE)
                    neg_b = get(base_neg_bdd, a, BDD_FALSE)

                    rvec = get(s_rules, a, nothing)
                    if rvec !== nothing
                        for rule in rvec
                            body_b = _eval_body_bdd!(mgr, rule.body, atom_bdd)
                            body_b == BDD_FALSE && continue
                            if rule.var_node != Int32(0)
                                body_b = bdd_and!(mgr, body_b, rule.var_node)
                            end
                            if rule.is_neg_head
                                neg_b = bdd_or!(mgr, neg_b, body_b)
                            else
                                pos_b = bdd_or!(mgr, pos_b, body_b)
                            end
                        end
                    end

                    tvec = get(s_ads, a, nothing)
                    if tvec !== nothing
                        for target in tvec
                            body_b = _eval_body_bdd!(mgr, target.body, atom_bdd)
                            body_b == BDD_FALSE && continue
                            contrib = bdd_and!(mgr, body_b, target.switch_node)
                            pos_b = bdd_or!(mgr, pos_b, contrib)
                        end
                    end

                    new_b = neg_b == BDD_FALSE ? pos_b :
                        bdd_and!(mgr, pos_b, bdd_not!(mgr, neg_b))
                    if new_b != old_b
                        atom_bdd[a] = new_b
                        changed = true
                    end
                end
                if !changed
                    converged = true
                    break
                end
            end
            converged || throw(
                ProbLogBudgetError(
                    :iterations,
                    max_iterations,
                    "Stratum $(s) failed to converge within $(max_iterations) fixed-point iterations",
                ),
            )
        end

        # Propagate converged AD bodies targeting strictly higher strata.
        for def in ads_deferred[s + 1]
            body_b = _eval_body_bdd!(mgr, def.body, atom_bdd)
            body_b == BDD_FALSE && continue
            contrib = bdd_and!(mgr, body_b, def.switch_node)
            prev = get(base_pos_bdd, def.head, BDD_FALSE)
            base_pos_bdd[def.head] = bdd_or!(mgr, prev, contrib)
        end
    end

    # Step 5: compile observational evidence conjunction.
    evidence_bdd = BDD_TRUE
    has_evidence = !isempty(prog.evidence)
    if has_evidence
        for (ev_atom, ev_val) in prog.evidence
            pos_ev = positive_atom(ev_atom)
            target_val = ev_atom.negated ? !ev_val : ev_val
            ev_node = get(atom_bdd, pos_ev, BDD_FALSE)
            lit_node = target_val ? ev_node : bdd_not!(mgr, ev_node)
            evidence_bdd = bdd_and!(mgr, evidence_bdd, lit_node)
            evidence_bdd == BDD_FALSE && break
        end
    end

    return _CompiledProgram(
        mgr,
        var_probs,
        atom_bdd,
        evidence_bdd,
        has_evidence,
        grounded.resolved_queries,
        n_strata,
        length(grounded.clauses) + length(grounded.disjunctions),
        grounded,
    )
end

function _build_weights(
        ::Type{T},
        var_probs::Vector{Rational{BigInt}},
    )::Tuple{Vector{T}, Vector{T}} where {T <: Real}
    n = length(var_probs)
    wt = Vector{T}(undef, n)
    wf = Vector{T}(undef, n)
    one_r = one(Rational{BigInt})
    for i in 1:n
        p = var_probs[i]
        wt[i] = convert(T, p)
        wf[i] = convert(T, one_r - p)
    end
    return wt, wf
end

function _exact_div(a::T, b::T)::T where {T <: Real}
    return a / b
end

function _exact_div(a::Rational{BigInt}, b::Rational{BigInt})::Rational{BigInt}
    return a // b
end

function _evaluate_compiled(::Type{T}, comp::_CompiledProgram)::ProbLogResult{T} where {T <: Real}
    wt, wf = _build_weights(T, comp.var_probs)

    if comp.has_evidence && comp.evidence_bdd == BDD_FALSE
        throw(
            ImpossibleEvidenceError(
                "Observed evidence conjunction is logically unsatisfiable (BDD_FALSE)",
            ),
        )
    end

    p_evidence = comp.has_evidence ?
        bdd_wmc(comp.mgr, comp.evidence_bdd, wt, wf) :
        one(T)

    if comp.has_evidence && !(p_evidence > zero(T))
        throw(
            ImpossibleEvidenceError(
                "Observed evidence conjunction has probability zero",
            ),
        )
    end

    queries = if !isempty(comp.resolved_queries)
        comp.resolved_queries
    else
        sort!(collect(keys(comp.atom_bdd)); by = string)
    end

    probs = Dict{ProbAtom, T}()
    for q in queries
        pos_q = positive_atom(q)
        q_node = get(comp.atom_bdd, pos_q, BDD_FALSE)
        if q.negated
            q_node = bdd_not!(comp.mgr, q_node)
        end
        if comp.has_evidence
            joint_node = bdd_and!(comp.mgr, q_node, comp.evidence_bdd)
            p_joint = bdd_wmc(comp.mgr, joint_node, wt, wf)
            probs[q] = _exact_div(p_joint, p_evidence)
        else
            probs[q] = bdd_wmc(comp.mgr, q_node, wt, wf)
        end
    end

    return ProbLogResult{T}(
        probs,
        p_evidence,
        length(comp.mgr.nodes),
        Int(comp.mgr.n_vars),
        comp.n_strata,
        comp.n_ground_clauses,
        T === Rational{BigInt},
    )
end

"""
    infer(prog::ProbLogProgram;
          exact::Bool = false,
          max_iterations::Int = 1000,
          max_bdd_nodes::Int = 500_000,
          max_ground_clauses::Int = 100_000) -> ProbLogResult

Perform exact stratified ROBDD weighted model counting on `prog`.

Returns a [`ProbLogResult`](@ref)`{Float64}` when `exact == false` or a
[`ProbLogResult`](@ref)`{Rational{BigInt}}` with zero rounding error when `exact == true`.

Throws:
- [`ProbLogSafetyError`](@ref) if a clause/query is not range-restricted or evidence/interventions are non-ground.
- [`UnstratifiableProbLogError`](@ref) if the predicate dependency graph contains a negative cycle.
- [`ImpossibleEvidenceError`](@ref) if the evidence conjunction is unsatisfiable or has probability zero.
- [`ProbLogBudgetError`](@ref) if grounding, BDD node, or fixed-point iteration limits are exceeded.
"""
function infer(
        prog::ProbLogProgram;
        exact::Bool = false,
        max_iterations::Int = 1000,
        max_bdd_nodes::Int = 500_000,
        max_ground_clauses::Int = 100_000,
    )
    comp = _compile_program(
        prog;
        max_iterations = max_iterations,
        max_bdd_nodes = max_bdd_nodes,
        max_ground_clauses = max_ground_clauses,
    )
    return exact ? _evaluate_compiled(Rational{BigInt}, comp) : _evaluate_compiled(Float64, comp)
end

function _prepare_query_program(
        prog::ProbLogProgram,
        evidence,
        interventions,
    )::ProbLogProgram
    p = prog
    if interventions !== nothing
        p = interventions isa Pair ? intervene(p, interventions) : intervene(p, interventions)
    end
    if evidence !== nothing
        p = evidence isa Pair ? with_evidence(p, evidence) : with_evidence(p, evidence)
    end
    return p
end

function _result_to_string_dict(res::ProbLogResult{T})::Dict{String, T} where {T <: Real}
    out = Dict{String, T}()
    for (atom, p) in res.probabilities
        out[string(atom)] = p
    end
    return out
end

"""
    problog_query(source_or_prog;
                  exact::Bool = false,
                  evidence = nothing,
                  interventions = nothing,
                  max_iterations::Int = 1000,
                  max_bdd_nodes::Int = 500_000,
                  max_ground_clauses::Int = 100_000) -> Dict{String, T}
    problog_query(source_or_prog, queries; ...) -> Dict{String, T}

Parse (if given a string) and evaluate a ProbLog program, returning a dictionary mapping
each queried atom's canonical string representation to its exact probability
(`Float64`, or `Rational{BigInt}` when `exact == true`).

Optional `evidence` and `interventions` keyword arguments accept a `Pair`, vector of
`Pair`s, or `Dict` of `atom => Bool`.
"""
function problog_query(
        prog::ProbLogProgram;
        exact::Bool = false,
        evidence = nothing,
        interventions = nothing,
        max_iterations::Int = 1000,
        max_bdd_nodes::Int = 500_000,
        max_ground_clauses::Int = 100_000,
    )
    p = _prepare_query_program(prog, evidence, interventions)
    res = infer(
        p;
        exact = exact,
        max_iterations = max_iterations,
        max_bdd_nodes = max_bdd_nodes,
        max_ground_clauses = max_ground_clauses,
    )
    return _result_to_string_dict(res)
end

function problog_query(
        source::AbstractString;
        exact::Bool = false,
        evidence = nothing,
        interventions = nothing,
        max_iterations::Int = 1000,
        max_bdd_nodes::Int = 500_000,
        max_ground_clauses::Int = 100_000,
    )
    prog = parse_problog(source)
    return problog_query(
        prog;
        exact = exact,
        evidence = evidence,
        interventions = interventions,
        max_iterations = max_iterations,
        max_bdd_nodes = max_bdd_nodes,
        max_ground_clauses = max_ground_clauses,
    )
end

function problog_query(
        prog::ProbLogProgram,
        queries::AbstractVector{<:Union{ProbAtom, AbstractString}};
        exact::Bool = false,
        evidence = nothing,
        interventions = nothing,
        max_iterations::Int = 1000,
        max_bdd_nodes::Int = 500_000,
        max_ground_clauses::Int = 100_000,
    )
    p = copy(prog)
    p.queries = ProbAtom[_as_atom(q) for q in queries]
    p.conditional_queries = ConditionalQuery[]
    return problog_query(
        p;
        exact = exact,
        evidence = evidence,
        interventions = interventions,
        max_iterations = max_iterations,
        max_bdd_nodes = max_bdd_nodes,
        max_ground_clauses = max_ground_clauses,
    )
end

function problog_query(
        source::AbstractString,
        queries::AbstractVector{<:Union{ProbAtom, AbstractString}};
        exact::Bool = false,
        evidence = nothing,
        interventions = nothing,
        max_iterations::Int = 1000,
        max_bdd_nodes::Int = 500_000,
        max_ground_clauses::Int = 100_000,
    )
    prog = parse_problog(source)
    return problog_query(
        prog,
        queries;
        exact = exact,
        evidence = evidence,
        interventions = interventions,
        max_iterations = max_iterations,
        max_bdd_nodes = max_bdd_nodes,
        max_ground_clauses = max_ground_clauses,
    )
end

# ─── Joint Distribution over Ground Atoms ─────────────────────────────────────

function _joint_dfs!(
        results::Vector{Tuple{Vector{Bool}, T}},
        mgr::BDDManager,
        atom_nodes::Vector{Int32},
        idx::Int,
        curr_bdd::Int32,
        prefix::Vector{Bool},
        wt::Vector{T},
        wf::Vector{T},
        p_evidence::T,
        has_evidence::Bool,
    ) where {T <: Real}
    curr_bdd == BDD_FALSE && return nothing
    if idx > length(atom_nodes)
        p_raw = bdd_wmc(mgr, curr_bdd, wt, wf)
        p = has_evidence ? _exact_div(p_raw, p_evidence) : p_raw
        if p > zero(T)
            push!(results, (copy(prefix), p))
        end
        return nothing
    end
    a_node = atom_nodes[idx]
    # Branch: atom = true
    prefix[idx] = true
    hi_bdd = bdd_and!(mgr, curr_bdd, a_node)
    _joint_dfs!(
        results, mgr, atom_nodes, idx + 1, hi_bdd, prefix, wt, wf, p_evidence, has_evidence,
    )
    # Branch: atom = false
    prefix[idx] = false
    lo_bdd = bdd_and!(mgr, curr_bdd, bdd_not!(mgr, a_node))
    _joint_dfs!(
        results, mgr, atom_nodes, idx + 1, lo_bdd, prefix, wt, wf, p_evidence, has_evidence,
    )
    return nothing
end

function _joint_distribution_typed(
        ::Type{T},
        comp::_CompiledProgram,
        atoms::Vector{ProbAtom},
    )::Vector{Tuple{Dict{ProbAtom, Bool}, T}} where {T <: Real}
    wt, wf = _build_weights(T, comp.var_probs)
    if comp.has_evidence && comp.evidence_bdd == BDD_FALSE
        throw(
            ImpossibleEvidenceError(
                "Observed evidence conjunction is logically unsatisfiable (BDD_FALSE)",
            ),
        )
    end
    p_evidence = comp.has_evidence ?
        bdd_wmc(comp.mgr, comp.evidence_bdd, wt, wf) :
        one(T)
    if comp.has_evidence && !(p_evidence > zero(T))
        throw(
            ImpossibleEvidenceError(
                "Observed evidence conjunction has probability zero",
            ),
        )
    end

    atom_nodes = Int32[get(comp.atom_bdd, a, BDD_FALSE) for a in atoms]
    raw_results = Tuple{Vector{Bool}, T}[]
    prefix = fill(false, length(atoms))
    start_bdd = comp.has_evidence ? comp.evidence_bdd : BDD_TRUE
    _joint_dfs!(
        raw_results,
        comp.mgr,
        atom_nodes,
        1,
        start_bdd,
        prefix,
        wt,
        wf,
        p_evidence,
        comp.has_evidence,
    )

    out = Vector{Tuple{Dict{ProbAtom, Bool}, T}}(undef, length(raw_results))
    for (k, (vals, p)) in enumerate(raw_results)
        d = Dict{ProbAtom, Bool}()
        for (i, a) in enumerate(atoms)
            d[a] = vals[i]
        end
        out[k] = (d, p)
    end
    return out
end

"""
    joint_distribution(prog::ProbLogProgram, atoms;
                       exact::Bool = false,
                       evidence = nothing,
                       interventions = nothing,
                       max_iterations::Int = 1000,
                       max_bdd_nodes::Int = 500_000,
                       max_ground_clauses::Int = 100_000)
        -> Vector{Tuple{Dict{ProbAtom, Bool}, T}}

Compute the exact joint probability distribution over all consistent truth assignments to
ground positive `atoms` (conditioned on `evidence` and under `interventions`).

Unsatisfiable truth assignments are pruned immediately during ROBDD traversal, and the
returned probabilities sum to `1` (`1//1` when `exact == true`).
"""
function joint_distribution(
        prog::ProbLogProgram,
        atoms::AbstractVector{<:Union{ProbAtom, AbstractString}};
        exact::Bool = false,
        evidence = nothing,
        interventions = nothing,
        max_iterations::Int = 1000,
        max_bdd_nodes::Int = 500_000,
        max_ground_clauses::Int = 100_000,
    )
    parsed = ProbAtom[]
    for raw in atoms
        a = _as_atom(raw)
        is_ground(a) ||
            throw(ProbLogSafetyError("joint_distribution atom must be ground, got $(a)"))
        a.negated &&
            throw(ProbLogDomainError("joint_distribution expects positive atoms, got $(a)"))
        push!(parsed, a)
    end
    allunique(parsed) ||
        throw(ProbLogDomainError("joint_distribution atoms must be distinct"))

    p = _prepare_query_program(prog, evidence, interventions)
    comp = _compile_program(
        p;
        max_iterations = max_iterations,
        max_bdd_nodes = max_bdd_nodes,
        max_ground_clauses = max_ground_clauses,
    )
    return exact ?
        _joint_distribution_typed(Rational{BigInt}, comp, parsed) :
        _joint_distribution_typed(Float64, comp, parsed)
end

# ─── Policy Scenario Comparison ───────────────────────────────────────────────

function _normalize_scenarios(scenarios)::Vector{Tuple{Symbol, Any}}
    out = Tuple{Symbol, Any}[]
    if scenarios isa NamedTuple
        for k in keys(scenarios)
            push!(out, (Symbol(k), getproperty(scenarios, k)))
        end
    elseif scenarios isa AbstractDict
        for (k, v) in scenarios
            push!(out, (Symbol(k), v))
        end
    elseif scenarios isa AbstractVector{<:Pair}
        for p in scenarios
            push!(out, (Symbol(first(p)), last(p)))
        end
    else
        throw(
            ProbLogDomainError(
                "scenarios must be a Vector{Pair}, NamedTuple, or AbstractDict; got $(typeof(scenarios))",
            ),
        )
    end
    isempty(out) && throw(ProbLogDomainError("scenarios must be non-empty"))
    allunique(first.(out)) ||
        throw(ProbLogDomainError("scenario names must be distinct"))
    return out
end

function _apply_scenario_spec(prog::ProbLogProgram, spec)::ProbLogProgram
    spec === nothing && return copy(prog)
    if spec isa Pair
        return intervene(prog, spec)
    elseif spec isa AbstractVector || spec isa AbstractDict
        isempty(spec) && return copy(prog)
        return intervene(prog, spec)
    else
        throw(
            ProbLogDomainError(
                "Each scenario intervention spec must be nothing, a Pair, a Vector{Pair}, or a Dict; got $(typeof(spec))",
            ),
        )
    end
end

function _compare_interventions_typed(
        ::Type{T},
        prog::ProbLogProgram,
        norm_scenarios::Vector{Tuple{Symbol, Any}},
        evidence,
        max_iterations::Int,
        max_bdd_nodes::Int,
        max_ground_clauses::Int,
    )::InterventionComparison{T} where {T <: Real}
    base_prog = evidence === nothing ? prog :
        (evidence isa Pair ? with_evidence(prog, evidence) : with_evidence(prog, evidence))

    n_scen = length(norm_scenarios)
    results = Vector{ProbLogResult{T}}(undef, n_scen)
    all_queries = ProbAtom[]
    seen_q = Set{ProbAtom}()

    for (i, (_, spec)) in enumerate(norm_scenarios)
        p_s = _apply_scenario_spec(base_prog, spec)
        comp = _compile_program(
            p_s;
            max_iterations = max_iterations,
            max_bdd_nodes = max_bdd_nodes,
            max_ground_clauses = max_ground_clauses,
        )
        res = _evaluate_compiled(T, comp)
        results[i] = res
        qs = !isempty(comp.resolved_queries) ? comp.resolved_queries :
            sort!(collect(keys(res.probabilities)); by = string)
        for q in qs
            if !(q in seen_q)
                push!(seen_q, q)
                push!(all_queries, q)
            end
        end
    end

    n_q = length(all_queries)
    mat = Matrix{T}(undef, n_scen, n_q)
    ev_probs = Vector{T}(undef, n_scen)
    for i in 1:n_scen
        ev_probs[i] = results[i].evidence_prob
        for j in 1:n_q
            mat[i, j] = get(results[i].probabilities, all_queries[j], zero(T))
        end
    end

    return InterventionComparison{T}(
        Symbol[first(s) for s in norm_scenarios],
        all_queries,
        mat,
        ev_probs,
        T === Rational{BigInt},
    )
end

"""
    compare_interventions(prog::ProbLogProgram, scenarios;
                          exact::Bool = false,
                          evidence = nothing,
                          max_iterations::Int = 1000,
                          max_bdd_nodes::Int = 500_000,
                          max_ground_clauses::Int = 100_000) -> InterventionComparison

Evaluate and compare `prog` across multiple named causal `do`-intervention scenarios.

`scenarios` may be a `Vector{Pair}`, `NamedTuple`, or `AbstractDict` mapping each scenario
name (`Symbol` or `String`) to `nothing` / `Pair[]` (baseline), a single `atom => Bool`
pair, or a collection of `atom => Bool` pairs.
"""
function compare_interventions(
        prog::ProbLogProgram,
        scenarios;
        exact::Bool = false,
        evidence = nothing,
        max_iterations::Int = 1000,
        max_bdd_nodes::Int = 500_000,
        max_ground_clauses::Int = 100_000,
    )
    norm_scenarios = _normalize_scenarios(scenarios)
    return exact ?
        _compare_interventions_typed(
            Rational{BigInt},
            prog,
            norm_scenarios,
            evidence,
            max_iterations,
            max_bdd_nodes,
            max_ground_clauses,
        ) :
        _compare_interventions_typed(
            Float64,
            prog,
            norm_scenarios,
            evidence,
            max_iterations,
            max_bdd_nodes,
            max_ground_clauses,
        )
end
