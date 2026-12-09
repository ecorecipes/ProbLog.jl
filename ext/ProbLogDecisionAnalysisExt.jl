module ProbLogDecisionAnalysisExt

using DecisionAnalysis: DecisionProblem, FiniteBelief, PayoffTable
using ProbLog: ProbAtom, ProbLogDomainError, ProbLogProgram, ProbLogSafetyError,
    ImpossibleEvidenceError, _apply_scenario_spec, _as_atom, _compile_program,
    _normalize_scenarios, _normalize_truth_pairs, _parse_decimal_rational, bdd_and!,
    bdd_not!, bdd_wmc, BDD_FALSE, BDD_TRUE, infer, intervene, is_ground,
    joint_distribution, positive_atom, with_evidence

function _to_exact_real(x::Rational)::Rational{BigInt}
    return Rational{BigInt}(BigInt(numerator(x)), BigInt(denominator(x)))
end

function _to_exact_real(x::Integer)::Rational{BigInt}
    return Rational{BigInt}(BigInt(x), BigInt(1))
end

function _to_exact_real(x::AbstractFloat)::Rational{BigInt}
    isfinite(x) || throw(ProbLogDomainError("Utility or cost must be finite, got $(x)"))
    x == 0 && return zero(Rational{BigInt})
    return _parse_decimal_rational(string(Float64(x)))
end

function _to_exact_real(x::Real)::Rational{BigInt}
    return _to_exact_real(Float64(x))
end

function _coerce_scalar(::Type{Rational{BigInt}}, x::Real)::Rational{BigInt}
    return _to_exact_real(x)
end

function _coerce_scalar(::Type{Float64}, x::Real)::Float64
    v = Float64(x)
    isfinite(v) || throw(ProbLogDomainError("Utility or cost must be finite, got $(x)"))
    return v
end

function _normalize_costs(::Type{T}, action_syms::Vector{Symbol}, action_costs)::Vector{T} where {T <: Real}
    costs = zeros(T, length(action_syms))
    action_costs === nothing && return costs
    cost_dict = Dict{Symbol, T}()
    if action_costs isa NamedTuple
        for k in keys(action_costs)
            cost_dict[Symbol(k)] = _coerce_scalar(T, getproperty(action_costs, k))
        end
    elseif action_costs isa AbstractDict
        for (k, v) in action_costs
            cost_dict[Symbol(k)] = _coerce_scalar(T, v)
        end
    elseif action_costs isa AbstractVector{<:Pair}
        for p in action_costs
            cost_dict[Symbol(first(p))] = _coerce_scalar(T, last(p))
        end
    else
        throw(
            ProbLogDomainError(
                "action_costs must be nothing, a Vector{Pair}, NamedTuple, or AbstractDict",
            ),
        )
    end
    for (i, a) in enumerate(action_syms)
        costs[i] = get(cost_dict, a, zero(T))
    end
    return costs
end

function _parse_additive_utilities(::Type{T}, spec)::Vector{Tuple{ProbAtom, T}} where {T <: Real}
    items = Tuple{ProbAtom, T}[]
    if spec isa NamedTuple
        for k in keys(spec)
            a = _as_atom(String(k))
            is_ground(a) || throw(ProbLogSafetyError("Utility atom must be ground, got $(a)"))
            push!(items, (a, _coerce_scalar(T, getproperty(spec, k))))
        end
    elseif spec isa AbstractDict
        for (k, v) in spec
            a = k isa Symbol ? _as_atom(String(k)) : _as_atom(k)
            is_ground(a) || throw(ProbLogSafetyError("Utility atom must be ground, got $(a)"))
            push!(items, (a, _coerce_scalar(T, v)))
        end
    elseif spec isa AbstractVector{<:Pair}
        for p in spec
            k = first(p)
            a = k isa Symbol ? _as_atom(String(k)) : _as_atom(k)
            is_ground(a) || throw(ProbLogSafetyError("Utility atom must be ground, got $(a)"))
            push!(items, (a, _coerce_scalar(T, last(p))))
        end
    else
        throw(
            ProbLogDomainError(
                "outcome_utilities must be an atom=>utility mapping or (outcome_atoms, util_fn) tuple",
            ),
        )
    end
    isempty(items) && throw(ProbLogDomainError("outcome_utilities must be non-empty"))
    return items
end

function _collect_intervened_atoms(actions::Vector{Tuple{Symbol, Any}})::Set{ProbAtom}
    targets = Set{ProbAtom}()
    for (_, spec) in actions
        spec === nothing && continue
        if spec isa Pair
            push!(targets, positive_atom(_as_atom(first(spec))))
        elseif spec isa AbstractVector || spec isa AbstractDict
            for (a, _) in _normalize_truth_pairs(spec)
                push!(targets, positive_atom(a))
            end
        end
    end
    return targets
end

function _discover_exogenous_root_atoms(
        prog::ProbLogProgram,
        intervened_targets::Set{ProbAtom},
    )::Vector{ProbAtom}
    # Atoms that appear as rule heads or AD heads are endogenous; exclude them.
    endogenous = Set{ProbAtom}()
    for cl in prog.clauses
        if !isempty(cl.body) || cl.head.negated
            is_ground(cl.head) && push!(endogenous, positive_atom(cl.head))
        end
    end
    for ad in prog.disjunctions
        for (_, h) in ad.heads
            is_ground(h) && push!(endogenous, positive_atom(h))
        end
    end
    ev_atoms = Set{ProbAtom}(positive_atom(a) for (a, _) in prog.evidence if is_ground(a))
    iv_atoms = Set{ProbAtom}(positive_atom(a) for (a, _) in prog.interventions if is_ground(a))

    fact_counts = Dict{ProbAtom, Int}()
    candidates = Set{ProbAtom}()
    for cl in prog.clauses
        isempty(cl.body) || continue
        is_ground(cl.head) || continue
        cl.head.negated && continue
        pos = positive_atom(cl.head)
        fact_counts[pos] = get(fact_counts, pos, 0) + 1
        if cl.prob > 0 && cl.prob < 1
            push!(candidates, pos)
        end
    end

    exog = ProbAtom[]
    for a in sort!(collect(candidates); by = string)
        a in endogenous && continue
        a in intervened_targets && continue
        a in ev_atoms && continue
        a in iv_atoms && continue
        # Require single clean root fact definition (not composite OR of multiple facts).
        get(fact_counts, a, 0) == 1 || continue
        push!(exog, a)
    end
    return exog
end

function _state_label(atoms::Vector{ProbAtom}, assignment::Dict{ProbAtom, Bool})::Symbol
    if length(atoms) == 1
        a = atoms[1]
        base = replace(string(a), r"[^a-zA-Z0-9_]" => "_")
        return Symbol(base, assignment[a] ? "_true" : "_false")
    end
    parts = String[]
    for a in atoms
        base = replace(string(a), r"[^a-zA-Z0-9_]" => "_")
        push!(parts, string(base, "_", assignment[a] ? "T" : "F"))
    end
    return Symbol(join(parts, "__"))
end

function _build_states_from_atoms(
        ::Type{T},
        base_prog::ProbLogProgram,
        state_atoms::Vector{ProbAtom};
        max_iterations::Int,
        max_bdd_nodes::Int,
        max_ground_clauses::Int,
    )::Tuple{Vector{Symbol}, Vector{T}, Vector{Vector{Pair{ProbAtom, Bool}}}} where {T <: Real}
    jd = joint_distribution(
        base_prog,
        state_atoms;
        exact = (T === Rational{BigInt}),
        max_iterations = max_iterations,
        max_bdd_nodes = max_bdd_nodes,
        max_ground_clauses = max_ground_clauses,
    )
    labels = Vector{Symbol}(undef, length(jd))
    probs = Vector{T}(undef, length(jd))
    ev_lists = Vector{Vector{Pair{ProbAtom, Bool}}}(undef, length(jd))
    for (i, (assign, p)) in enumerate(jd)
        labels[i] = _state_label(state_atoms, assign)
        probs[i] = p
        ev_lists[i] = Pair{ProbAtom, Bool}[a => assign[a] for a in state_atoms]
    end
    return labels, probs, ev_lists
end

function _normalize_state_condition(spec)::Vector{Pair{ProbAtom, Bool}}
    if spec isa Pair
        return Pair{ProbAtom, Bool}[_as_atom(first(spec)) => Bool(last(spec))]
    elseif spec isa AbstractVector || spec isa AbstractDict
        return Pair{ProbAtom, Bool}[a => v for (a, v) in _normalize_truth_pairs(spec)]
    else
        throw(
            ProbLogDomainError(
                "Named state condition must be a Pair, Vector{Pair}, or Dict; got $(typeof(spec))",
            ),
        )
    end
end

function _build_states_from_named_conditions(
        ::Type{T},
        base_prog::ProbLogProgram,
        named_states;
        max_iterations::Int,
        max_bdd_nodes::Int,
        max_ground_clauses::Int,
    )::Tuple{Vector{Symbol}, Vector{T}, Vector{Vector{Pair{ProbAtom, Bool}}}} where {T <: Real}
    comp = _compile_program(
        base_prog;
        max_iterations = max_iterations,
        max_bdd_nodes = max_bdd_nodes,
        max_ground_clauses = max_ground_clauses,
    )
    n_vars = length(comp.var_probs)
    wt = Vector{T}(undef, n_vars)
    wf = Vector{T}(undef, n_vars)
    for i in 1:n_vars
        wt[i] = T === Rational{BigInt} ? comp.var_probs[i] : Float64(comp.var_probs[i])
        wf[i] = T === Rational{BigInt} ? (one(Rational{BigInt}) - comp.var_probs[i]) :
            Float64(one(Rational{BigInt}) - comp.var_probs[i])
    end

    if comp.has_evidence && comp.evidence_bdd == BDD_FALSE
        throw(
            ImpossibleEvidenceError(
                "Observed evidence conjunction is logically unsatisfiable (BDD_FALSE)",
            ),
        )
    end
    p_ev = comp.has_evidence ? bdd_wmc(comp.mgr, comp.evidence_bdd, wt, wf) : one(T)
    if comp.has_evidence && !(p_ev > zero(T))
        throw(
            ImpossibleEvidenceError(
                "Observed evidence conjunction has probability zero",
            ),
        )
    end
    base_bdd = comp.has_evidence ? comp.evidence_bdd : BDD_TRUE

    labels = Symbol[]
    probs = T[]
    ev_lists = Vector{Pair{ProbAtom, Bool}}[]
    state_bdds = Int32[]

    for p in named_states
        lbl = Symbol(first(p))
        cond = _normalize_state_condition(last(p))
        sbdd = base_bdd
        for (a, val) in cond
            pos = positive_atom(a)
            tval = a.negated ? !val : val
            node = get(comp.atom_bdd, pos, BDD_FALSE)
            lit = tval ? node : bdd_not!(comp.mgr, node)
            sbdd = bdd_and!(comp.mgr, sbdd, lit)
        end
        p_raw = bdd_wmc(comp.mgr, sbdd, wt, wf)
        p_s = comp.has_evidence ?
            (T === Rational{BigInt} ? p_raw // p_ev : p_raw / p_ev) : p_raw
        if !(p_s > zero(T))
            throw(
                ImpossibleEvidenceError(
                    "Named state :$(lbl) has probability zero under the program and evidence",
                ),
            )
        end
        push!(labels, lbl)
        push!(probs, p_s)
        push!(ev_lists, cond)
        push!(state_bdds, sbdd)
    end

    # Verify pairwise mutual exclusivity and exhaustive probability sum == 1.
    for i in 1:length(state_bdds), j in (i + 1):length(state_bdds)
        overlap = bdd_and!(comp.mgr, state_bdds[i], state_bdds[j])
        if overlap != BDD_FALSE
            throw(
                ProbLogDomainError(
                    "Named states :$(labels[i]) and :$(labels[j]) are not mutually exclusive",
                ),
            )
        end
    end
    total = sum(probs)
    tol = T === Rational{BigInt} ? zero(Rational{BigInt}) : 1.0e-8
    if abs(total - one(T)) > tol
        throw(
            ProbLogDomainError(
                "Named state probabilities sum to $(total), expected 1",
            ),
        )
    end
    return labels, probs, ev_lists
end

function _expected_utility_for_cell(
        ::Type{T},
        prog_cell::ProbLogProgram,
        outcome_utilities;
        max_iterations::Int,
        max_bdd_nodes::Int,
        max_ground_clauses::Int,
    )::T where {T <: Real}
    if outcome_utilities isa Tuple && length(outcome_utilities) == 2 &&
            outcome_utilities[2] isa Function
        raw_atoms, util_fn = outcome_utilities
        jd = joint_distribution(
            prog_cell,
            raw_atoms;
            exact = (T === Rational{BigInt}),
            max_iterations = max_iterations,
            max_bdd_nodes = max_bdd_nodes,
            max_ground_clauses = max_ground_clauses,
        )
        eu = zero(T)
        for (world, p) in jd
            u = _coerce_scalar(T, util_fn(world))
            eu += u * p
        end
        return eu
    end

    add_utils = _parse_additive_utilities(T, outcome_utilities)
    p_q = copy(prog_cell)
    p_q.queries = ProbAtom[first(item) for item in add_utils]
    p_q.conditional_queries = empty(p_q.conditional_queries)
    res = infer(
        p_q;
        exact = (T === Rational{BigInt}),
        max_iterations = max_iterations,
        max_bdd_nodes = max_bdd_nodes,
        max_ground_clauses = max_ground_clauses,
    )
    eu = zero(T)
    for (atom, u) in add_utils
        eu += u * res.probabilities[atom]
    end
    return eu
end

function _problog_decision_problem_typed(
        ::Type{T},
        prog::ProbLogProgram,
        actions,
        outcome_utilities;
        evidence = nothing,
        states = nothing,
        action_costs = nothing,
        baseline = nothing,
        max_auto_state_vars::Int = 8,
        max_iterations::Int = 1000,
        max_bdd_nodes::Int = 500_000,
        max_ground_clauses::Int = 100_000,
    ) where {T <: Real}
    norm_actions = _normalize_scenarios(actions)
    action_syms = Symbol[first(a) for a in norm_actions]
    costs = _normalize_costs(T, action_syms, action_costs)

    base_prog = evidence === nothing ? copy(prog) :
        (evidence isa Pair ? with_evidence(prog, evidence) : with_evidence(prog, evidence))

    state_labels = Symbol[]
    state_probs = T[]
    state_ev_lists = Vector{Pair{ProbAtom, Bool}}[]

    if states === nothing
        iv_targets = _collect_intervened_atoms(norm_actions)
        exog = _discover_exogenous_root_atoms(base_prog, iv_targets)
        if !isempty(exog) && length(exog) <= max_auto_state_vars
            state_labels, state_probs, state_ev_lists = _build_states_from_atoms(
                T,
                base_prog,
                exog;
                max_iterations = max_iterations,
                max_bdd_nodes = max_bdd_nodes,
                max_ground_clauses = max_ground_clauses,
            )
        else
            state_labels = Symbol[:world]
            state_probs = T[one(T)]
            state_ev_lists = Vector{Pair{ProbAtom, Bool}}[Pair{ProbAtom, Bool}[]]
        end
    elseif states isa AbstractVector{<:Pair}
        state_labels, state_probs, state_ev_lists = _build_states_from_named_conditions(
            T,
            base_prog,
            states;
            max_iterations = max_iterations,
            max_bdd_nodes = max_bdd_nodes,
            max_ground_clauses = max_ground_clauses,
        )
    elseif states isa AbstractVector{<:Union{ProbAtom, AbstractString}}
        s_atoms = ProbAtom[_as_atom(a) for a in states]
        state_labels, state_probs, state_ev_lists = _build_states_from_atoms(
            T,
            base_prog,
            s_atoms;
            max_iterations = max_iterations,
            max_bdd_nodes = max_bdd_nodes,
            max_ground_clauses = max_ground_clauses,
        )
    else
        throw(
            ProbLogDomainError(
                "states must be nothing, a vector of state atoms, or a vector of label => condition pairs",
            ),
        )
    end

    na = length(norm_actions)
    ns = length(state_labels)
    Q = Matrix{T}(undef, na, ns)

    for (i, (_, act_spec)) in enumerate(norm_actions)
        p_act = _apply_scenario_spec(base_prog, act_spec)
        for j in 1:ns
            p_cell = isempty(state_ev_lists[j]) ? p_act :
                with_evidence(p_act, state_ev_lists[j])
            eu = _expected_utility_for_cell(
                T,
                p_cell,
                outcome_utilities;
                max_iterations = max_iterations,
                max_bdd_nodes = max_bdd_nodes,
                max_ground_clauses = max_ground_clauses,
            )
            Q[i, j] = eu - costs[i]
        end
    end

    payoff = PayoffTable(action_syms, state_labels, Q)
    belief = FiniteBelief(state_labels, state_probs)
    return DecisionProblem(payoff, belief; baseline = baseline)
end

function _problog_decision_problem(
        prog::ProbLogProgram,
        actions,
        outcome_utilities;
        exact::Bool = false,
        evidence = nothing,
        states = nothing,
        action_costs = nothing,
        baseline = nothing,
        max_auto_state_vars::Int = 8,
        max_iterations::Int = 1000,
        max_bdd_nodes::Int = 500_000,
        max_ground_clauses::Int = 100_000,
    )
    return exact ?
        _problog_decision_problem_typed(
            Rational{BigInt},
            prog,
            actions,
            outcome_utilities;
            evidence = evidence,
            states = states,
            action_costs = action_costs,
            baseline = baseline,
            max_auto_state_vars = max_auto_state_vars,
            max_iterations = max_iterations,
            max_bdd_nodes = max_bdd_nodes,
            max_ground_clauses = max_ground_clauses,
        ) :
        _problog_decision_problem_typed(
            Float64,
            prog,
            actions,
            outcome_utilities;
            evidence = evidence,
            states = states,
            action_costs = action_costs,
            baseline = baseline,
            max_auto_state_vars = max_auto_state_vars,
            max_iterations = max_iterations,
            max_bdd_nodes = max_bdd_nodes,
            max_ground_clauses = max_ground_clauses,
        )
end

end # module ProbLogDecisionAnalysisExt
