# Independent brute-force 2^n possible-worlds truth-table oracle (ZERO BDDs, ZERO switch
# variables). Evaluates Sato's distribution semantics directly by enumerating every
# elementary stochastic world and computing its unique stratified least Herbrand model.

function _oracle_world_model(
        grounded::GroundedProgram,
        clause_choices::Vector{Bool},
        ad_choices::Vector{Int},
    )::Set{ProbAtom}
    strat = grounded.stratification
    iv_map = grounded.interventions

    # World model: positive ground atoms that hold in this deterministic world.
    model = Set{ProbAtom}()
    for (atom, val) in iv_map
        val && push!(model, atom)
    end

    n_strata = strat.max_stratum + 1
    clauses_s = [Int[] for _ in 1:n_strata]
    for (idx, gc) in enumerate(grounded.clauses)
        pos_h = positive_atom(gc.head)
        haskey(iv_map, pos_h) && continue
        s = strat.pred_stratum[pos_h.predicate]
        push!(clauses_s[s + 1], idx)
    end

    ads_s = [Int[] for _ in 1:n_strata]
    for (idx, gad) in enumerate(grounded.disjunctions)
        push!(ads_s[gad.stratum + 1], idx)
    end

    # Track deferred AD head triggers targeting strictly higher strata.
    deferred_heads = [Set{ProbAtom}() for _ in 1:n_strata]

    for s in 0:strat.max_stratum
        # First collect inhibitory negative-head triggers in this stratum (bodies are strictly
        # in lower strata by stratification!).
        inhibited = Set{ProbAtom}()
        for idx in clauses_s[s + 1]
            clause_choices[idx] || continue
            gc = grounded.clauses[idx]
            gc.head.negated || continue
            if _oracle_body_holds(gc.body, model)
                push!(inhibited, positive_atom(gc.head))
            end
        end

        # Seed any deferred AD heads from lower strata (unless inhibited).
        for h in deferred_heads[s + 1]
            if !haskey(iv_map, h) && !(h in inhibited)
                push!(model, h)
            end
        end

        # Monotone positive fixpoint within stratum s.
        changed = true
        while changed
            changed = false
            for idx in clauses_s[s + 1]
                clause_choices[idx] || continue
                gc = grounded.clauses[idx]
                gc.head.negated && continue
                pos_h = positive_atom(gc.head)
                (pos_h in inhibited || pos_h in model) && continue
                if _oracle_body_holds(gc.body, model)
                    push!(model, pos_h)
                    changed = true
                end
            end
            for idx in ads_s[s + 1]
                choice = ad_choices[idx]
                choice == 0 && continue # residual "none" outcome
                gad = grounded.disjunctions[idx]
                _, h = gad.heads[choice]
                haskey(iv_map, h) && continue
                if strat.pred_stratum[h.predicate] == s
                    (h in inhibited || h in model) && continue
                    if _oracle_body_holds(gad.body, model)
                        push!(model, h)
                        changed = true
                    end
                end
            end
        end

        # Propagate AD heads targeting strictly higher strata now that stratum s converged.
        for idx in ads_s[s + 1]
            choice = ad_choices[idx]
            choice == 0 && continue
            gad = grounded.disjunctions[idx]
            _, h = gad.heads[choice]
            haskey(iv_map, h) && continue
            s_h = strat.pred_stratum[h.predicate]
            if s_h > s && _oracle_body_holds(gad.body, model)
                push!(deferred_heads[s_h + 1], h)
            end
        end
    end

    return model
end

function _oracle_body_holds(body::Vector{ProbAtom}, model::Set{ProbAtom})::Bool
    for lit in body
        pos = positive_atom(lit)
        in_m = pos in model
        if lit.negated
            in_m && return false
        else
            in_m || return false
        end
    end
    return true
end

function _oracle_evidence_holds(
        evidence::Vector{Tuple{ProbAtom, Bool}},
        model::Set{ProbAtom},
    )::Bool
    for (ev_atom, ev_val) in evidence
        pos = positive_atom(ev_atom)
        target = ev_atom.negated ? !ev_val : ev_val
        (pos in model) == target || return false
    end
    return true
end

"""
    _brute_force_wmc(prog::ProbLogProgram) -> Tuple{Dict{ProbAtom, Rational{BigInt}}, Rational{BigInt}}

Independent brute-force possible-worlds truth-table oracle returning
`(exact_query_probs, exact_evidence_prob)` in `Rational{BigInt}` with zero BDD usage.
"""
function _brute_force_wmc(
        prog::ProbLogProgram,
    )::Tuple{Dict{ProbAtom, Rational{BigInt}}, Rational{BigInt}}
    grounded = ground_program(prog)

    # Identify stochastic choices (clauses with 0 < p < 1, and every ground AD).
    n_cl = length(grounded.clauses)
    n_ad = length(grounded.disjunctions)

    base_clause_choices = Bool[gc.prob == 1 for gc in grounded.clauses]
    stoch_clause_idxs = Int[
        i for (i, gc) in enumerate(grounded.clauses) if gc.prob > 0 && gc.prob < 1
    ]

    # Each AD has categorical outcomes 0 (residual) and 1..k (heads with p_i > 0).
    ad_domains = Vector{Vector{Tuple{Int, Rational{BigInt}}}}(undef, n_ad)
    for (i, gad) in enumerate(grounded.disjunctions)
        dom = Tuple{Int, Rational{BigInt}}[]
        rem = one(Rational{BigInt})
        for (k, (p, _)) in enumerate(gad.heads)
            if p > 0
                push!(dom, (k, p))
                rem -= p
            end
        end
        if rem > 0
            push!(dom, (0, rem))
        end
        ad_domains[i] = dom
    end

    queries = if !isempty(grounded.resolved_queries)
        grounded.resolved_queries
    else
        all_a = Set{ProbAtom}()
        for (_, s) in grounded.known_atoms
            union!(all_a, s)
        end
        sort!(collect(all_a); by = string)
    end

    num_acc = Dict{ProbAtom, Rational{BigInt}}(q => zero(Rational{BigInt}) for q in queries)
    ev_acc = zero(Rational{BigInt})

    # Enumerate Cartesian product of stochastic clause choices and AD outcomes.
    n_sc = length(stoch_clause_idxs)
    clause_work = copy(base_clause_choices)
    ad_work = zeros(Int, n_ad)

    # Recursive enumeration over stochastic choices (small test worlds).
    function _enum_ads(ad_pos::Int, w_prob::Rational{BigInt})
        if ad_pos > n_ad
            model = _oracle_world_model(grounded, clause_work, ad_work)
            if _oracle_evidence_holds(prog.evidence, model)
                ev_acc += w_prob
                for q in queries
                    pos_q = positive_atom(q)
                    holds = q.negated ? !(pos_q in model) : (pos_q in model)
                    if holds
                        num_acc[q] += w_prob
                    end
                end
            end
            return nothing
        end
        for (choice, p) in ad_domains[ad_pos]
            ad_work[ad_pos] = choice
            _enum_ads(ad_pos + 1, w_prob * p)
        end
        return nothing
    end

    function _enum_clauses(c_pos::Int, w_prob::Rational{BigInt})
        if c_pos > n_sc
            _enum_ads(1, w_prob)
            return nothing
        end
        idx = stoch_clause_idxs[c_pos]
        p = grounded.clauses[idx].prob
        clause_work[idx] = true
        _enum_clauses(c_pos + 1, w_prob * p)
        clause_work[idx] = false
        _enum_clauses(c_pos + 1, w_prob * (one(Rational{BigInt}) - p))
        return nothing
    end

    _enum_clauses(1, one(Rational{BigInt}))

    ev_acc == 0 && throw(ImpossibleEvidenceError("Oracle confirmed P(evidence) == 0"))
    probs = Dict{ProbAtom, Rational{BigInt}}(q => num_acc[q] // ev_acc for q in queries)
    return probs, ev_acc
end
