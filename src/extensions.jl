# Zero-overwrite weak-dependency extension dispatch stubs (`Base.get_extension`).

"""
    problog_decision_problem(prog::ProbLogProgram, actions, outcome_utilities;
                             exact::Bool = false,
                             evidence = nothing,
                             states = nothing,
                             action_costs = nothing,
                             baseline = nothing,
                             max_auto_state_vars::Int = 8,
                             max_iterations::Int = 1000,
                             max_bdd_nodes::Int = 500_000,
                             max_ground_clauses::Int = 100_000) -> DecisionProblem

Build a `DecisionAnalysis.DecisionProblem` directly from a [`ProbLogProgram`](@ref), a
collection of named causal `do`-interventions (`actions`), and outcome utilities
(`outcome_utilities`).

- `actions`: a `Vector{Pair}`, `NamedTuple`, or `AbstractDict` mapping each action label
  to its `do`-intervention specification (`nothing` / empty collection for baseline, a
  single `atom => Bool`, or a collection of `atom => Bool` pairs).
- `outcome_utilities`: either an additive atom-utility mapping (`atom => utility` pairs,
  `Dict`, or `NamedTuple`) where expected utility is
  ``\\sum_k u_k \\mathbb{P}(\\mathrm{atom}_k \\mid \\mathrm{do}(a), \\theta, \\mathrm{evidence})``,
  or a tuple `(outcome_atoms, util_fn)` where `util_fn(world::Dict{ProbAtom, Bool})` scores
  each joint truth assignment of `outcome_atoms`.
- `states`: optional uncertainty state specification — `nothing` (automatically uses the
  joint truth assignments of up to `max_auto_state_vars` unintervened exogenous root
  probabilistic facts), a vector of state atoms, or a vector of named mutually exclusive
  state conditions `state_label => evidence_pairs`.
- `exact`: when `true`, computes all state beliefs and conditional expected payoffs in
  exact `Rational{BigInt}` arithmetic, enabling exact `DecisionAnalysis.decide`, `evpi`,
  `evsi`, and chance-guardrail audits.

Requires `using DecisionAnalysis` (extension `ProbLogDecisionAnalysisExt`).
"""
function problog_decision_problem(args...; kwargs...)
    ext = Base.get_extension(ProbLog, :ProbLogDecisionAnalysisExt)
    ext === nothing &&
        throw(MissingProbLogExtensionError(:problog_decision_problem, :DecisionAnalysis))
    return ext._problog_decision_problem(args...; kwargs...)
end
