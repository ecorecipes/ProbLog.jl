"""
    ProbLog

Pure-Julia, MIT-licensed, zero-external-dependency probabilistic logic programming with
exact stratified Reduced Ordered Binary Decision Diagram (ROBDD) weighted model counting.

`ProbLog.jl` parses and evaluates probabilistic logic programs storing exact
`Rational{BigInt}` probabilities internally, supporting:
- Probabilistic and deterministic facts and rules (`:-` and `<-`), negation-as-failure
  (`\\+`, `not`), equality/inequality constraints (`=`, `\\==`, `!=`), wildcards (`_`),
  and post-grounding conditional queries (`query(atom) :- body.`).
- Exact switch-variable compilation of annotated disjunctions (`p1::h1; p2::h2 :- body.`).
- Strict range-restriction safety checking ([`ProbLogSafetyError`](@ref)) and Tarjan SCC
  stratification ([`UnstratifiableProbLogError`](@ref)).
- Exact observational conditioning via [`with_evidence`](@ref) with strict
  [`ImpossibleEvidenceError`](@ref) detection, cleanly separated from true causal
  `do`-interventions via [`intervene`](@ref) and [`compare_interventions`](@ref).
- Both fast `Float64` and exact `Rational{BigInt}` weighted model counting via
  [`infer`](@ref), [`problog_query`](@ref), and [`joint_distribution`](@ref).
- An optional `DecisionAnalysis.jl` weak-dependency extension
  ([`problog_decision_problem`](@ref)) for exact finite-state `DecisionProblem`
  construction, EVPI, EVSI, and chance guardrails.
"""
module ProbLog

# Typed error hierarchy
export ProbLogError,
    ProbLogParseError,
    ProbLogDomainError,
    ProbLogSafetyError,
    UnstratifiableProbLogError,
    ImpossibleEvidenceError,
    ProbLogBudgetError,
    MissingProbLogExtensionError

# Core logic & result types
export ProbAtom,
    ProbConstraint,
    ProbClause,
    AnnotatedDisjunction,
    ConditionalQuery,
    ProbLogProgram,
    ProbLogResult,
    InterventionComparison,
    StratificationResult,
    GroundedProgram,
    positive_atom,
    negate_atom,
    is_ground

# Parser & programmatic builder
export parse_problog,
    parse_atom,
    add_fact!,
    add_rule!,
    add_disjunction!,
    add_query!,
    add_evidence!,
    with_evidence,
    intervene

# Stratification & grounding
export stratify_program,
    ground_program

# ROBDD & WMC primitives
export BDD_FALSE,
    BDD_TRUE,
    BDDNode,
    BDDManager,
    bdd_mk!,
    bdd_var!,
    bdd_and!,
    bdd_or!,
    bdd_not!,
    bdd_ite!,
    bdd_wmc

# Inference & scenario comparison
export infer,
    problog_query,
    joint_distribution,
    compare_interventions

# Weak-dependency extension stub
export problog_decision_problem

include("types.jl")
include("parser.jl")
include("grounding.jl")
include("bdd.jl")
include("inference.jl")
include("extensions.jl")

end # module ProbLog
