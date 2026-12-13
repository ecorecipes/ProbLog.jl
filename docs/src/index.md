# ProbLog.jl

*Pure-Julia exact probabilistic logic programming with stratified ROBDD weighted model counting, annotated disjunctions, and causal `do`-interventions.*

## Overview

`ProbLog.jl` implements Sato's distribution semantics for stratified probabilistic logic
programs with zero external runtime dependencies. Programs can be written in standard
ProbLog syntax via [`parse_problog`](@ref) or constructed programmatically with
[`add_fact!`](@ref), [`add_rule!`](@ref), [`add_disjunction!`](@ref),
[`add_query!`](@ref), and [`add_evidence!`](@ref).

Every probability literal is stored internally as an exact `Rational{BigInt}`, enabling
both fast floating-point inference and arbitrary-precision exact rational inference
(`infer(prog; exact = true)`).

### When to Choose ProbLog vs. a Bayesian Network

Unlike a fixed-structure Bayesian network (`BayesianNetworks.jl`), a ProbLog program
expresses probabilistic reasoning over **relational rules and recursive graphs** (e.g.,
multi-hop dispersal, food-web cascades, or multi-site biosecurity pathways whose topology
varies by site) and computes exact query probabilities via ROBDD weighted model counting.
Use `BayesianNetworks.jl` when you have a fixed DAG of random variables with tabular CPTs
or need structure/parameter learning from tabular data.

## Guarantees

1. **Strict stratification**: [`stratify_program`](@ref) runs Tarjan's strongly connected
   components algorithm on the predicate dependency graph and rejects any negative cycle
   with [`UnstratifiableProbLogError`](@ref).
2. **Range-restriction safety**: [`ground_program`](@ref) rejects unsafe unbound variables
   and non-ground evidence/interventions with [`ProbLogSafetyError`](@ref).
3. **Strict impossible-evidence detection**: conditioning on unsatisfiable or
   zero-probability evidence always throws [`ImpossibleEvidenceError`](@ref).
4. **Exact annotated disjunctions**: mutually exclusive heads compile via exact
   conditional switch variables with no spurious BDD variables for `0` or `1`.
5. **Observational vs. causal semantics**: [`with_evidence`](@ref) computes
   ``\mathbb{P}(Y \mid X = x)``, while [`intervene`](@ref) performs causal graph surgery
   to compute ``\mathbb{P}(Y \mid \mathrm{do}(X = x))``.
6. **Optional `DecisionAnalysis.jl` bridge**: loading `DecisionAnalysis` activates
   [`problog_decision_problem`](@ref) to produce exact finite-state `DecisionProblem`
   models for `decide`, `evpi`, `evsi`, and chance guardrails.

## Contents

- [User Guide](guide.md): syntax, annotated disjunctions, observational vs. causal queries,
  and ecological decision analysis workflows.
- [API Reference](api.md): complete documentation for all exported types, functions, and
  typed errors.
