# Changelog

All notable changes to `ProbLog.jl` will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [0.1.0] - 2026-12-09

### Added

- Core types (`ProbAtom`, `ProbConstraint`, `ProbClause`, `AnnotatedDisjunction`,
  `ConditionalQuery`, `ProbLogProgram`, `ProbLogResult`, `InterventionComparison`)
  storing exact `Rational{BigInt}` probabilities internally.
- Typed exception hierarchy (`ProbLogError`, `ProbLogParseError`, `ProbLogDomainError`,
  `ProbLogSafetyError`, `UnstratifiableProbLogError`, `ImpossibleEvidenceError`,
  `ProbLogBudgetError`, `MissingProbLogExtensionError`).
- ProbLog parser (`parse_problog`, `parse_atom`) supporting probabilistic facts,
  deterministic and probabilistic rules (`:-` and `<-`), annotated disjunctions (`;`),
  exact decimal and rational probability literals, negation-as-failure (`\+`, `not`),
  equality (`=`, `==`) and inequality (`\==`, `!=`, `\=`) constraints, wildcards (`_`),
  comments (`%`), `query/1`, conditional queries (`query(atom) :- body.`), and
  `evidence/2`.
- Programmatic builder API (`add_fact!`, `add_rule!`, `add_disjunction!`, `add_query!`,
  `add_evidence!`, `with_evidence`, `intervene`, `compare_interventions`).
- Stratified grounder (`stratify_program`, `ground_program`) with range-restriction
  safety checks, Tarjan SCC negative-cycle detection, stratum-by-stratum fixed-point
  grounding, grounding budget enforcement, and post-grounding conditional query
  resolution.
- Canonical Reduced Ordered Binary Decision Diagram engine (`BDDManager`, `BDDNode`,
  `BDD_FALSE`, `BDD_TRUE`, `bdd_mk!`, `bdd_var!`, `bdd_and!`, `bdd_or!`, `bdd_not!`,
  `bdd_ite!`, `bdd_wmc`) generic over `Float64` and exact `Rational{BigInt}` with
  configurable node budgets.
- Exact switch-variable compilation for annotated disjunctions, stratified fixed-point
  BDD compilation, strict `ImpossibleEvidenceError` checking, exact causal `do`-surgery
  via `intervene`, and high-level `infer`, `problog_query`, and `joint_distribution`
  APIs.
- Optional `DecisionAnalysis.jl` weak-dependency extension (`ProbLogDecisionAnalysisExt`)
  providing `problog_decision_problem` for exact finite-state `DecisionProblem`
  construction compatible with `decide`, `evpi`, `evsi`, and chance guardrails.
