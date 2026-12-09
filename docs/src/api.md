# API Reference

```@meta
CurrentModule = ProbLog
```

## Module

```@docs
ProbLog
```

## Core Logic & Result Types

```@docs
ProbAtom
ProbConstraint
ProbClause
AnnotatedDisjunction
ConditionalQuery
ProbLogProgram
ProbLogResult
InterventionComparison
StratificationResult
GroundedProgram
positive_atom
negate_atom
is_ground
```

## Parser & Programmatic Builder

```@docs
parse_problog
parse_atom
add_fact!
add_rule!
add_disjunction!
add_query!
add_evidence!
with_evidence
intervene
```

## Stratification & Grounding

```@docs
stratify_program
ground_program
```

## ROBDD & Weighted Model Counting Primitives

```@docs
BDD_FALSE
BDD_TRUE
BDDNode
BDDManager
bdd_mk!
bdd_var!
bdd_and!
bdd_or!
bdd_not!
bdd_ite!
bdd_wmc
```

## Inference & Scenario Comparison

```@docs
infer
problog_query
joint_distribution
compare_interventions
```

## Optional Extensions

```@docs
problog_decision_problem
```

## Typed Exception Hierarchy

```@docs
ProbLogError
ProbLogParseError
ProbLogDomainError
ProbLogSafetyError
UnstratifiableProbLogError
ImpossibleEvidenceError
ProbLogBudgetError
MissingProbLogExtensionError
```
