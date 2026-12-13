# ProbLog.jl

Pure-Julia, MIT-licensed, zero-external-dependency probabilistic logic programming
([ProbLog](https://dtai.cs.kuleuven.be/problog/)) for Julia 1.13, built on canonical
Reduced Ordered Binary Decision Diagrams (ROBDDs) and exact weighted model counting.

## Why Probabilistic Logic Programming in Ecology?

Probabilistic logic programming combines **relational rules** (first-order Horn clauses,
negation-as-failure, and recursion) with **independent probabilistic facts** (Sato's
distribution semantics). Choose `ProbLog.jl` over a fixed-structure Bayesian network
(`BayesianNetworks.jl`) when your ecological system involves:

- **Variable-size relational graphs** (e.g., food-web cascades, patch colonization/spread
  networks, or pest-host pathways where the number of nodes and edges varies across sites
  rather than fitting a fixed tabular CPT);
- **Recursive reachability and transitive closure** (e.g., *"can invasive species $X$ reach
  watershed $W$ along any chain of connected stepping-stone habitats?"*); or
- **Exact symbolic probability bounds** via ROBDDs and `Rational{BigInt}` arithmetic
  without Monte Carlo sampling noise.

When your domain has a fixed DAG of continuous/discrete random variables with tabular
CPTs or requires data-driven structure learning, prefer `BayesianNetworks.jl` and
`BayesianNetworkLearning.jl`.

## Key Features

- **Zero external hard dependencies**: `[deps]` uses Julia `Base` only; optional
  `DecisionAnalysis.jl` integration is provided through a weak-dependency extension
  (`ProbLogDecisionAnalysisExt`).
- **Exact rational and floating-point inference**: all probability literals (decimal
  `"0.85"`, scientific `"2.5e-2"`, rational `"1/3"`) are parsed directly into exact
  `Rational{BigInt}` values without floating-point drift, powering both fast `Float64` and
  exact `Rational{BigInt}` weighted model counting (`infer(prog; exact = true)`).
- **Strict Tarjan SCC stratification & range-restriction safety**: negative cycles through
  negation-as-failure (`\+`, `not`) or inhibitory heads throw `UnstratifiableProbLogError`;
  unsafe non-range-restricted clauses throw `ProbLogSafetyError`; each stratum converges
  monotonically before any higher stratum negates its ROBDDs.
- **Annotated disjunctions**: mutually exclusive heads
  `0.2::severe(X); 0.5::moderate(X); 0.3::mild(X) :- infected(X).` compile via exact
  conditional switch variables with implicit residual probability ``1 - \sum_i p_i``.
- **Observational evidence vs. causal `do`-interventions**:
  `with_evidence(prog, ...)` conditions on observations (throwing `ImpossibleEvidenceError`
  whenever the evidence conjunction is unsatisfiable or has probability zero), whereas
  `intervene(prog, ...)` performs causal graph surgery (severing all incoming ground
  clauses/disjunctions defining an intervened atom) to compute
  ``\mathbb{P}(Y \mid \mathrm{do}(X = x))``.
- **Post-grounding conditional queries**: `query(p(X)) :- derived(X).` resolves against
  the complete grounded Herbrand base after all strata finish grounding.
- **Decision analysis bridge**: when `DecisionAnalysis.jl` is loaded,
  `problog_decision_problem` builds exact finite-state `DecisionProblem` objects directly
  from ProbLog programs for `decide`, `evpi`, `evsi`, and chance guardrails.

## Installation

`ProbLog.jl` requires Julia 1.13 or later. Install via [EcorecipesRegistry](https://github.com/ecorecipes/EcorecipesRegistry):

```julia
using Pkg
Pkg.Registry.add(url="https://github.com/ecorecipes/EcorecipesRegistry.git")
Pkg.add("ProbLog")
```

## Quick Start

```julia
using ProbLog

prog = parse_problog("""
    0.3::orca_predation.
    0.85::otters_present :- \\+orca_predation.
    0.20::otters_present :- orca_predation.
    0.90::kelp_healthy :- otters_present.
    0.15::kelp_healthy :- \\+otters_present.
    query(orca_predation).
    query(kelp_healthy).
""")

# Exact rational baseline probabilities
base = infer(prog; exact = true)
base["kelp_healthy"]

# Observational conditioning vs causal do-intervention
obs = infer(with_evidence(prog, "otters_present" => true); exact = true)
do_otters = infer(intervene(prog, "otters_present" => true); exact = true)

# Notice observational conditioning updates P(orca_predation), whereas do() does not:
obs["orca_predation"]       # < 3//10
do_otters["orca_predation"] # == 3//10
```

## Optional `DecisionAnalysis.jl` Integration

```julia
using ProbLog, DecisionAnalysis

actions = [
    :do_nothing => Pair{String, Bool}[],
    :reintroduce_otters => ["otters_present" => true],
]
dp = problog_decision_problem(
    prog,
    actions,
    ["kelp_healthy" => 100];
    exact = true,
    action_costs = [:do_nothing => 0, :reintroduce_otters => 35],
    baseline = :do_nothing,
)
first_choice(decide(dp, MaxExpectedUtility()))
evpi(dp)
```

## License

MIT License — Copyright (c) 2026 Simon Frost.
