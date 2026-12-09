# User Guide

## ProbLog Syntax

[`parse_problog`](@ref) accepts standard ProbLog programs with `%` line comments and `.`
statement terminators:

```jldoctest guide
using ProbLog

prog = parse_problog("""
    % Exact rational and decimal probabilities
    1/2::rain.
    0.3::wind.
    0.8::wet_grass :- rain.
    0.4::wet_grass :- wind.
    query(wet_grass).
""")

res = infer(prog; exact = true)
res["wet_grass"]

# output

59//125
```

Supported syntactic constructs:
- Deterministic and probabilistic facts: `site(s1).`, `0.85::otters_present.`, `1/3::coin.`
- Deterministic and probabilistic rules (`:-` or `<-`): `0.8::kelp_healthy :- otters_present.`
- Annotated disjunctions: `0.2::severe(X); 0.5::moderate(X); 0.3::mild(X) :- infected(X).`
- Negation-as-failure: `\+atom`, `not atom`, `not(atom)`
- Equality and inequality constraints: `X = Y`, `X \== Y`, `X != Y`
- Wildcards `_` (each occurrence receives a fresh anonymous variable)
- Queries (`query(atom).`), conditional queries (`query(atom) :- body.`), and observational
  evidence (`evidence(atom, true/false).`)

## Annotated Disjunctions

Annotated disjunctions represent mutually exclusive categorical outcomes whose head
probabilities satisfy ``0 \le p_i \le 1`` and ``\sum_i p_i \le 1``. Any residual mass
``1 - \sum_i p_i`` represents the implicit outcome that none of the heads fire:

```jldoctest
using ProbLog

r = problog_query("""
    0.2::severe; 0.5::moderate; 0.3::mild.
    both :- severe, moderate.
    query(severe).
    query(both).
"""; exact = true)
(r["severe"], r["both"])

# output

(1//5, 0//1)
```

## Observational Evidence vs. Causal `do`-Interventions

On a confounded causal graph ``C \to X``, ``C \to Y``, ``X \to Y``, observational
conditioning [`with_evidence`](@ref) updates the upstream confounder ``C``, whereas causal
graph surgery [`intervene`](@ref) removes incoming clauses defining ``X`` and leaves ``C``
at its prior distribution:

```jldoctest
using ProbLog

conf = parse_problog("""
    1/2::c.
    4/5::x :- c.
    1/5::x :- \\+c.
    9/10::y :- c, x.
    7/10::y :- c, \\+x.
    2/5::y  :- \\+c, x.
    1/10::y :- \\+c, \\+x.
    query(c).
    query(y).
""")

obs = infer(with_evidence(conf, "x" => true); exact = true)
do_x = infer(intervene(conf, "x" => true); exact = true)
(obs["y"], do_x["y"], obs["c"], do_x["c"])

# output

(4//5, 13//20, 4//5, 1//2)
```

Use [`compare_interventions`](@ref) to evaluate multiple named policy scenarios side by
side, and [`joint_distribution`](@ref) to obtain the exact joint probability table over a
set of ground atoms.

## Safety, Stratification, and Impossible Evidence

- Unbound variables in a head, negated literal, or constraint throw
  [`ProbLogSafetyError`](@ref).
- Negative cycles in the predicate dependency graph throw
  [`UnstratifiableProbLogError`](@ref).
- Observing contradictory or probability-zero evidence throws
  [`ImpossibleEvidenceError`](@ref).
- Exceeding `max_ground_clauses`, `max_bdd_nodes`, or `max_iterations` throws
  [`ProbLogBudgetError`](@ref).

## Integration with `DecisionAnalysis.jl`

When `DecisionAnalysis.jl` is loaded alongside `ProbLog.jl`,
[`problog_decision_problem`](@ref) converts a ProbLog program, a set of named
`do`-intervention actions, and outcome utilities (either additive atom utilities or a
nonlinear world-state utility function) into a `DecisionAnalysis.DecisionProblem`. When
called with `exact = true`, every state belief and conditional expected payoff is computed
in exact `Rational{BigInt}` arithmetic, enabling exact `decide`, `evpi`, `evsi`, and
chance-guardrail audits.
