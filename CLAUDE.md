# ProbLog.jl

Pure-Julia, MIT-licensed, zero-external-dependency Julia 1.13 package
(UUID `5fac91e5-9778-45ea-b573-a44dd5dbdb09`) for exact probabilistic logic programming
via stratified Reduced Ordered Binary Decision Diagram (ROBDD) weighted model counting.

## Architecture & Invariants

- **Zero external hard dependencies**: `[deps]` is empty (pure Julia `Base`); `DecisionAnalysis`
  is declared strictly in `[weakdeps]` with `ext/ProbLogDecisionAnalysisExt.jl` dispatched
  via `Base.get_extension` in `src/extensions.jl`.
- **Exact internal arithmetic**: Every probability literal (decimal, scientific, rational)
  is parsed directly to exact `Rational{BigInt}` without intermediate floating-point drift,
  supporting both `Float64` and zero-rounding `Rational{BigInt}` WMC (`exact = true`).
- **Strict Tarjan SCC stratification**: Predicate dependency edges `body -> head` mark
  `\+` body literals and negated inhibitory heads as negative edges. Any negative cycle
  throws `UnstratifiableProbLogError`. Each stratum converges monotonically to its
  canonical ROBDD fixed point before any higher stratum negates lower-stratum BDDs.
- **Range-restriction safety**: Every variable appearing in a clause/AD head, negated body
  literal, or constraint must be positively bound; evidence and intervention atoms must be
  ground. Violations throw `ProbLogSafetyError`.
- **Exact annotated disjunctions**: Ground AD `p_1::h_1; ...; p_k::h_k :- body` compiles
  using independent switch variables with exact conditional probabilities
  `q_i = p_i // (1 - sum_{j < i} p_j)` (skipping `p_i == 0` and clamping `q_i == 1`
  without allocating spurious BDD variables), guaranteeing `P(h_i ∧ h_j | body) == 0` and
  `P(h_i | body) == p_i`.
- **Strict impossible-evidence detection**: If `evidence_bdd == BDD_FALSE` or
  `P(evidence) == 0`, inference throws `ImpossibleEvidenceError` (never silently falls back
  to priors or zero).
- **True causal `do`-interventions**: `intervene(prog, atom => Bool)` removes all incoming
  ground clauses and AD contributions defining the intervened atom and clamps its BDD
  deterministically, cleanly separating `P(Y | do(X))` from observational `P(Y | X)`.
- **Zero `Core.Box` & full static hygiene**: Every function avoids mutable captured
  closures, passes Aqua 11/11, JET 0 reports, 100% exported docstring coverage, strict
  Documenter (`checkdocs = :exports, warnonly = false`), and Runic formatting (`exit 0`).

## Verification Commands

- Core tests (exact truth-table oracle + Aqua + JET + docstrings + zero `Core.Box`):
  `julia +1.13 --project -e 'using Pkg; Pkg.test()'`
- Formatter check:
  `Runic.main(["--check", "--diff", "."])`
- Strict docs build:
  `julia +1.13 --project=docs docs/make.jl --no-deploy`
