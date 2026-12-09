# Core data types, exact rational probability conversions, and typed errors for ProbLog.jl.

# ─── Typed Exception Hierarchy ────────────────────────────────────────────────

"""
    ProbLogError <: Exception

Abstract supertype for all errors thrown by `ProbLog.jl`.
"""
abstract type ProbLogError <: Exception end

"""
    ProbLogParseError <: ProbLogError

Thrown when a ProbLog source string or atom literal cannot be parsed.

# Fields
- `message::String`: human-readable description of the syntax error.
- `snippet::String`: offending source excerpt, when available.
"""
struct ProbLogParseError <: ProbLogError
    message::String
    snippet::String
end
ProbLogParseError(message::AbstractString) = ProbLogParseError(String(message), "")

function Base.showerror(io::IO, e::ProbLogParseError)
    print(io, "ProbLogParseError: ", e.message)
    isempty(e.snippet) || print(io, " (near: ", repr(e.snippet), ")")
    return nothing
end

"""
    ProbLogDomainError <: ProbLogError

Thrown when a probability lies outside ``[0, 1]``, has a zero denominator, when an
annotated disjunction's head probabilities sum to more than ``1``, or when conflicting
interventions are specified simultaneously.

# Fields
- `message::String`: description of the domain violation.
"""
struct ProbLogDomainError <: ProbLogError
    message::String
end

function Base.showerror(io::IO, e::ProbLogDomainError)
    print(io, "ProbLogDomainError: ", e.message)
    return nothing
end

"""
    ProbLogSafetyError <: ProbLogError

Thrown when a clause, annotated disjunction, or conditional query violates
range-restriction safety (a variable in a head, negated literal, or constraint is not
positively bound), or when evidence/interventions contain non-ground variables.

# Fields
- `message::String`: description of the safety violation.
"""
struct ProbLogSafetyError <: ProbLogError
    message::String
end

function Base.showerror(io::IO, e::ProbLogSafetyError)
    print(io, "ProbLogSafetyError: ", e.message)
    return nothing
end

"""
    UnstratifiableProbLogError <: ProbLogError

Thrown when the predicate dependency graph contains a cycle through negation
(negation-as-failure `\\+` or an inhibitory negated head), so no stratification exists.

# Fields
- `cycle::Vector{Symbol}`: predicates forming a witness negative cycle.
- `message::String`: description of the stratification failure.
"""
struct UnstratifiableProbLogError <: ProbLogError
    cycle::Vector{Symbol}
    message::String
end

function Base.showerror(io::IO, e::UnstratifiableProbLogError)
    print(io, "UnstratifiableProbLogError: ", e.message)
    isempty(e.cycle) || print(io, " (cycle: ", join(e.cycle, " -> "), ")")
    return nothing
end

"""
    ImpossibleEvidenceError <: ProbLogError

Thrown when the observed evidence conjunction is logically unsatisfiable
(`BDD_FALSE`) or has exact probability zero under the program (and any active
`do`-interventions).

# Fields
- `reason::String`: explanation of why the evidence is impossible.
"""
struct ImpossibleEvidenceError <: ProbLogError
    reason::String
end

function Base.showerror(io::IO, e::ImpossibleEvidenceError)
    print(io, "ImpossibleEvidenceError: ", e.reason)
    return nothing
end

"""
    ProbLogBudgetError <: ProbLogError

Thrown when compilation or grounding exceeds a configured safety budget
(`:ground_clauses`, `:bdd_nodes`, or `:iterations`).

# Fields
- `resource::Symbol`: budgeted resource that was exhausted.
- `limit::Int`: configured upper limit.
- `message::String`: explanation of the budget failure.
"""
struct ProbLogBudgetError <: ProbLogError
    resource::Symbol
    limit::Int
    message::String
end

function Base.showerror(io::IO, e::ProbLogBudgetError)
    print(io, "ProbLogBudgetError(", e.resource, " <= ", e.limit, "): ", e.message)
    return nothing
end

"""
    MissingProbLogExtensionError <: ProbLogError

Thrown when an optional weak-dependency extension function is called before the
corresponding companion package has been loaded with `using`.

# Fields
- `fn::Symbol`: name of the extension function that was called.
- `pkg::Symbol`: companion package required to activate the extension.
"""
struct MissingProbLogExtensionError <: ProbLogError
    fn::Symbol
    pkg::Symbol
end

function Base.showerror(io::IO, e::MissingProbLogExtensionError)
    print(
        io,
        "MissingProbLogExtensionError: `",
        e.fn,
        "` requires the optional extension for `",
        e.pkg,
        "`. Load it first with `using ",
        e.pkg,
        "`.",
    )
    return nothing
end

# ─── Exact Rational Probability Utilities ─────────────────────────────────────

function _parse_decimal_rational(s::AbstractString)::Rational{BigInt}
    str = strip(s)
    m = match(
        r"^([+-]?)(?:([0-9]+)(?:\.([0-9]*))?|\.([0-9]+))(?:[eE]([+-]?[0-9]+))?$",
        str,
    )
    m === nothing &&
        throw(ProbLogParseError("Invalid numeric literal in probability", str))
    c1 = m.captures[1]
    c2 = m.captures[2]
    c3 = m.captures[3]
    c4 = m.captures[4]
    c5 = m.captures[5]
    sign_str = c1 === nothing ? "" : String(c1)
    int_part = c2 === nothing ? "" : String(c2)
    frac_part = c3 !== nothing ? String(c3) : (c4 !== nothing ? String(c4) : "")
    exp_str = c5 === nothing ? "" : String(c5)

    digits_str = int_part * frac_part
    mag = parse(BigInt, digits_str)
    exp10 = (isempty(exp_str) ? 0 : parse(Int, exp_str)) - length(frac_part)

    val = if exp10 >= 0
        Rational{BigInt}(mag * (BigInt(10)^exp10), BigInt(1))
    else
        Rational{BigInt}(mag, BigInt(10)^(-exp10))
    end
    return sign_str == "-" ? -val : val
end

function _parse_prob_literal(s::AbstractString)::Rational{BigInt}
    str = strip(s)
    if startswith(str, "(") && endswith(str, ")") && length(str) >= 2
        inner = strip(str[nextind(str, firstindex(str)):prevind(str, lastindex(str))])
        if !occursin('(', inner) && !occursin(')', inner)
            str = inner
        end
    end
    isempty(str) && throw(ProbLogParseError("Empty probability literal", s))
    r = if occursin('/', str)
        parts = split(str, '/')
        length(parts) == 2 ||
            throw(ProbLogParseError("Malformed rational probability literal", str))
        num = _parse_decimal_rational(parts[1])
        den = _parse_decimal_rational(parts[2])
        den == 0 && throw(ProbLogDomainError("Zero denominator in probability literal: $(str)"))
        num // den
    else
        _parse_decimal_rational(str)
    end
    if r < 0 || r > 1
        throw(
            ProbLogDomainError(
                "Probability must lie in [0, 1], got $(str) ($(r))",
            ),
        )
    end
    return r
end

function _to_exact_prob(p::Rational)::Rational{BigInt}
    r = Rational{BigInt}(BigInt(numerator(p)), BigInt(denominator(p)))
    if r < 0 || r > 1
        throw(ProbLogDomainError("Probability must lie in [0, 1], got $(p)"))
    end
    return r
end

function _to_exact_prob(p::Integer)::Rational{BigInt}
    r = Rational{BigInt}(BigInt(p), BigInt(1))
    if r < 0 || r > 1
        throw(ProbLogDomainError("Probability must lie in [0, 1], got $(p)"))
    end
    return r
end

function _to_exact_prob(p::AbstractFloat)::Rational{BigInt}
    if !isfinite(p) || p < 0 || p > 1
        throw(ProbLogDomainError("Probability must be finite and in [0, 1], got $(p)"))
    end
    p == 0 && return zero(Rational{BigInt})
    p == 1 && return one(Rational{BigInt})
    # Use Julia's Ryu shortest round-trip decimal representation so literals like
    # `0.85` map cleanly to `17//20` while guaranteeing bit-identical Float64 round-trip.
    return _parse_decimal_rational(string(Float64(p)))
end

function _to_exact_prob(p::Real)::Rational{BigInt}
    return _to_exact_prob(Float64(p))
end

# ─── Variable Helper ──────────────────────────────────────────────────────────

@inline function _is_variable(s::AbstractString)::Bool
    isempty(s) && return false
    c = first(s)
    return ('A' <= c <= 'Z') || c == '_'
end

# ─── Core Logic Types ─────────────────────────────────────────────────────────

"""
    ProbAtom(predicate::Symbol, args::Vector{String} = String[], negated::Bool = false)
    ProbAtom(predicate::AbstractString, args = String[], negated::Bool = false)

A positive or negated logical atom in a ProbLog program.

Ground atoms display cleanly as `otter_present`, `feeds_on(orca,grey_seal)`, or
`\\+urchins_controlled`.

# Fields
- `predicate::Symbol`: predicate name.
- `args::Vector{String}`: term arguments (constants start with lowercase or a digit;
  variables start with an uppercase ASCII letter or `_`).
- `negated::Bool`: `true` for negation-as-failure (`\\+atom`), `false` otherwise.
"""
struct ProbAtom
    predicate::Symbol
    args::Vector{String}
    negated::Bool
end

ProbAtom(predicate::Symbol, args::Vector{String} = String[]) =
    ProbAtom(predicate, args, false)

function ProbAtom(
        predicate::AbstractString,
        args::AbstractVector{<:AbstractString} = String[],
        negated::Bool = false,
    )
    return ProbAtom(Symbol(predicate), String[String(a) for a in args], negated)
end

function Base.:(==)(a::ProbAtom, b::ProbAtom)
    return a.predicate === b.predicate && a.negated == b.negated && a.args == b.args
end

function Base.hash(a::ProbAtom, h::UInt)
    return hash(a.negated, hash(a.args, hash(a.predicate, hash(:ProbAtom, h))))
end

function Base.show(io::IO, a::ProbAtom)
    a.negated && print(io, "\\+")
    if isempty(a.args)
        print(io, a.predicate)
    else
        print(io, a.predicate, "(", join(a.args, ","), ")")
    end
    return nothing
end

"""
    positive_atom(a::ProbAtom) -> ProbAtom

Return the positive (non-negated) form of `a`.
"""
@inline positive_atom(a::ProbAtom) =
    a.negated ? ProbAtom(a.predicate, a.args, false) : a

"""
    negate_atom(a::ProbAtom) -> ProbAtom

Return `a` with its negation flag flipped.
"""
@inline negate_atom(a::ProbAtom) = ProbAtom(a.predicate, a.args, !a.negated)

"""
    is_ground(a::ProbAtom) -> Bool

Return `true` if `a` contains no logic variables.
"""
@inline is_ground(a::ProbAtom) = !any(_is_variable, a.args)

"""
    ProbConstraint(kind::Symbol, lhs::String, rhs::String)

An equality (`:eq`, written `X = Y`) or inequality (`:neq`, written `X \\== Y` or `X != Y`)
constraint in a rule, annotated disjunction, or conditional query body.
"""
struct ProbConstraint
    kind::Symbol
    lhs::String
    rhs::String
    function ProbConstraint(kind::Symbol, lhs::AbstractString, rhs::AbstractString)
        (kind === :eq || kind === :neq) ||
            throw(ProbLogDomainError("Constraint kind must be :eq or :neq, got :$(kind)"))
        return new(kind, String(lhs), String(rhs))
    end
end

function Base.:(==)(a::ProbConstraint, b::ProbConstraint)
    return a.kind === b.kind && a.lhs == b.lhs && a.rhs == b.rhs
end

function Base.hash(c::ProbConstraint, h::UInt)
    return hash(c.rhs, hash(c.lhs, hash(c.kind, hash(:ProbConstraint, h))))
end

function Base.show(io::IO, c::ProbConstraint)
    op = c.kind === :eq ? " = " : " \\== "
    print(io, c.lhs, op, c.rhs)
    return nothing
end

"""
    ProbClause(prob, head::ProbAtom, body::Vector{ProbAtom} = ProbAtom[],
               constraints::Vector{ProbConstraint} = ProbConstraint[])

A deterministic (`prob == 1//1`) or probabilistic (`0 <= prob <= 1`) ProbLog fact or rule:
`prob::head :- body, constraints.`

Probabilities are stored internally as exact `Rational{BigInt}` values.
"""
struct ProbClause
    prob::Rational{BigInt}
    head::ProbAtom
    body::Vector{ProbAtom}
    constraints::Vector{ProbConstraint}
    function ProbClause(
            prob::Rational{BigInt},
            head::ProbAtom,
            body::Vector{ProbAtom} = ProbAtom[],
            constraints::Vector{ProbConstraint} = ProbConstraint[],
        )
        if prob < 0 || prob > 1
            throw(ProbLogDomainError("Clause probability must lie in [0, 1], got $(prob)"))
        end
        return new(prob, head, body, constraints)
    end
end

function ProbClause(
        prob::Real,
        head::ProbAtom,
        body::Vector{ProbAtom} = ProbAtom[],
        constraints::Vector{ProbConstraint} = ProbConstraint[],
    )
    return ProbClause(_to_exact_prob(prob), head, body, constraints)
end

function Base.:(==)(a::ProbClause, b::ProbClause)
    return a.prob == b.prob && a.head == b.head && a.body == b.body &&
        a.constraints == b.constraints
end

function Base.show(io::IO, c::ProbClause)
    if c.prob != 1
        print(io, c.prob, "::")
    end
    print(io, c.head)
    if !isempty(c.body) || !isempty(c.constraints)
        print(io, " :- ")
        parts = String[string(a) for a in c.body]
        for con in c.constraints
            push!(parts, string(con))
        end
        print(io, join(parts, ", "))
    end
    print(io, ".")
    return nothing
end

"""
    AnnotatedDisjunction(heads::Vector{Tuple{Rational{BigInt}, ProbAtom}},
                         body::Vector{ProbAtom} = ProbAtom[],
                         constraints::Vector{ProbConstraint} = ProbConstraint[])

A mutually exclusive annotated disjunction:
`p_1::h_1; p_2::h_2; ...; p_k::h_k :- body, constraints.`

Every head probability must satisfy ``0 \\le p_i \\le 1`` and ``\\sum_i p_i \\le 1``
(checked in exact `Rational{BigInt}` arithmetic; any residual ``1 - \\sum_i p_i`` is the
implicit probability that none of the heads fire).
"""
struct AnnotatedDisjunction
    heads::Vector{Tuple{Rational{BigInt}, ProbAtom}}
    body::Vector{ProbAtom}
    constraints::Vector{ProbConstraint}
    function AnnotatedDisjunction(
            heads::Vector{Tuple{Rational{BigInt}, ProbAtom}},
            body::Vector{ProbAtom} = ProbAtom[],
            constraints::Vector{ProbConstraint} = ProbConstraint[],
        )
        isempty(heads) &&
            throw(ProbLogDomainError("AnnotatedDisjunction requires at least one head"))
        total = zero(Rational{BigInt})
        for (p, h) in heads
            if p < 0 || p > 1
                throw(
                    ProbLogDomainError(
                        "Annotated disjunction head probability must lie in [0, 1], got $(p) for $(h)",
                    ),
                )
            end
            h.negated && throw(
                ProbLogDomainError(
                    "Annotated disjunction head cannot be negated: $(h)",
                ),
            )
            total += p
        end
        if total > 1
            throw(
                ProbLogDomainError(
                    "Annotated disjunction head probabilities sum to $(total) > 1",
                ),
            )
        end
        return new(heads, body, constraints)
    end
end

function Base.:(==)(a::AnnotatedDisjunction, b::AnnotatedDisjunction)
    return a.heads == b.heads && a.body == b.body && a.constraints == b.constraints
end

function Base.show(io::IO, ad::AnnotatedDisjunction)
    head_strs = String["$(p)::$(h)" for (p, h) in ad.heads]
    print(io, join(head_strs, "; "))
    if !isempty(ad.body) || !isempty(ad.constraints)
        print(io, " :- ")
        parts = String[string(a) for a in ad.body]
        for con in ad.constraints
            push!(parts, string(con))
        end
        print(io, join(parts, ", "))
    end
    print(io, ".")
    return nothing
end

"""
    ConditionalQuery(atom::ProbAtom, body::Vector{ProbAtom},
                     constraints::Vector{ProbConstraint} = ProbConstraint[])

A conditional query directive `query(atom) :- body, constraints.` whose query instances
are grounded against the full Herbrand base after stratified grounding completes.
"""
struct ConditionalQuery
    atom::ProbAtom
    body::Vector{ProbAtom}
    constraints::Vector{ProbConstraint}
end

ConditionalQuery(atom::ProbAtom, body::Vector{ProbAtom}) =
    ConditionalQuery(atom, body, ProbConstraint[])

function Base.:(==)(a::ConditionalQuery, b::ConditionalQuery)
    return a.atom == b.atom && a.body == b.body && a.constraints == b.constraints
end

function Base.show(io::IO, cq::ConditionalQuery)
    print(io, "query(", cq.atom, ") :- ")
    parts = String[string(a) for a in cq.body]
    for con in cq.constraints
        push!(parts, string(con))
    end
    print(io, join(parts, ", "), ".")
    return nothing
end

"""
    ProbLogProgram

A complete probabilistic logic program consisting of clauses, annotated disjunctions,
queries, conditional queries, observational evidence, and causal `do`-interventions.

# Fields
- `clauses::Vector{ProbClause}`: probabilistic and deterministic facts and rules.
- `disjunctions::Vector{AnnotatedDisjunction}`: annotated disjunctions.
- `queries::Vector{ProbAtom}`: ground or non-ground query atoms.
- `conditional_queries::Vector{ConditionalQuery}`: conditional query directives.
- `evidence::Vector{Tuple{ProbAtom, Bool}}`: observational evidence `(atom, truth_value)`.
- `interventions::Vector{Tuple{ProbAtom, Bool}}`: causal `do`-interventions `(atom, truth_value)`.
"""
mutable struct ProbLogProgram
    clauses::Vector{ProbClause}
    disjunctions::Vector{AnnotatedDisjunction}
    queries::Vector{ProbAtom}
    conditional_queries::Vector{ConditionalQuery}
    evidence::Vector{Tuple{ProbAtom, Bool}}
    interventions::Vector{Tuple{ProbAtom, Bool}}
end

function ProbLogProgram()
    return ProbLogProgram(
        ProbClause[],
        AnnotatedDisjunction[],
        ProbAtom[],
        ConditionalQuery[],
        Tuple{ProbAtom, Bool}[],
        Tuple{ProbAtom, Bool}[],
    )
end

function Base.copy(prog::ProbLogProgram)::ProbLogProgram
    return ProbLogProgram(
        copy(prog.clauses),
        copy(prog.disjunctions),
        copy(prog.queries),
        copy(prog.conditional_queries),
        copy(prog.evidence),
        copy(prog.interventions),
    )
end

function Base.show(io::IO, prog::ProbLogProgram)
    print(
        io,
        "ProbLogProgram(",
        length(prog.clauses),
        " clauses, ",
        length(prog.disjunctions),
        " disjunctions, ",
        length(prog.queries),
        " queries, ",
        length(prog.conditional_queries),
        " conditional_queries, ",
        length(prog.evidence),
        " evidence, ",
        length(prog.interventions),
        " interventions)",
    )
    return nothing
end

"""
    ProbLogResult{T <: Real}

Exact inference result returned by [`infer`](@ref).

# Fields
- `probabilities::Dict{ProbAtom, T}`: exact query probabilities (`Float64` or `Rational{BigInt}`).
- `evidence_prob::T`: probability of the evidence conjunction (equals `one(T)` when no evidence is present).
- `n_bdd_nodes::Int`: total number of ROBDD nodes allocated during compilation.
- `n_bdd_vars::Int`: total number of Boolean BDD variables allocated.
- `n_strata::Int`: number of strata in the predicate dependency stratification.
- `n_ground_clauses::Int`: total number of grounded clauses and grounded annotated disjunctions.
- `exact::Bool`: `true` when computed in exact `Rational{BigInt}` arithmetic.
"""
struct ProbLogResult{T <: Real}
    probabilities::Dict{ProbAtom, T}
    evidence_prob::T
    n_bdd_nodes::Int
    n_bdd_vars::Int
    n_strata::Int
    n_ground_clauses::Int
    exact::Bool
end

function Base.getindex(r::ProbLogResult, atom::ProbAtom)
    return r.probabilities[atom]
end

function Base.getindex(r::ProbLogResult, s::AbstractString)
    return r.probabilities[parse_atom(s)]
end

function Base.haskey(r::ProbLogResult, atom::ProbAtom)
    return haskey(r.probabilities, atom)
end

function Base.haskey(r::ProbLogResult, s::AbstractString)
    return haskey(r.probabilities, parse_atom(s))
end

function Base.show(io::IO, r::ProbLogResult{T}) where {T}
    print(
        io,
        "ProbLogResult{",
        T,
        "}(",
        length(r.probabilities),
        " queries, P(evidence)=",
        r.evidence_prob,
        ", ",
        r.n_bdd_nodes,
        " BDD nodes, ",
        r.n_bdd_vars,
        " vars, ",
        r.n_strata,
        " strata)",
    )
    return nothing
end

"""
    InterventionComparison{T <: Real}

Structured policy-scenario comparison returned by [`compare_interventions`](@ref).

# Fields
- `scenarios::Vector{Symbol}`: ordered scenario names.
- `queries::Vector{ProbAtom}`: ordered query atoms evaluated across all scenarios.
- `probabilities::Matrix{T}`: `(n_scenarios, n_queries)` matrix of interventional query probabilities.
- `evidence_probs::Vector{T}`: `P(evidence | do(scenario))` for each scenario.
- `exact::Bool`: `true` when computed in exact `Rational{BigInt}` arithmetic.
"""
struct InterventionComparison{T <: Real}
    scenarios::Vector{Symbol}
    queries::Vector{ProbAtom}
    probabilities::Matrix{T}
    evidence_probs::Vector{T}
    exact::Bool
end

function Base.getindex(c::InterventionComparison{T}, scenario::Symbol)::Dict{String, T} where {T}
    idx = findfirst(==(scenario), c.scenarios)
    idx === nothing && throw(KeyError(scenario))
    d = Dict{String, T}()
    for (j, q) in enumerate(c.queries)
        d[string(q)] = c.probabilities[idx, j]
    end
    return d
end

function Base.getindex(
        c::InterventionComparison{T},
        scenario::Symbol,
        query::Union{ProbAtom, AbstractString},
    )::T where {T}
    s_idx = findfirst(==(scenario), c.scenarios)
    s_idx === nothing && throw(KeyError(scenario))
    q_atom = query isa ProbAtom ? query : parse_atom(query)
    q_idx = findfirst(==(q_atom), c.queries)
    q_idx === nothing && throw(KeyError(query))
    return c.probabilities[s_idx, q_idx]
end

function Base.show(io::IO, c::InterventionComparison{T}) where {T}
    println(
        io,
        "InterventionComparison{",
        T,
        "}(",
        length(c.scenarios),
        " scenarios × ",
        length(c.queries),
        " queries):",
    )
    if isempty(c.scenarios) || isempty(c.queries)
        return nothing
    end
    q_names = String[string(q) for q in c.queries]
    s_names = String[string(s) for s in c.scenarios]
    s_width = max(length("scenario"), maximum(length, s_names))
    col_widths = Int[
        max(
            length(q_names[j]),
            maximum(
                i -> length(_fmt_prob(c.probabilities[i, j], c.exact)),
                1:length(c.scenarios),
            ),
        ) for j in 1:length(c.queries)
    ]
    print(io, "  ", rpad("scenario", s_width))
    for j in 1:length(q_names)
        print(io, " | ", lpad(q_names[j], col_widths[j]))
    end
    println(io)
    print(io, "  ", repeat("-", s_width))
    for j in 1:length(q_names)
        print(io, "-+-", repeat("-", col_widths[j]))
    end
    for i in 1:length(c.scenarios)
        println(io)
        print(io, "  ", rpad(s_names[i], s_width))
        for j in 1:length(q_names)
            print(io, " | ", lpad(_fmt_prob(c.probabilities[i, j], c.exact), col_widths[j]))
        end
    end
    return nothing
end

function _fmt_prob(x::Real, exact::Bool)::String
    return exact ? string(x) : string(round(Float64(x); digits = 6))
end
