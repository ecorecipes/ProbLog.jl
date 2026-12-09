# ProbLog source parser and programmatic builder API.

# ─── Low-Level Splitting & Scanning Helpers ───────────────────────────────────

function _strip_comments(source::AbstractString)::String
    io = IOBuffer()
    for line in split(source, '\n')
        ci = findfirst('%', line)
        if ci !== nothing
            write(io, SubString(line, firstindex(line), prevind(line, ci)))
        else
            write(io, line)
        end
        write(io, '\n')
    end
    return String(take!(io))
end

function _split_statements(text::AbstractString)::Vector{String}
    stmts = String[]
    len = lastindex(text)
    len == 0 && return stmts

    depth = 0
    start_idx = firstindex(text)
    i = start_idx
    while i <= len
        c = text[i]
        if c == '('
            depth += 1
        elseif c == ')'
            depth -= 1
            depth < 0 &&
                throw(ProbLogParseError("Unbalanced closing parenthesis ')'", text[start_idx:i]))
        elseif c == '.' && depth == 0
            # Distinguish decimal point from statement terminator.
            has_next = i < len
            next_is_digit = has_next && isdigit(text[nextind(text, i)])
            prev_allows_dec = if i == firstindex(text)
                true
            else
                pc = text[prevind(text, i)]
                isdigit(pc) || pc in (' ', '\t', '\n', '\r', ';', '(', '/', '+', '-')
            end
            is_decimal = next_is_digit && prev_allows_dec
            if !is_decimal
                piece = i == start_idx ? "" : text[start_idx:prevind(text, i)]
                push!(stmts, String(piece))
                start_idx = nextind(text, i)
            end
        end
        i = nextind(text, i)
    end
    depth != 0 && throw(ProbLogParseError("Unclosed parenthesis '(' in program"))
    if start_idx <= len
        trailing = strip(text[start_idx:len])
        if !isempty(trailing)
            throw(
                ProbLogParseError(
                    "Missing trailing '.' at end of statement",
                    trailing,
                ),
            )
        end
    end
    return stmts
end

function _split_top_level(s::AbstractString, delim::Char)::Vector{String}
    parts = String[]
    depth = 0
    len = lastindex(s)
    len == 0 && return parts
    start_idx = firstindex(s)
    i = start_idx
    while i <= len
        c = s[i]
        if c == '('
            depth += 1
        elseif c == ')'
            depth -= 1
            depth < 0 && throw(ProbLogParseError("Unbalanced ')'", s))
        elseif c == delim && depth == 0
            piece = i == start_idx ? "" : s[start_idx:prevind(s, i)]
            push!(parts, String(piece))
            start_idx = nextind(s, i)
        end
        i = nextind(s, i)
    end
    depth != 0 && throw(ProbLogParseError("Unbalanced '('", s))
    tail = start_idx <= len ? s[start_idx:len] : ""
    push!(parts, String(tail))
    return parts
end

function _find_top_level_op(s::AbstractString, op::AbstractString)::Union{Nothing, UnitRange{Int}}
    depth = 0
    len = lastindex(s)
    i = firstindex(s)
    op_n = ncodeunits(op)
    while i <= len
        c = s[i]
        if c == '('
            depth += 1
        elseif c == ')'
            depth -= 1
            depth < 0 && throw(ProbLogParseError("Unbalanced ')'", s))
        elseif depth == 0 && i + op_n - 1 <= ncodeunits(s)
            end_i = prevind(s, i + op_n)
            if SubString(s, i, end_i) == op
                return i:end_i
            end
        end
        i = nextind(s, i)
    end
    depth != 0 && throw(ProbLogParseError("Unbalanced '('", s))
    return nothing
end

function _split_head_body(s::AbstractString)::Tuple{String, Union{Nothing, String}}
    r1 = _find_top_level_op(s, ":-")
    r2 = _find_top_level_op(s, "<-")
    r = if r1 === nothing
        r2
    elseif r2 === nothing
        r1
    else
        first(r1) < first(r2) ? r1 : r2
    end
    r === nothing && return (String(strip(s)), nothing)
    head_s = first(r) == firstindex(s) ? "" : s[firstindex(s):prevind(s, first(r))]
    body_s = last(r) >= lastindex(s) ? "" : s[nextind(s, last(r)):lastindex(s)]
    return (String(strip(head_s)), String(strip(body_s)))
end

function _is_valid_predicate(s::AbstractString)::Bool
    return occursin(r"^[a-z][a-zA-Z0-9_]*$", s)
end

function _is_valid_term(s::AbstractString)::Bool
    return occursin(r"^[a-zA-Z0-9_][a-zA-Z0-9_\-]*$", s)
end

function _process_term(raw::AbstractString, wc::Ref{Int})::String
    arg = strip(raw)
    isempty(arg) && throw(ProbLogParseError("Empty term argument"))
    if arg == "_"
        wc[] += 1
        return "_W$(wc[])"
    end
    _is_valid_term(arg) || throw(ProbLogParseError("Invalid term literal", arg))
    return String(arg)
end

function _parse_atom_impl(raw::AbstractString, wc::Ref{Int})::ProbAtom
    s = strip(raw)
    isempty(s) && throw(ProbLogParseError("Empty atom"))

    negated = false
    if startswith(s, "\\+")
        negated = true
        s = strip(s[nextind(s, nextind(s, firstindex(s))):end])
    elseif occursin(r"^not[\s]+", s)
        negated = true
        s = strip(replace(s, r"^not[\s]+" => ""; count = 1))
    elseif startswith(s, "not(") && endswith(s, ")")
        # Check whether the outer parentheses belong to `not(...)`.
        inner = s[nextind(s, firstindex(s), 4):prevind(s, lastindex(s))]
        depth = 0
        valid_outer = true
        for c in inner
            if c == '('
                depth += 1
            elseif c == ')'
                depth -= 1
                if depth < 0
                    valid_outer = false
                    break
                end
            end
        end
        if valid_outer && depth == 0
            inner_atom = _parse_atom_impl(inner, wc)
            inner_atom.negated &&
                throw(ProbLogParseError("Double negation is not permitted in atom", raw))
            return ProbAtom(inner_atom.predicate, inner_atom.args, true)
        end
    end

    isempty(s) && throw(ProbLogParseError("Missing atom after negation operator", raw))
    if startswith(s, "\\+") || occursin(r"^not[\s]+", s)
        throw(ProbLogParseError("Double negation is not permitted in atom", raw))
    end

    open_idx = findfirst('(', s)
    if open_idx === nothing
        occursin(')', s) && throw(ProbLogParseError("Unexpected ')' in atom", raw))
        _is_valid_predicate(s) ||
            throw(ProbLogParseError("Invalid predicate name", s))
        return ProbAtom(Symbol(s), String[], negated)
    end

    endswith(s, ")") || throw(ProbLogParseError("Missing closing ')' in atom", raw))
    pred_str = strip(s[firstindex(s):prevind(s, open_idx)])
    _is_valid_predicate(pred_str) ||
        throw(ProbLogParseError("Invalid predicate name", pred_str))

    args_str = s[nextind(s, open_idx):prevind(s, lastindex(s))]
    isempty(strip(args_str)) &&
        throw(ProbLogParseError("Empty argument list '()' is not permitted", raw))
    raw_args = _split_top_level(args_str, ',')
    args = Vector{String}(undef, length(raw_args))
    for (k, a) in enumerate(raw_args)
        args[k] = _process_term(a, wc)
    end
    return ProbAtom(Symbol(pred_str), args, negated)
end

"""
    parse_atom(source::AbstractString) -> ProbAtom

Parse a single ProbLog atom string (positive or negated, ground or non-ground).

# Examples
```jldoctest
julia> parse_atom("feeds_on(orca, grey_seal)")
feeds_on(orca,grey_seal)

julia> parse_atom("\\\\+urchins_controlled")
\\+urchins_controlled
```
"""
function parse_atom(source::AbstractString)::ProbAtom
    wc = Ref(0)
    return _parse_atom_impl(source, wc)
end

function _parse_body_impl(
        body_str::AbstractString,
        wc::Ref{Int},
    )::Tuple{Vector{ProbAtom}, Vector{ProbConstraint}}
    s = strip(body_str)
    isempty(s) && throw(ProbLogParseError("Empty rule body"))
    parts = _split_top_level(s, ',')
    atoms = ProbAtom[]
    constraints = ProbConstraint[]
    for raw_part in parts
        p = strip(raw_part)
        isempty(p) && throw(ProbLogParseError("Empty literal in rule body", body_str))
        p == "true" && continue

        # Inequality constraints: \==, !=, \=
        neq_range = _find_top_level_op(p, "\\==")
        neq_range === nothing && (neq_range = _find_top_level_op(p, "!="))
        neq_range === nothing && (neq_range = _find_top_level_op(p, "\\="))
        if neq_range !== nothing
            lhs_raw = first(neq_range) == firstindex(p) ? "" :
                p[firstindex(p):prevind(p, first(neq_range))]
            rhs_raw = last(neq_range) >= lastindex(p) ? "" :
                p[nextind(p, last(neq_range)):lastindex(p)]
            lhs = _process_term(lhs_raw, wc)
            rhs = _process_term(rhs_raw, wc)
            push!(constraints, ProbConstraint(:neq, lhs, rhs))
            continue
        end

        # Equality constraints: ==, =
        eq_range = _find_top_level_op(p, "==")
        eq_range === nothing && (eq_range = _find_top_level_op(p, "="))
        if eq_range !== nothing
            lhs_raw = first(eq_range) == firstindex(p) ? "" :
                p[firstindex(p):prevind(p, first(eq_range))]
            rhs_raw = last(eq_range) >= lastindex(p) ? "" :
                p[nextind(p, last(eq_range)):lastindex(p)]
            lhs = _process_term(lhs_raw, wc)
            rhs = _process_term(rhs_raw, wc)
            push!(constraints, ProbConstraint(:eq, lhs, rhs))
            continue
        end

        push!(atoms, _parse_atom_impl(p, wc))
    end
    return atoms, constraints
end

function _parse_statement!(prog::ProbLogProgram, raw_stmt::AbstractString, wc::Ref{Int})
    s = strip(raw_stmt)
    isempty(s) && return nothing

    # Directive: :- unknown(fail).
    if startswith(s, ":-")
        dir = strip(s[nextind(s, nextind(s, firstindex(s))):end])
        if occursin(r"^unknown\(\s*fail\s*\)$", dir)
            return nothing
        end
        throw(ProbLogParseError("Unsupported directive", s))
    end

    head_str, body_str = _split_head_body(s)
    isempty(head_str) && throw(ProbLogParseError("Empty clause head", s))

    # Query directives: query(atom). or query(atom) :- body.
    if startswith(head_str, "query(") && endswith(head_str, ")")
        inner = strip(head_str[nextind(head_str, firstindex(head_str), 6):prevind(head_str, lastindex(head_str))])
        q_atom = _parse_atom_impl(inner, wc)
        if body_str === nothing
            push!(prog.queries, q_atom)
        else
            b_atoms, b_constraints = _parse_body_impl(body_str, wc)
            push!(prog.conditional_queries, ConditionalQuery(q_atom, b_atoms, b_constraints))
        end
        return nothing
    end

    # Evidence directives: evidence(atom, true/false).
    if startswith(head_str, "evidence(") && endswith(head_str, ")")
        body_str !== nothing &&
            throw(ProbLogParseError("evidence/2 directive cannot have a rule body", s))
        inner = strip(head_str[nextind(head_str, firstindex(head_str), 9):prevind(head_str, lastindex(head_str))])
        ev_parts = _split_top_level(inner, ',')
        if length(ev_parts) == 2
            ev_atom = _parse_atom_impl(ev_parts[1], wc)
            val_str = strip(ev_parts[2])
            if val_str == "true"
                ev_val = true
            elseif val_str == "false"
                ev_val = false
            else
                throw(
                    ProbLogParseError(
                        "Second argument of evidence/2 must be `true` or `false`",
                        val_str,
                    ),
                )
            end
            push!(prog.evidence, (ev_atom, ev_val))
            return nothing
        elseif length(ev_parts) == 1
            ev_atom = _parse_atom_impl(ev_parts[1], wc)
            if ev_atom.negated
                push!(prog.evidence, (positive_atom(ev_atom), false))
            else
                push!(prog.evidence, (ev_atom, true))
            end
            return nothing
        else
            throw(ProbLogParseError("evidence directive expects 1 or 2 arguments", s))
        end
    end

    body_atoms = ProbAtom[]
    constraints = ProbConstraint[]
    if body_str !== nothing
        body_atoms, constraints = _parse_body_impl(body_str, wc)
    end

    # Check for annotated disjunction (top-level ';')
    head_parts = _split_top_level(head_str, ';')
    if length(head_parts) > 1
        ad_heads = Tuple{Rational{BigInt}, ProbAtom}[]
        for hp in head_parts
            hp_s = strip(hp)
            isempty(hp_s) &&
                throw(ProbLogParseError("Empty disjunct in annotated disjunction", s))
            sep = _find_top_level_op(hp_s, "::")
            sep === nothing && throw(
                ProbLogParseError(
                    "Every disjunct in an annotated disjunction must specify `p::atom`",
                    hp_s,
                ),
            )
            p_str = first(sep) == firstindex(hp_s) ? "" :
                hp_s[firstindex(hp_s):prevind(hp_s, first(sep))]
            a_str = last(sep) >= lastindex(hp_s) ? "" :
                hp_s[nextind(hp_s, last(sep)):lastindex(hp_s)]
            p = _parse_prob_literal(p_str)
            atom = _parse_atom_impl(a_str, wc)
            push!(ad_heads, (p, atom))
        end
        push!(prog.disjunctions, AnnotatedDisjunction(ad_heads, body_atoms, constraints))
        return nothing
    end

    # Single-head clause (probabilistic or deterministic)
    sep = _find_top_level_op(head_str, "::")
    if sep !== nothing
        p_str = first(sep) == firstindex(head_str) ? "" :
            head_str[firstindex(head_str):prevind(head_str, first(sep))]
        a_str = last(sep) >= lastindex(head_str) ? "" :
            head_str[nextind(head_str, last(sep)):lastindex(head_str)]
        prob = _parse_prob_literal(p_str)
        head_atom = _parse_atom_impl(a_str, wc)
        push!(prog.clauses, ProbClause(prob, head_atom, body_atoms, constraints))
    else
        head_atom = _parse_atom_impl(head_str, wc)
        push!(prog.clauses, ProbClause(one(Rational{BigInt}), head_atom, body_atoms, constraints))
    end
    return nothing
end

"""
    parse_problog(source::AbstractString) -> ProbLogProgram

Parse a ProbLog program from `source`.

Supports:
- Probabilistic and deterministic facts: `0.85::otters_present.`, `1/3::coin.`, `site(s1).`
- Probabilistic and deterministic rules (`:-` and `<-`): `0.8::kelp_healthy :- otters_present.`
- Annotated disjunctions: `0.2::severe(X); 0.5::moderate(X); 0.3::mild(X) :- infected(X).`
- Negation-as-failure: `\\+atom`, `not atom`, `not(atom)`
- Equality and inequality constraints: `X = Y`, `X \\== Y`, `X != Y`
- Anonymous wildcards `_`, line comments `% ...`, `query(atom).`, conditional queries
  `query(atom) :- body.`, and `evidence(atom, true/false).`

All probability literals are parsed directly into exact `Rational{BigInt}` values without
floating-point drift.
"""
function parse_problog(source::AbstractString)::ProbLogProgram
    prog = ProbLogProgram()
    clean = _strip_comments(source)
    stmts = _split_statements(clean)
    wc = Ref(0)
    for stmt in stmts
        _parse_statement!(prog, stmt, wc)
    end
    return prog
end

# ─── Programmatic Builder API ─────────────────────────────────────────────────

@inline _as_atom(a::ProbAtom)::ProbAtom = a
@inline _as_atom(s::AbstractString)::ProbAtom = parse_atom(s)

function _as_body(body)::Vector{ProbAtom}
    atoms = ProbAtom[]
    for item in body
        push!(atoms, _as_atom(item))
    end
    return atoms
end

"""
    add_fact!(prog::ProbLogProgram, prob::Real, atom) -> ProbLogProgram
    add_fact!(prog::ProbLogProgram, atom) -> ProbLogProgram

Append a probabilistic (or deterministic, when `prob` is omitted) fact to `prog`.
`atom` may be a [`ProbAtom`](@ref) or a string parseable by [`parse_atom`](@ref).
"""
function add_fact!(
        prog::ProbLogProgram,
        prob::Real,
        atom::Union{ProbAtom, AbstractString},
    )::ProbLogProgram
    push!(prog.clauses, ProbClause(_to_exact_prob(prob), _as_atom(atom)))
    return prog
end

function add_fact!(
        prog::ProbLogProgram,
        atom::Union{ProbAtom, AbstractString},
    )::ProbLogProgram
    return add_fact!(prog, one(Rational{BigInt}), atom)
end

"""
    add_rule!(prog::ProbLogProgram, prob::Real, head, body;
              constraints = ProbConstraint[]) -> ProbLogProgram
    add_rule!(prog::ProbLogProgram, head, body;
              constraints = ProbConstraint[]) -> ProbLogProgram

Append a probabilistic (or deterministic) rule `prob::head :- body, constraints.` to `prog`.
"""
function add_rule!(
        prog::ProbLogProgram,
        prob::Real,
        head::Union{ProbAtom, AbstractString},
        body;
        constraints::AbstractVector{ProbConstraint} = ProbConstraint[],
    )::ProbLogProgram
    push!(
        prog.clauses,
        ProbClause(
            _to_exact_prob(prob),
            _as_atom(head),
            _as_body(body),
            ProbConstraint[c for c in constraints],
        ),
    )
    return prog
end

function add_rule!(
        prog::ProbLogProgram,
        head::Union{ProbAtom, AbstractString},
        body;
        constraints::AbstractVector{ProbConstraint} = ProbConstraint[],
    )::ProbLogProgram
    return add_rule!(prog, one(Rational{BigInt}), head, body; constraints = constraints)
end

"""
    add_disjunction!(prog::ProbLogProgram, heads, body = ProbAtom[];
                     constraints = ProbConstraint[]) -> ProbLogProgram

Append an [`AnnotatedDisjunction`](@ref) to `prog`.

`heads` is an iterable of `(prob, atom)` tuples or `prob => atom` pairs, where each `atom`
is a [`ProbAtom`](@ref) or string.
"""
function add_disjunction!(
        prog::ProbLogProgram,
        heads,
        body = ProbAtom[];
        constraints::AbstractVector{ProbConstraint} = ProbConstraint[],
    )::ProbLogProgram
    parsed_heads = Tuple{Rational{BigInt}, ProbAtom}[]
    for item in heads
        p_raw = first(item)
        a_raw = last(item)
        push!(parsed_heads, (_to_exact_prob(p_raw), _as_atom(a_raw)))
    end
    push!(
        prog.disjunctions,
        AnnotatedDisjunction(
            parsed_heads,
            _as_body(body),
            ProbConstraint[c for c in constraints],
        ),
    )
    return prog
end

"""
    add_query!(prog::ProbLogProgram, atom) -> ProbLogProgram

Append a query atom to `prog`.
"""
function add_query!(
        prog::ProbLogProgram,
        atom::Union{ProbAtom, AbstractString},
    )::ProbLogProgram
    push!(prog.queries, _as_atom(atom))
    return prog
end

"""
    add_evidence!(prog::ProbLogProgram, atom, value::Bool) -> ProbLogProgram

Append an observational evidence assertion `(atom, value)` to `prog`.
"""
function add_evidence!(
        prog::ProbLogProgram,
        atom::Union{ProbAtom, AbstractString},
        value::Bool,
    )::ProbLogProgram
    push!(prog.evidence, (_as_atom(atom), value))
    return prog
end

function _normalize_truth_pairs(pairs)::Vector{Tuple{ProbAtom, Bool}}
    out = Tuple{ProbAtom, Bool}[]
    for item in pairs
        a = _as_atom(first(item))
        v = Bool(last(item))
        push!(out, (a, v))
    end
    return out
end

"""
    with_evidence(prog::ProbLogProgram, pairs...) -> ProbLogProgram
    with_evidence(prog::ProbLogProgram, pairs::AbstractVector{<:Pair}) -> ProbLogProgram
    with_evidence(prog::ProbLogProgram, pairs::AbstractDict) -> ProbLogProgram

Return a copy of `prog` augmented with additional observational evidence `atom => Bool`.
Does not mutate `prog`.
"""
function with_evidence(
        prog::ProbLogProgram,
        pairs::Pair{<:Union{ProbAtom, AbstractString}, Bool}...,
    )::ProbLogProgram
    p2 = copy(prog)
    for (k, v) in pairs
        push!(p2.evidence, (_as_atom(k), v))
    end
    return p2
end

function with_evidence(
        prog::ProbLogProgram,
        pairs::Union{AbstractVector{<:Pair}, AbstractDict},
    )::ProbLogProgram
    p2 = copy(prog)
    for (a, v) in _normalize_truth_pairs(pairs)
        push!(p2.evidence, (a, v))
    end
    return p2
end

function _apply_interventions(
        prog::ProbLogProgram,
        new_items::Vector{Tuple{ProbAtom, Bool}},
    )::ProbLogProgram
    seen_in_call = Dict{ProbAtom, Bool}()
    normalized = Tuple{ProbAtom, Bool}[]
    for (raw_atom, raw_val) in new_items
        is_ground(raw_atom) || throw(
            ProbLogSafetyError(
                "Causal intervention atom must be ground, got $(raw_atom)",
            ),
        )
        pos = positive_atom(raw_atom)
        val = raw_atom.negated ? !raw_val : raw_val
        if haskey(seen_in_call, pos) && seen_in_call[pos] != val
            throw(
                ProbLogDomainError(
                    "Conflicting causal interventions for atom $(pos)",
                ),
            )
        end
        seen_in_call[pos] = val
        push!(normalized, (pos, val))
    end

    p2 = copy(prog)
    # Replace any existing intervention on the same atom cleanly, preserving order.
    for (pos, val) in normalized
        idx = findfirst(iv -> positive_atom(iv[1]) == pos, p2.interventions)
        if idx === nothing
            push!(p2.interventions, (pos, val))
        else
            p2.interventions[idx] = (pos, val)
        end
    end
    return p2
end

"""
    intervene(prog::ProbLogProgram, pairs...) -> ProbLogProgram
    intervene(prog::ProbLogProgram, pairs::AbstractVector{<:Pair}) -> ProbLogProgram
    intervene(prog::ProbLogProgram, pairs::AbstractDict) -> ProbLogProgram

Return a copy of `prog` with causal `do`-interventions applied.

Unlike [`with_evidence`](@ref) (which computes observational conditioning
``\\mathbb{P}(Y \\mid X = x)``), `intervene` performs graph surgery: it removes all
incoming ground facts, rules, and annotated-disjunction contributions defining each
intervened ground atom and clamps it deterministically to `true` or `false`, yielding
``\\mathbb{P}(Y \\mid \\mathrm{do}(X = x))``.
"""
function intervene(
        prog::ProbLogProgram,
        pairs::Pair{<:Union{ProbAtom, AbstractString}, Bool}...,
    )::ProbLogProgram
    items = Tuple{ProbAtom, Bool}[(_as_atom(k), v) for (k, v) in pairs]
    return _apply_interventions(prog, items)
end

function intervene(
        prog::ProbLogProgram,
        pairs::Union{AbstractVector{<:Pair}, AbstractDict},
    )::ProbLogProgram
    return _apply_interventions(prog, _normalize_truth_pairs(pairs))
end
