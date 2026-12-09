# Reduced Ordered Binary Decision Diagram (ROBDD) engine and exact generic WMC.

"""
    BDD_FALSE :: Int32

Terminal ROBDD node identifier representing logical `false` (`Int32(1)`).
"""
const BDD_FALSE = Int32(1)

"""
    BDD_TRUE :: Int32

Terminal ROBDD node identifier representing logical `true` (`Int32(2)`).
"""
const BDD_TRUE = Int32(2)

"""
    BDDNode(var::Int32, low::Int32, high::Int32)

An immutable node in a Reduced Ordered Binary Decision Diagram.

Terminal nodes have `var == Int32(0)`. Internal nodes have `var >= Int32(1)` with
`low != high`, where `low` is the cofactor for `var = false` and `high` is the cofactor
for `var = true`.
"""
struct BDDNode
    var::Int32
    low::Int32
    high::Int32
end

"""
    BDDManager(; max_nodes::Int = 500_000)

Hash-consed manager for canonical Reduced Ordered Binary Decision Diagrams (ROBDDs).

Maintains a unique table guaranteeing canonical node identifiers (so logical equivalence of
Boolean formulas is an ``O(1)`` integer comparison) and dedicated operation caches for
`and`, `or`, `not`, and `ite`. Exceeding `max_nodes` throws [`ProbLogBudgetError`](@ref).
"""
mutable struct BDDManager
    nodes::Vector{BDDNode}
    unique_table::Dict{BDDNode, Int32}
    and_cache::Dict{Tuple{Int32, Int32}, Int32}
    or_cache::Dict{Tuple{Int32, Int32}, Int32}
    not_cache::Dict{Int32, Int32}
    ite_cache::Dict{Tuple{Int32, Int32, Int32}, Int32}
    n_vars::Int32
    max_nodes::Int
end

function BDDManager(; max_nodes::Int = 500_000)
    max_nodes >= 2 ||
        throw(ProbLogDomainError("max_nodes must be >= 2, got $(max_nodes)"))
    nodes = BDDNode[
        BDDNode(Int32(0), BDD_FALSE, BDD_FALSE),
        BDDNode(Int32(0), BDD_TRUE, BDD_TRUE),
    ]
    return BDDManager(
        nodes,
        Dict{BDDNode, Int32}(),
        Dict{Tuple{Int32, Int32}, Int32}(),
        Dict{Tuple{Int32, Int32}, Int32}(),
        Dict{Int32, Int32}(),
        Dict{Tuple{Int32, Int32, Int32}, Int32}(),
        Int32(0),
        max_nodes,
    )
end

@inline bdd_is_terminal(id::Int32)::Bool = id <= BDD_TRUE
@inline bdd_is_false(id::Int32)::Bool = id == BDD_FALSE
@inline bdd_is_true(id::Int32)::Bool = id == BDD_TRUE

"""
    bdd_mk!(mgr::BDDManager, var::Int32, low::Int32, high::Int32) -> Int32

Return the canonical ROBDD node identifier for `ITE(var, high, low)`, applying the
reduction rule (`low == high => low`) and unique-table lookup.
"""
function bdd_mk!(mgr::BDDManager, var::Int32, low::Int32, high::Int32)::Int32
    low == high && return low
    node = BDDNode(var, low, high)
    existing = get(mgr.unique_table, node, Int32(0))
    existing != Int32(0) && return existing
    if length(mgr.nodes) >= mgr.max_nodes
        throw(
            ProbLogBudgetError(
                :bdd_nodes,
                mgr.max_nodes,
                "ROBDD node budget ($(mgr.max_nodes)) exceeded during compilation",
            ),
        )
    end
    push!(mgr.nodes, node)
    id = Int32(length(mgr.nodes))
    mgr.unique_table[node] = id
    return id
end

"""
    bdd_var!(mgr::BDDManager) -> Int32

Allocate a new ROBDD variable index and return the node identifier for its positive literal.
"""
function bdd_var!(mgr::BDDManager)::Int32
    mgr.n_vars += Int32(1)
    return bdd_mk!(mgr, mgr.n_vars, BDD_FALSE, BDD_TRUE)
end

"""
    bdd_and!(mgr::BDDManager, f::Int32, g::Int32) -> Int32

Compute the canonical ROBDD for the conjunction ``f \\wedge g``.
"""
function bdd_and!(mgr::BDDManager, f::Int32, g::Int32)::Int32
    (f == BDD_FALSE || g == BDD_FALSE) && return BDD_FALSE
    f == BDD_TRUE && return g
    g == BDD_TRUE && return f
    f == g && return f

    key = f < g ? (f, g) : (g, f)
    cached = get(mgr.and_cache, key, Int32(0))
    cached != Int32(0) && return cached

    fn = mgr.nodes[f]
    gn = mgr.nodes[g]
    fvar = fn.var
    gvar = gn.var
    topvar = min(fvar, gvar)

    f_low = fvar == topvar ? fn.low : f
    f_high = fvar == topvar ? fn.high : f
    g_low = gvar == topvar ? gn.low : g
    g_high = gvar == topvar ? gn.high : g

    low = bdd_and!(mgr, f_low, g_low)
    high = bdd_and!(mgr, f_high, g_high)
    res = bdd_mk!(mgr, topvar, low, high)
    mgr.and_cache[key] = res
    return res
end

"""
    bdd_or!(mgr::BDDManager, f::Int32, g::Int32) -> Int32

Compute the canonical ROBDD for the disjunction ``f \\vee g``.
"""
function bdd_or!(mgr::BDDManager, f::Int32, g::Int32)::Int32
    (f == BDD_TRUE || g == BDD_TRUE) && return BDD_TRUE
    f == BDD_FALSE && return g
    g == BDD_FALSE && return f
    f == g && return f

    key = f < g ? (f, g) : (g, f)
    cached = get(mgr.or_cache, key, Int32(0))
    cached != Int32(0) && return cached

    fn = mgr.nodes[f]
    gn = mgr.nodes[g]
    fvar = fn.var
    gvar = gn.var
    topvar = min(fvar, gvar)

    f_low = fvar == topvar ? fn.low : f
    f_high = fvar == topvar ? fn.high : f
    g_low = gvar == topvar ? gn.low : g
    g_high = gvar == topvar ? gn.high : g

    low = bdd_or!(mgr, f_low, g_low)
    high = bdd_or!(mgr, f_high, g_high)
    res = bdd_mk!(mgr, topvar, low, high)
    mgr.or_cache[key] = res
    return res
end

"""
    bdd_not!(mgr::BDDManager, f::Int32) -> Int32

Compute the canonical ROBDD for the negation ``\\neg f``.
"""
function bdd_not!(mgr::BDDManager, f::Int32)::Int32
    f == BDD_TRUE && return BDD_FALSE
    f == BDD_FALSE && return BDD_TRUE

    cached = get(mgr.not_cache, f, Int32(0))
    cached != Int32(0) && return cached

    fn = mgr.nodes[f]
    low = bdd_not!(mgr, fn.low)
    high = bdd_not!(mgr, fn.high)
    res = bdd_mk!(mgr, fn.var, low, high)
    mgr.not_cache[f] = res
    return res
end

"""
    bdd_ite!(mgr::BDDManager, f::Int32, g::Int32, h::Int32) -> Int32

Compute the canonical ROBDD for the if-then-else operation
``(f \\wedge g) \\vee (\\neg f \\wedge h)``.
"""
function bdd_ite!(mgr::BDDManager, f::Int32, g::Int32, h::Int32)::Int32
    f == BDD_TRUE && return g
    f == BDD_FALSE && return h
    g == h && return g
    (g == BDD_TRUE && h == BDD_FALSE) && return f
    (g == BDD_FALSE && h == BDD_TRUE) && return bdd_not!(mgr, f)

    key = (f, g, h)
    cached = get(mgr.ite_cache, key, Int32(0))
    cached != Int32(0) && return cached

    fn = mgr.nodes[f]
    gn = mgr.nodes[g]
    hn = mgr.nodes[h]
    fvar = bdd_is_terminal(f) ? typemax(Int32) : fn.var
    gvar = bdd_is_terminal(g) ? typemax(Int32) : gn.var
    hvar = bdd_is_terminal(h) ? typemax(Int32) : hn.var
    topvar = min(fvar, min(gvar, hvar))

    f_low = fvar == topvar ? fn.low : f
    f_high = fvar == topvar ? fn.high : f
    g_low = gvar == topvar ? gn.low : g
    g_high = gvar == topvar ? gn.high : g
    h_low = hvar == topvar ? hn.low : h
    h_high = hvar == topvar ? hn.high : h

    low = bdd_ite!(mgr, f_low, g_low, h_low)
    high = bdd_ite!(mgr, f_high, g_high, h_high)
    res = bdd_mk!(mgr, topvar, low, high)
    mgr.ite_cache[key] = res
    return res
end

function _bdd_wmc_rec(
        mgr::BDDManager,
        node::Int32,
        weights_true::AbstractVector{T},
        weights_false::AbstractVector{T},
        cache::Dict{Int32, T},
    )::T where {T <: Real}
    node == BDD_TRUE && return one(T)
    node == BDD_FALSE && return zero(T)
    if haskey(cache, node)
        return cache[node]
    end
    n = mgr.nodes[node]
    v_low = _bdd_wmc_rec(mgr, n.low, weights_true, weights_false, cache)
    v_high = _bdd_wmc_rec(mgr, n.high, weights_true, weights_false, cache)
    res = weights_false[n.var] * v_low + weights_true[n.var] * v_high
    cache[node] = res
    return res
end

"""
    bdd_wmc(mgr::BDDManager, node::Int32,
            weights_true::AbstractVector{T},
            weights_false::AbstractVector{T}) -> T where {T <: Real}

Compute the exact weighted model count of `node` via memoised bottom-up traversal.

`weights_true[v]` and `weights_false[v]` give the positive and negative literal weights
for variable `v` (`1 <= v <= mgr.n_vars`, satisfying `weights_true[v] + weights_false[v] == 1`).
Generic over `T` (including `Float64` and exact `Rational{BigInt}`).
"""
function bdd_wmc(
        mgr::BDDManager,
        node::Int32,
        weights_true::AbstractVector{T},
        weights_false::AbstractVector{T},
    )::T where {T <: Real}
    node == BDD_TRUE && return one(T)
    node == BDD_FALSE && return zero(T)
    cache = Dict{Int32, T}()
    return _bdd_wmc_rec(mgr, node, weights_true, weights_false, cache)
end
