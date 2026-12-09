@testset "Core Types, Parser, ROBDD, and Typed Errors" begin
    @testset "ProbAtom display & helpers" begin
        a1 = parse_atom("otter_present")
        @test a1.predicate === :otter_present
        @test isempty(a1.args)
        @test !a1.negated
        @test string(a1) == "otter_present"
        @test is_ground(a1)

        a2 = parse_atom("feeds_on(orca, grey_seal)")
        @test a2 == ProbAtom(:feeds_on, ["orca", "grey_seal"], false)
        @test string(a2) == "feeds_on(orca,grey_seal)"
        @test is_ground(a2)

        a3 = parse_atom("\\+urchins_controlled")
        @test a3.negated
        @test string(a3) == "\\+urchins_controlled"
        @test positive_atom(a3) == ProbAtom(:urchins_controlled)
        @test negate_atom(positive_atom(a3)) == a3

        a4 = parse_atom("not urchins_controlled")
        a5 = parse_atom("not(urchins_controlled)")
        @test a4 == a3
        @test a5 == a3

        # Predicate starting with "not_" must NOT be treated as negation.
        a6 = parse_atom("not_found(s1)")
        @test !a6.negated
        @test a6.predicate === :not_found
        @test a6.args == ["s1"]

        a7 = parse_atom("site(X)")
        @test !is_ground(a7)
    end

    @testset "Exact Rational{BigInt} probability parsing" begin
        prog = parse_problog(
            """
            % Decimal, scientific, rational, and boundary probability literals
            0.85::a.
            1/3::b.
            0::c.
            1::d.
            2.5e-2::e.
            (2/7)::f.
            0.2::severe(X); 0.5::moderate(X); 0.3::mild(X) :- infected(X).
            infected(s1).
            query(a).
            """,
        )
        @test length(prog.clauses) == 7
        @test all(c -> c.prob isa Rational{BigInt}, prog.clauses)
        @test prog.clauses[1].prob == Rational{BigInt}(17, 20)
        @test prog.clauses[2].prob == Rational{BigInt}(1, 3)
        @test prog.clauses[3].prob == Rational{BigInt}(0, 1)
        @test prog.clauses[4].prob == Rational{BigInt}(1, 1)
        @test prog.clauses[5].prob == Rational{BigInt}(1, 40)
        @test prog.clauses[6].prob == Rational{BigInt}(2, 7)
        @test length(prog.disjunctions) == 1
        ad = prog.disjunctions[1]
        @test sum(first, ad.heads) == Rational{BigInt}(1, 1)
        @test ad.heads[1][1] == Rational{BigInt}(1, 5)
        @test ad.heads[2][1] == Rational{BigInt}(1, 2)
        @test ad.heads[3][1] == Rational{BigInt}(3, 10)
    end

    @testset "Programmatic builder API & immutability of with_evidence/intervene" begin
        prog = ProbLogProgram()
        add_fact!(prog, 0.5, "rain")
        add_fact!(prog, 1 // 3, "wind")
        add_fact!(prog, "site(s1)")
        add_rule!(prog, 0.8, "wet", ["rain"])
        add_rule!(prog, "alert", ["wet", "wind"])
        add_disjunction!(prog, [0.2 => "sev(X)", 0.5 => "mod(X)"], ["site(X)"])
        add_query!(prog, "alert")
        add_query!(prog, "sev(s1)")
        add_evidence!(prog, "site(s1)", true)

        p_ev = with_evidence(prog, "rain" => true)
        p_iv = intervene(prog, "wet" => true)
        @test length(prog.evidence) == 1
        @test length(p_ev.evidence) == 2
        @test isempty(prog.interventions)
        @test length(p_iv.interventions) == 1

        res = infer(p_iv; exact = true)
        @test res["alert"] == 1 // 3
        @test res["sev(s1)"] == 1 // 5
        @test haskey(res, "alert")
        @test !haskey(res, "nonexistent")
        @test occursin("ProbLogResult", string(res))
        @test occursin("ProbLogProgram", string(prog))
    end

    @testset "ROBDD canonical laws, ITE, and generic exact WMC" begin
        mgr = BDDManager()
        x = bdd_var!(mgr)
        y = bdd_var!(mgr)
        z = bdd_var!(mgr)

        # Idempotence, absorption, De Morgan, double negation
        @test bdd_and!(mgr, x, x) == x
        @test bdd_or!(mgr, x, x) == x
        @test bdd_and!(mgr, x, bdd_not!(mgr, x)) == BDD_FALSE
        @test bdd_or!(mgr, x, bdd_not!(mgr, x)) == BDD_TRUE
        @test bdd_not!(mgr, bdd_not!(mgr, x)) == x
        @test bdd_or!(mgr, x, bdd_and!(mgr, x, y)) == x
        @test bdd_not!(mgr, bdd_and!(mgr, x, y)) ==
            bdd_or!(mgr, bdd_not!(mgr, x), bdd_not!(mgr, y))

        # ITE equivalence: ite(x, y, z) == (x & y) | (~x & z)
        ite_xyz = bdd_ite!(mgr, x, y, z)
        manual_xyz = bdd_or!(mgr, bdd_and!(mgr, x, y), bdd_and!(mgr, bdd_not!(mgr, x), z))
        @test ite_xyz == manual_xyz

        # Exact WMC of ite(x, y, z): p_x * p_y + (1 - p_x) * p_z
        wt = Rational{BigInt}[1 // 3, 2 // 5, 3 // 7]
        wf = Rational{BigInt}[1 - p for p in wt]
        expected = (1 // 3) * (2 // 5) + (2 // 3) * (3 // 7)
        @test bdd_wmc(mgr, ite_xyz, wt, wf) == expected
        @test bdd_wmc(mgr, ite_xyz, Float64.(wt), Float64.(wf)) ≈ Float64(expected) atol = 1.0e-15
    end

    @testset "Strict ProbLogDomainError checks" begin
        @test_throws ProbLogDomainError parse_problog("-0.1::a.")
        @test_throws ProbLogDomainError parse_problog("1.2::a.")
        @test_throws ProbLogDomainError parse_problog("1/0::a.")
        @test_throws ProbLogDomainError parse_problog("0.6::a; 0.5::b.")
        @test_throws ProbLogDomainError parse_problog("0.5::a; 0.5::b; 0.01::c.")
        @test_throws ProbLogDomainError add_fact!(ProbLogProgram(), -0.01, "a")
        @test_throws ProbLogDomainError add_fact!(ProbLogProgram(), 1.01, "a")
        @test_throws ProbLogDomainError add_fact!(ProbLogProgram(), NaN, "a")
        @test_throws ProbLogDomainError add_fact!(ProbLogProgram(), Inf, "a")
        @test_throws ProbLogDomainError intervene(parse_problog("0.5::a."), "a" => true, "a" => false)
        @test_throws ProbLogDomainError ProbConstraint(:lt, "X", "Y")
    end

    @testset "Strict ProbLogParseError checks" begin
        @test_throws ProbLogParseError parse_problog("0.5::a") # missing '.'
        @test_throws ProbLogParseError parse_problog("p(a.") # unclosed '('
        @test_throws ProbLogParseError parse_problog("p(a)).") # extra ')'
        @test_throws ProbLogParseError parse_problog("a; b.") # AD missing ::
        @test_throws ProbLogParseError parse_problog("evidence(a, maybe).")
        @test_throws ProbLogParseError parse_problog("p :- \\+ \\+ a.")
        @test_throws ProbLogParseError parse_atom("BadPred(a)")
        @test_throws ProbLogParseError parse_atom("p()")
    end

    @testset "Strict ProbLogSafetyError checks" begin
        # Unbound head variable
        @test_throws ProbLogSafetyError infer(parse_problog("a. p(X) :- a. query(p(a))."))
        # Non-ground fact (no body binding X)
        @test_throws ProbLogSafetyError infer(parse_problog("0.5::b(X). query(b(1))."))
        # Unbound variable in negated literal
        @test_throws ProbLogSafetyError infer(parse_problog("a(1). p :- \\+a(X). query(p)."))
        @test_throws ProbLogSafetyError infer(parse_problog("a(1). p(X) :- \\+a(X). query(p(1))."))
        # Unbound variable in inequality
        @test_throws ProbLogSafetyError infer(parse_problog("a(1). p(X) :- a(Y), X \\== Y. query(p(1))."))
        # Non-ground evidence & intervention
        @test_throws ProbLogSafetyError infer(parse_problog("0.5::a(1). evidence(a(X), true). query(a(1))."))
        @test_throws ProbLogSafetyError intervene(parse_problog("0.5::a(1)."), "a(X)" => true)
        # Safe equality-bound variable MUST succeed
        r_eq = problog_query("a(1). p(X) :- a(Y), X = Y. query(p(1))."; exact = true)
        @test r_eq["p(1)"] == 1 // 1
    end

    @testset "Strict UnstratifiableProbLogError checks (Tarjan SCC)" begin
        # Negative self-loop
        @test_throws UnstratifiableProbLogError infer(parse_problog("p :- \\+p. query(p)."))
        # 2-predicate negative cycle
        @test_throws UnstratifiableProbLogError infer(parse_problog("a :- \\+b. b :- a. query(a)."))
        # 3-predicate cycle containing one negative edge
        @test_throws UnstratifiableProbLogError infer(
            parse_problog("a :- b. b :- c. c :- \\+a. query(a)."),
        )
        # Inhibitory head self-cycle
        @test_throws UnstratifiableProbLogError infer(
            parse_problog("0.5::a. \\+a :- a. query(a)."),
        )
        # Verify error exposes witness cycle
        err = try
            stratify_program(parse_problog("a :- \\+b. b :- a."))
            nothing
        catch e
            e
        end
        @test err isa UnstratifiableProbLogError
        @test !isempty(err.cycle)
        @test occursin("UnstratifiableProbLogError", sprint(showerror, err))
    end

    @testset "Strict ImpossibleEvidenceError checks" begin
        # 0.0 fact observed true
        @test_throws ImpossibleEvidenceError infer(
            parse_problog("0.0::a. evidence(a, true). query(a)."),
        )
        @test_throws ImpossibleEvidenceError infer(
            parse_problog("0.0::a. evidence(a, true). query(a).");
            exact = true,
        )
        # Contradictory evidence on same atom
        @test_throws ImpossibleEvidenceError infer(
            parse_problog("0.5::a. evidence(a, true). evidence(a, false). query(a)."),
        )
        # Impossible derived atom observed true
        @test_throws ImpossibleEvidenceError infer(
            parse_problog("0.5::a. b :- a, \\+a. evidence(b, true). query(a)."),
        )
        # Undefined atom observed true
        @test_throws ImpossibleEvidenceError infer(
            parse_problog("0.5::a. evidence(ghost, true). query(a)."),
        )
        # Mutually exclusive AD heads both observed true
        @test_throws ImpossibleEvidenceError infer(
            parse_problog("0.3::severe; 0.7::mild. evidence(severe, true). evidence(mild, true). query(severe)."),
        )
        # Contradictory intervention + evidence
        @test_throws ImpossibleEvidenceError infer(
            with_evidence(intervene(parse_problog("0.5::a. query(a)."), "a" => true), "a" => false),
        )
        # Undefined atom observed false is trivially valid (P = 1)
        r_ok = problog_query("0.5::a. evidence(ghost, false). query(a)."; exact = true)
        @test r_ok["a"] == 1 // 2
    end

    @testset "Strict ProbLogBudgetError checks" begin
        # Tight grounding budget
        @test_throws ProbLogBudgetError ground_program(
            parse_problog("a(1). a(2). a(3). a(4).");
            max_ground_clauses = 2,
        )
        # Tight BDD node budget
        @test_throws ProbLogBudgetError infer(
            parse_problog("0.5::a. 0.5::b. 0.5::c. q :- a, b, c. query(q).");
            max_bdd_nodes = 4,
        )
        # Tight iteration budget on 3-step chain
        @test_throws ProbLogBudgetError infer(
            parse_problog(
                """
                0.5::e(1,2). 0.5::e(2,3). 0.5::e(3,4).
                p(X,Y) :- e(X,Y).
                p(X,Y) :- e(X,Z), p(Z,Y).
                query(p(1,4)).
                """,
            );
            max_iterations = 1,
        )
    end
end
