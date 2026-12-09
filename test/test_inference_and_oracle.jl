@testset "Exact Stratified Inference vs Independent Possible-Worlds Oracle" begin
    # Helper asserting ZERO-tolerance Rational{BigInt} equality against the brute-force
    # truth-table oracle AND Float64 agreement.
    function check_exact_vs_oracle(prog::ProbLogProgram)
        res_exact = infer(prog; exact = true)
        res_float = infer(prog; exact = false)
        oracle_probs, oracle_ev = _brute_force_wmc(prog)
        @test res_exact.evidence_prob == oracle_ev
        @test res_float.evidence_prob ≈ Float64(oracle_ev) atol = 1.0e-12
        @test Set(keys(res_exact.probabilities)) == Set(keys(oracle_probs))
        for (atom, p_oracle) in oracle_probs
            @test res_exact.probabilities[atom] == p_oracle
            @test res_float.probabilities[atom] ≈ Float64(p_oracle) atol = 1.0e-12
        end
        return res_exact
    end

    @testset "1. Otter–urchin–kelp ecological trophic cascade (baseline, evidence, do-intervention)" begin
        kelp_prog = parse_problog(
            """
            % Confounder: orca predation suppresses sea otters and directly disturbs fishery
            0.3::orca_predation.
            0.25::warm_anomaly.

            % Sea otter persistence depends on absence of orca predation
            0.85::otters_present :- \\+orca_predation.
            0.20::otters_present :- orca_predation.

            % Urchin control depends on sea otters
            0.90::urchins_controlled :- otters_present.
            0.15::urchins_controlled :- \\+otters_present.

            % Healthy kelp requires controlled urchins and cool water (or resilience)
            0.95::kelp_healthy :- urchins_controlled, \\+warm_anomaly.
            0.55::kelp_healthy :- urchins_controlled, warm_anomaly.
            0.10::kelp_healthy :- \\+urchins_controlled, \\+warm_anomaly.

            % Coastal fishery viability depends on kelp AND absence of orca disturbance
            0.90::fishery_viable :- kelp_healthy, \\+orca_predation.
            0.50::fishery_viable :- kelp_healthy, orca_predation.
            0.20::fishery_viable :- \\+kelp_healthy, \\+orca_predation.

            query(orca_predation).
            query(otters_present).
            query(urchins_controlled).
            query(kelp_healthy).
            query(fishery_viable).
            """,
        )

        # Baseline
        r_base = check_exact_vs_oracle(kelp_prog)
        @test r_base.n_strata >= 2

        # Observational conditioning: evidence(otters_present, true / false)
        r_ev_t = check_exact_vs_oracle(with_evidence(kelp_prog, "otters_present" => true))
        r_ev_f = check_exact_vs_oracle(with_evidence(kelp_prog, "otters_present" => false))

        # Causal do-interventions: do(otters_present = true / false)
        r_do_t = check_exact_vs_oracle(intervene(kelp_prog, "otters_present" => true))
        r_do_f = check_exact_vs_oracle(intervene(kelp_prog, "otters_present" => false))

        # Observational seeing otters updates upstream belief about orca predation,
        # whereas causally reintroducing otters leaves orca_predation at its prior 3//10!
        @test r_ev_t["orca_predation"] < 3 // 10
        @test r_ev_f["orca_predation"] > 3 // 10
        @test r_do_t["orca_predation"] == 3 // 10
        @test r_do_f["orca_predation"] == 3 // 10

        # Consequently, P(fishery_viable | evidence(otters=true)) != P(fishery_viable | do(otters=true))!
        @test r_ev_t["fishery_viable"] != r_do_t["fishery_viable"]
        @test r_do_t["kelp_healthy"] > r_base["kelp_healthy"] > r_do_f["kelp_healthy"]

        # Compare interventions API
        comp = compare_interventions(
            kelp_prog,
            [
                :baseline => Pair{String, Bool}[],
                :reintroduce_otters => ["otters_present" => true],
                :no_otters => ["otters_present" => false],
            ];
            exact = true,
        )
        @test comp[:reintroduce_otters, "kelp_healthy"] == r_do_t["kelp_healthy"]
        @test comp[:baseline, "kelp_healthy"] == r_base["kelp_healthy"]
        @test comp[:no_otters, "kelp_healthy"] == r_do_f["kelp_healthy"]
        @test comp[:reintroduce_otters]["orca_predation"] == 3 // 10
        @test occursin("reintroduce_otters", string(comp))
    end

    @testset "2. UK ash dieback woodland management (ADs, conditional queries, interventions)" begin
        ash_prog = parse_problog(
            """
            % Conditional query placed BEFORE rules (tests post-grounding resolution!)
            query(canopy_loss(S)) :- infected(S).
            query(severe(S)) :- stand(S).

            stand(wytham).
            stand(norfolk).

            0.6::spores_present(wytham).
            0.8::spores_present(norfolk).
            0.25::tolerant_stock(wytham).
            0.10::tolerant_stock(norfolk).

            0.85::infected(S) :- stand(S), spores_present(S), \\+tolerant_stock(S).
            0.35::infected(S) :- stand(S), spores_present(S), tolerant_stock(S).

            % Mutually exclusive severity classes given infection
            0.2::severe(S); 0.5::moderate(S); 0.3::mild(S) :- infected(S).

            0.9::canopy_loss(S) :- severe(S).
            0.4::canopy_loss(S) :- moderate(S).
            0.05::canopy_loss(S) :- mild(S).

            % Verify mutual exclusivity directly in the logic
            both_sev_mod(S) :- severe(S), moderate(S).
            query(both_sev_mod(wytham)).
            query(infected(wytham)).
            """,
        )

        r_ash = check_exact_vs_oracle(ash_prog)
        @test r_ash["both_sev_mod(wytham)"] == 0 // 1
        @test haskey(r_ash, "canopy_loss(wytham)")
        @test haskey(r_ash, "canopy_loss(norfolk)")

        # Exact severity marginal identity: P(severe(S)) == (2//10) * P(infected(S))
        @test r_ash["severe(wytham)"] == (1 // 5) * r_ash["infected(wytham)"]

        # Intervene by planting tolerant stock in Norfolk
        r_plant = check_exact_vs_oracle(intervene(ash_prog, "tolerant_stock(norfolk)" => true))
        @test r_plant["canopy_loss(norfolk)"] < r_ash["canopy_loss(norfolk)"]
        @test r_plant["canopy_loss(wytham)"] == r_ash["canopy_loss(wytham)"]
    end

    @testset "3. Diamond, shared-parent, and cyclic 4-node graph reachability" begin
        # Cyclic 4-node directed graph with chords + inequality constraint
        cyclic_prog = parse_problog(
            """
            0.6::edge(1, 2).
            0.5::edge(2, 3).
            0.7::edge(3, 4).
            0.4::edge(4, 1).
            0.3::edge(1, 3).
            0.2::edge(2, 4).

            path(X, Y) :- edge(X, Y).
            path(X, Y) :- edge(X, Z), Y \\== Z, path(Z, Y).

            query(path(1, 4)).
            query(path(2, 1)).
            query(path(1, 3)).
            query(path(3, 2)).
            """,
        )
        check_exact_vs_oracle(cyclic_prog)

        # Diamond graph with shared downstream edge(c, d)
        diamond_prog = parse_problog(
            """
            0.9::edge(a, b).
            0.8::edge(b, c).
            0.7::edge(a, c).
            0.6::edge(c, d).
            path(X, Y) :- edge(X, Y).
            path(X, Z) :- edge(X, Y), path(Y, Z).
            query(path(a, d)).
            """,
        )
        r_diam = check_exact_vs_oracle(diamond_prog)
        # Analytical: (1 - (1 - 0.9*0.8)*(1 - 0.7)) * 0.6 = (1 - 0.28*0.3)*0.6 = 0.916*0.6 = 0.5496 = 687//1250
        @test r_diam["path(a,d)"] == 687 // 1250
    end

    @testset "4. Annotated disjunctions (mutual exclusivity, residual mass, evidence, multi-stratum)" begin
        # Residual probability mass (0.2 + 0.3 = 0.5 < 1), exact marginals & mutual exclusivity
        ad_prog = parse_problog(
            """
            0.2::a; 0.3::b.
            both :- a, b.
            neither :- \\+a, \\+b.
            query(a).
            query(b).
            query(both).
            query(neither).
            """,
        )
        r_ad = check_exact_vs_oracle(ad_prog)
        @test r_ad["a"] == 1 // 5
        @test r_ad["b"] == 3 // 10
        @test r_ad["both"] == 0 // 1
        @test r_ad["neither"] == 1 // 2

        # Conditioned on \+a: P(b | \+a) = (3/10) / (4/5) = 3/8
        r_ad_cond = check_exact_vs_oracle(with_evidence(ad_prog, "a" => false))
        @test r_ad_cond["b"] == 3 // 8
        @test r_ad_cond["neither"] == 5 // 8

        # Joint distribution over AD heads verifies zero overlap and exact unit sum
        jd = joint_distribution(ad_prog, ["a", "b"]; exact = true)
        @test length(jd) == 3 # (T,F), (F,T), (F,F); (T,T) pruned!
        @test sum(last, jd) == 1 // 1

        # AD with zero probability head and exact sum == 1
        ad_zero = parse_problog(
            """
            0.0::x; 1/3::y; 2/3::z.
            both_yz :- y, z.
            query(x). query(y). query(z). query(both_yz).
            """,
        )
        r_adz = check_exact_vs_oracle(ad_zero)
        @test r_adz["x"] == 0 // 1
        @test r_adz["y"] == 1 // 3
        @test r_adz["z"] == 2 // 3
        @test r_adz["both_yz"] == 0 // 1

        # Multi-stratum AD: body in stratum 0, one head has an additional stratum-1 rule
        ad_multi = parse_problog(
            """
            0.5::r.
            0.3::c.
            0.4::a; 0.6::b :- r.
            a :- \\+c.
            query(a).
            query(b).
            """,
        )
        r_adm = check_exact_vs_oracle(ad_multi)
        @test r_adm.n_strata == 2
        # P(b) = 0.5 * 0.6 = 3//10; P(a) = 1 - P(\+a) = 1 - (1 - 0.5*0.4)*0.3 = 1 - 0.8*0.3 = 19//25
        @test r_adm["b"] == 3 // 10
        @test r_adm["a"] == 19 // 25
    end

    @testset "5. Multi-stratum negation-as-failure & inhibitory heads" begin
        # 3 strata: positive recursion in stratum 0, negated in stratum 1, negated in stratum 2
        strat_prog = parse_problog(
            """
            node(1). node(2). node(3).
            0.5::edge(1, 2).
            0.6::edge(2, 3).
            0.4::edge(2, 1).

            reach(X, Y) :- edge(X, Y).
            reach(X, Y) :- edge(X, Z), reach(Z, Y).

            isolated(X) :- node(X), \\+reach(1, X), X \\== 1.
            all_connected :- \\+isolated(2), not(isolated(3)).

            query(reach(1, 3)).
            query(isolated(2)).
            query(isolated(3)).
            query(all_connected).
            """,
        )
        r_st = check_exact_vs_oracle(strat_prog)
        @test r_st.n_strata == 3

        # Inhibitory negative-head rules (negative_head_lits.pl)
        neg_head_prog = parse_problog(
            """
            0.7::b.
            0.2::c.
            0.5::a :- b.
            0.5::\\+a :- c.
            0.5::d :- b.
            \\+d :- c.
            0.5::e :- b.
            1.0::\\+e :- c.
            query(a). query(d). query(e).
            """,
        )
        r_nh = check_exact_vs_oracle(neg_head_prog)
        @test r_nh["a"] == 63 // 200 # 0.315
        @test r_nh["d"] == 7 // 25   # 0.28
        @test r_nh["e"] == 7 // 25   # 0.28
    end

    @testset "6. Confounded causal graph C -> X, C -> Y, X -> Y: exact observational vs do-calculus" begin
        # Analytical closed-form check:
        # P(C) = 1/2
        # P(X | C=1) = 4/5, P(X | C=0) = 1/5
        # P(Y | C=1, X=1) = 9/10, P(Y | C=1, X=0) = 7/10
        # P(Y | C=0, X=1) = 2/5,  P(Y | C=0, X=0) = 1/10
        conf_prog = parse_problog(
            """
            1/2::c.
            4/5::x :- c.
            1/5::x :- \\+c.

            9/10::y :- c, x.
            7/10::y :- c, \\+x.
            2/5::y  :- \\+c, x.
            1/10::y :- \\+c, \\+x.

            query(c).
            query(x).
            query(y).
            """,
        )

        # Observational conditioning P(Y | X = true)
        # P(C=1, X=1) = (1/2)*(4/5) = 2/5; P(C=0, X=1) = (1/2)*(1/5) = 1/10; P(X=1) = 1/2
        # P(C=1 | X=1) = 4/5, P(C=0 | X=1) = 1/5
        # P(Y=1 | X=1) = (4/5)*(9/10) + (1/5)*(2/5) = 18/25 + 2/25 = 4/5
        r_obs = check_exact_vs_oracle(with_evidence(conf_prog, "x" => true))
        @test r_obs["c"] == 4 // 5
        @test r_obs["x"] == 1 // 1
        @test r_obs["y"] == 4 // 5

        # Causal do-intervention P(Y | do(X = true))
        # Backdoor formula: sum_c P(C=c) P(Y=1 | C=c, X=1) = (1/2)*(9/10) + (1/2)*(2/5) = 9/20 + 4/20 = 13/20
        r_do = check_exact_vs_oracle(intervene(conf_prog, "x" => true))
        @test r_do["c"] == 1 // 2
        @test r_do["x"] == 1 // 1
        @test r_do["y"] == 13 // 20

        # Confirm strict inequality between observational and causal quantities
        @test r_obs["y"] != r_do["y"]
        @test r_obs["y"] - r_do["y"] == 3 // 20

        # Also check do(X = false): (1/2)*(7/10) + (1/2)*(1/10) = 2/5
        r_do_f = check_exact_vs_oracle(intervene(conf_prog, "x" => false))
        @test r_do_f["c"] == 1 // 2
        @test r_do_f["x"] == 0 // 1
        @test r_do_f["y"] == 2 // 5
        # Average causal effect ACE = P(Y | do(X=1)) - P(Y | do(X=0)) = 13/20 - 8/20 = 1/4
        @test r_do["y"] - r_do_f["y"] == 1 // 4
    end

    @testset "7. Duplicate probabilistic facts & 0.0 / 1.0 boundary handling" begin
        # 0.5::a. 0.4::a. => 1 - 0.5 * 0.6 = 7//10
        r_dup1 = check_exact_vs_oracle(parse_problog("0.5::a. 0.4::a. query(a)."))
        @test r_dup1["a"] == 7 // 10
        @test r_dup1.n_bdd_vars == 2

        # Identical probability duplicate facts MUST NOT be dropped by deduplication!
        r_dup2 = check_exact_vs_oracle(parse_problog("0.5::a. 0.5::a. query(a)."))
        @test r_dup2["a"] == 3 // 4
        @test r_dup2.n_bdd_vars == 2

        # 0.0 then 1.0 => 1//1 with ZERO BDD variables!
        r_01 = check_exact_vs_oracle(parse_problog("0.0::a. 1.0::a. query(a)."))
        @test r_01["a"] == 1 // 1
        @test r_01.n_bdd_vars == 0

        # 1.0 then 0.0 => 1//1 with ZERO BDD variables!
        r_10 = check_exact_vs_oracle(parse_problog("1.0::a. 0.0::a. query(a)."))
        @test r_10["a"] == 1 // 1
        @test r_10.n_bdd_vars == 0

        # Pure 0.0 fact => 0//1 with ZERO BDD variables!
        r_0 = check_exact_vs_oracle(parse_problog("0.0::a. b :- a. query(a). query(b)."))
        @test r_0["a"] == 0 // 1
        @test r_0["b"] == 0 // 1
        @test r_0.n_bdd_vars == 0

        # 0.0 then 0.5 => 1//2 with 1 BDD variable!
        r_05 = check_exact_vs_oracle(parse_problog("0.0::a. 0.5::a. query(a)."))
        @test r_05["a"] == 1 // 2
        @test r_05.n_bdd_vars == 1
    end

    @testset "8. Post-grounding conditional query resolution" begin
        # Conditional query declared BEFORE the derived predicate rules!
        cq_prog = parse_problog(
            """
            query(risk(X)) :- derived_high(X), X \\== excluded.

            site(s1). site(s2). site(excluded).
            0.5::trigger(s1).
            0.7::trigger(excluded).

            derived_high(X) :- site(X), trigger(X).
            0.8::risk(X) :- derived_high(X).
            """,
        )
        r_cq = check_exact_vs_oracle(cq_prog)
        @test collect(keys(r_cq.probabilities)) == [parse_atom("risk(s1)")]
        @test r_cq["risk(s1)"] == 2 // 5 # 0.5 * 0.8
    end

    @testset "9. Classic ProbLog benchmarks (Alarm BN, Smokers Network, Wildcards, advars)" begin
        # 3_tossing_coin (wildcard _)
        r_coins = check_exact_vs_oracle(
            parse_problog(
                """
                0.6::heads(C) :- coin(C).
                coin(c1). coin(c2). coin(c3). coin(c4).
                someHeads :- heads(_).
                query(someHeads).
                """,
            ),
        )
        @test r_coins["someHeads"] == 1 - (2 // 5)^4 # 609//625 == 0.9744

        # 5_bayesian_net (alarm + calls with <- syntax)
        r_bn5 = check_exact_vs_oracle(
            parse_problog(
                """
                person(john). person(mary).
                0.7::burglary. 0.2::earthquake.
                0.9::alarm <- burglary, earthquake.
                0.8::alarm <- burglary, \\+earthquake.
                0.1::alarm <- \\+burglary, earthquake.
                0.8::calls(X) <- alarm, person(X).
                0.1::calls(X) <- \\+alarm, person(X).
                evidence(calls(john), true). evidence(calls(mary), true).
                query(burglary). query(earthquake).
                """,
            ),
        )
        @test Float64(r_bn5["burglary"]) ≈ 0.9819392647842303 atol = 1.0e-12
        @test Float64(r_bn5["earthquake"]) ≈ 0.22685135855087904 atol = 1.0e-12

        # 8_smokers_network (larger recursive network — exact Rational{BigInt} WMC!)
        r_smk = problog_query(
            """
            0.3::stress(X) :- person(X).
            0.2::influences(X,Y) :- person(X), person(Y).
            smokes(X) :- stress(X).
            smokes(X) :- friend(X,Y), influences(Y,X), smokes(Y).
            0.4::asthma(X) <- smokes(X).
            person(1). person(2). person(3). person(4).
            friend(1,2). friend(2,1). friend(2,4). friend(3,2). friend(4,2).
            evidence(smokes(2), true). evidence(influences(4,2), false).
            query(smokes(1)). query(smokes(2)). query(smokes(3)). query(smokes(4)).
            query(asthma(1)). query(asthma(2)). query(asthma(3)). query(asthma(4)).
            """;
            exact = true,
        )
        @test r_smk["smokes(1)"] == 29 // 57
        @test r_smk["smokes(2)"] == 1 // 1
        @test r_smk["smokes(3)"] == 11 // 25
        @test r_smk["smokes(4)"] == 11 // 25
        @test r_smk["asthma(1)"] == 58 // 285
        @test r_smk["asthma(2)"] == 2 // 5
        @test r_smk["asthma(3)"] == 22 // 125
        @test r_smk["asthma(4)"] == 22 // 125

        # advars.pl (multiple rule groundings with same head, different witness Z)
        r_adv = check_exact_vs_oracle(
            parse_problog(
                """
                0.3::e1(X,Y) :- a1(X,Z), b1(Z,Y).
                0.3::e2(X,Y) :- a2(X,Z), b2(Z,Y).
                a1(1,2). b1(2,4).
                a2(1,2). b2(2,4). a2(1,3). b2(3,4).
                query(e1(1,4)). query(e2(1,4)).
                """,
            ),
        )
        @test r_adv["e1(1,4)"] == 3 // 10
        @test r_adv["e2(1,4)"] == 51 // 100

        # Non-ground & negative queries + explicit query override API
        r_ng = problog_query(
            """
            :- unknown(fail).
            0.4::q(1,2).
            0.3::q(1,1).
            p(X) :- q(X,X).
            query(p(X)).
            query(\\+p(1)).
            """;
            exact = true,
        )
        @test r_ng["p(1)"] == 3 // 10
        @test r_ng["\\+p(1)"] == 7 // 10

        r_override = problog_query(
            "0.4::a. 0.5::b. c :- a, b. query(a).",
            ["c", "\\+c"];
            exact = true,
        )
        @test r_override["c"] == 1 // 5
        @test r_override["\\+c"] == 4 // 5
    end
end
