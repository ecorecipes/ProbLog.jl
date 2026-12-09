# Extension test suite for ProbLogDecisionAnalysisExt (run when DecisionAnalysis is loaded).

using DecisionAnalysis: ChanceGuardrail, DecisionProblem, Experiment, FiniteBelief,
    MaxExpectedUtility, PayoffTable, decide, evpi, evsi, first_choice, guardrail_audit,
    probabilities

@testset "ProbLogDecisionAnalysisExt (DecisionAnalysis.jl bridge)" begin
    @testset "Exact Rational{BigInt} conservation DecisionProblem, EVPI, EVSI, and guardrails" begin
        # Ecological kelp-restoration conservation model with exogenous orca predation
        prog = parse_problog(
            """
            0.4::orca_predation.
            0.8::otters_present :- \\+orca_predation.
            0.2::otters_present :- orca_predation.
            0.9::kelp_healthy :- otters_present.
            0.2::kelp_healthy :- \\+otters_present.
            query(kelp_healthy).
            """,
        )

        actions = [
            :do_nothing => Pair{String, Bool}[],
            :reintroduce_otters => ["otters_present" => true],
        ]
        # Kelp restoration yields utility 100; reintroduction costs 35.
        utilities = ["kelp_healthy" => 100]
        costs = [:do_nothing => 0, :reintroduce_otters => 35]

        dp_exact = problog_decision_problem(
            prog,
            actions,
            utilities;
            exact = true,
            action_costs = costs,
            baseline = :do_nothing,
        )

        @test dp_exact isa DecisionProblem{Rational{BigInt}, FiniteBelief{Rational{BigInt}}}
        @test dp_exact.payoff.actions == [:do_nothing, :reintroduce_otters]
        @test length(dp_exact.payoff.states) == 2
        @test sum(probabilities(dp_exact.belief)) == 1 // 1

        # Law of Total Probability identity: expected utility under dp_exact MUST equal
        # exact E[U | do(a)] - cost(a) computed directly via ProbLog.infer!
        p_vec = probabilities(dp_exact.belief)
        for (i, (_, spec)) in enumerate(actions)
            p_act = isempty(spec) ? prog : intervene(prog, spec)
            eu_direct = 100 * infer(p_act; exact = true)["kelp_healthy"] - costs[i][2]
            eu_dp = sum(p_vec[j] * dp_exact.payoff.Q[i, j] for j in 1:length(p_vec))
            @test eu_dp == eu_direct
        end

        # Verify exact optimal decision & strictly positive EVPI!
        # Under orca_predation=false: P(kelp|do_nothing)=0.8*0.9+0.2*0.2=0.76 (EU=76),
        #   reintroduce gives 0.9*100 - 35 = 55 -> do_nothing wins!
        # Under orca_predation=true:  P(kelp|do_nothing)=0.2*0.9+0.8*0.2=0.34 (EU=34),
        #   reintroduce gives 0.9*100 - 35 = 55 -> reintroduce_otters wins!
        res_meu = decide(dp_exact, MaxExpectedUtility())
        @test first_choice(res_meu) === :do_nothing

        v_evpi = evpi(dp_exact)
        @test v_evpi isa Rational{BigInt}
        # Exact EVPI: knowing orca_predation=true (prob 2//5) switches choice from 34 to 55 (gain 21)
        # => EVPI = (2//5) * 21 = 42//5!
        @test v_evpi == 42 // 5

        # Noisy acoustic monitoring experiment for orca presence: exact EVSI
        # States ordered by joint_distribution DFS: [:orca_predation_true, :orca_predation_false]
        # Likelihood L[signal, state]: 85% sensitivity, 90% specificity
        exp_acoustic = Experiment(
            Rational{BigInt}[
                17 // 20 1 // 10;
                3 // 20 9 // 10
            ];
            signals = [:orca_detected, :no_orca_detected],
            states = dp_exact.payoff.states,
        )
        v_evsi = evsi(dp_exact, exp_acoustic)
        @test v_evsi isa Rational{BigInt}
        @test 0 < v_evsi < v_evpi

        # Exact Safe Minimum Standard ChanceGuardrail on kelp persistence probability (>= 50% in every state)
        dp_kelp_prob = problog_decision_problem(
            prog,
            actions,
            ["kelp_healthy" => 1];
            exact = true,
        )
        guardrail = ChanceGuardrail(:kelp_floor, dp_kelp_prob.payoff, 1 // 2, 1 // 1)
        audit = guardrail_audit(dp_exact, [guardrail])
        @test audit.feasible
        @test audit.exact
        @test audit.naive_action === :do_nothing
        @test audit.guardrail_breach_detected
        @test audit.naive_violates == [:kelp_floor]
        @test audit.pure_action === :reintroduce_otters
        @test audit.shadow_cost_pure == 21 // 5

        # Float64 mode agrees identically
        dp_float = problog_decision_problem(
            prog,
            actions,
            utilities;
            exact = false,
            action_costs = costs,
            baseline = :do_nothing,
        )
        @test dp_float isa DecisionProblem{Float64, FiniteBelief{Float64}}
        @test evpi(dp_float) ≈ Float64(v_evpi) atol = 1.0e-12
        @test evsi(dp_float, exp_acoustic) ≈ Float64(v_evsi) atol = 1.0e-12
    end

    @testset "Named mutually exclusive AD states & world-state utility function" begin
        prog_ad = parse_problog(
            """
            0.2::severe; 0.5::moderate; 0.3::mild.
            0.1::protected.
            0.9::canopy_intact :- mild.
            0.6::canopy_intact :- moderate, \\+protected.
            0.85::canopy_intact :- moderate, protected.
            0.15::canopy_intact :- severe, \\+protected.
            0.65::canopy_intact :- severe, protected.
            0.8::biodiversity_ok :- canopy_intact.
            0.2::biodiversity_ok :- \\+canopy_intact.
            """,
        )

        actions = [
            :bau => ["protected" => false],
            :protect => ["protected" => true],
        ]
        named_states = [
            :severe => ["severe" => true],
            :moderate => ["moderate" => true],
            :mild => ["mild" => true],
        ]
        # Nonlinear joint world-state utility function (synergy when BOTH hold!)
        outcome_atoms = ["canopy_intact", "biodiversity_ok"]
        util_fn = world -> begin
            c = world[parse_atom("canopy_intact")]
            b = world[parse_atom("biodiversity_ok")]
            (c ? 50 : 0) + (b ? 30 : 0) + (c && b ? 20 : 0)
        end

        dp_ad = problog_decision_problem(
            prog_ad,
            actions,
            (outcome_atoms, util_fn);
            exact = true,
            states = named_states,
            action_costs = [:bau => 0, :protect => 18],
        )
        @test dp_ad.payoff.states == [:severe, :moderate, :mild]
        @test probabilities(dp_ad.belief) == Rational{BigInt}[1 // 5, 1 // 2, 3 // 10]
        @test evpi(dp_ad) > 0 // 1
    end
end
