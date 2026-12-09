@testset "Weak-dependency extension stub (DecisionAnalysis unloaded)" begin
    if Base.get_extension(ProbLog, :ProbLogDecisionAnalysisExt) === nothing
        prog = parse_problog("0.5::a. query(a).")
        err = try
            problog_decision_problem(prog, [:base => Pair[]], ["a" => 1.0])
            nothing
        catch e
            e
        end
        @test err isa MissingProbLogExtensionError
        @test err.fn === :problog_decision_problem
        @test err.pkg === :DecisionAnalysis
        msg = sprint(showerror, err)
        @test occursin("DecisionAnalysis", msg)
        @test occursin("problog_decision_problem", msg)
    else
        @test true
    end
end
