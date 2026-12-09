using ProbLog
using Test

@testset "ProbLog.jl" begin
    include("oracle.jl")
    include("test_extension_stub.jl")
    include("test_core_parser_bdd.jl")
    include("test_inference_and_oracle.jl")
    include("test_docstrings.jl")
    include("test_aqua.jl")
    include("test_jet.jl")

    if Base.find_package("DecisionAnalysis") !== nothing
        include("test_decision_analysis_ext.jl")
    end
end
