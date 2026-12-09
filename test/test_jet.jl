using JET: JET

@testset "JET static analysis" begin
    JET.test_package(
        ProbLog;
        target_modules = (ProbLog,),
        toplevel_logger = nothing,
    )
end
