using Documenter
using ProbLog

DocMeta.setdocmeta!(
    ProbLog,
    :DocTestSetup,
    :(using ProbLog);
    recursive = true,
)

pages = Any[
    "Home" => "index.md",
    "User Guide" => "guide.md",
    "API Reference" => "api.md",
]

has_commit = success(
    pipeline(
        `git -C $(@__DIR__) rev-parse HEAD`; stderr = devnull, stdout = devnull
    )
)
remote_kw = has_commit ?
    (; repo = Remotes.GitHub("ecorecipes", "ProbLog.jl")) :
    (; remotes = nothing)

makedocs(;
    remote_kw...,
    modules = [ProbLog],
    checkdocs = :exports,
    warnonly = false,
    sitename = "ProbLog.jl",
    authors = "Simon Frost",
    format = Documenter.HTML(;
        prettyurls = get(ENV, "CI", "false") == "true",
        canonical = "https://ecorecipes.github.io/ProbLog.jl",
        repolink = "https://github.com/ecorecipes/ProbLog.jl",
        edit_link = "main",
        size_threshold_warn = 250_000,
        size_threshold = 400_000,
    ),
    pages = pages,
)

"--no-deploy" in ARGS || deploydocs(;
    repo = "github.com/ecorecipes/ProbLog.jl.git",
    devbranch = "main",
)
