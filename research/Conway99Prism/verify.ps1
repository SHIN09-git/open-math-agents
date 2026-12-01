param(
    [Parameter(Mandatory = $true)]
    [string]$CacheRoot,
    [switch]$IncludeB
)

$ErrorActionPreference = 'Stop'
$proofDir = $PSScriptRoot
$formal = Join-Path $CacheRoot 'formal-conjectures-9097e2f90e66d2f6244209cb1c07f7120d17ec53'
$mathlib = Join-Path $CacheRoot 'mathlib4-0df444a360eaa60ab8c11dca51a86af692955474'
$bin = Join-Path $CacheRoot 'lean-4.33.1-windows\bin'
$lean = Join-Path $bin 'lean.exe'
$checker = Join-Path $bin 'leanchecker.exe'
$build = Join-Path ([IO.Path]::GetTempPath()) ('ConwayPrism-' + [Guid]::NewGuid().ToString('N'))
$upstream = Join-Path $build 'FormalConjectures\Wikipedia'
[void](New-Item -ItemType Directory -Path $upstream -Force)

function Invoke-Checked([string]$Program, [string[]]$Arguments) {
    & $Program @Arguments
    if ($LASTEXITCODE -ne 0) {
        throw "$Program exited with code $LASTEXITCODE"
    }
}

$modules = @('PrismSpectral', 'PrismArc', 'PrismCover', 'PrismTriangle', 'ConwayBridge')
if ($IncludeB) {
    $modules += @('PrismBCounts', 'PrismBData', 'PrismBModel', 'PrismBSelection',
        'PrismBGeometry', 'PrismBReplay', 'PrismBObstruction', 'PrismBMatching', 'PrismBForced', 'PrismBGraph',
        'PrismBWeight', 'PrismBWeightGraph', 'PrismBImages', 'PrismBFixed44', 'PrismBFixedOverlap', 'PrismBFresh51',
        'PrismBProjectionPairs')
}
$oldPath = $env:PATH
$oldLeanPath = $env:LEAN_PATH
Push-Location -LiteralPath $formal
try {
    $libraries = @($build, "$formal\.lake\build\lib\lean", "$mathlib\.lake\build\lib\lean")
    $libraries += Get-ChildItem -Directory -LiteralPath "$formal\.lake\packages" |
        ForEach-Object { Join-Path $_.FullName '.lake\build\lib\lean' }
    $env:LEAN_PATH = $libraries -join [IO.Path]::PathSeparator
    $env:PATH = "$bin;$oldPath"
    Invoke-Checked $lean @('-j1', '-DElab.async=false', '-o', "$upstream\Conway99Graph.olean",
        'FormalConjectures\Wikipedia\Conway99Graph.lean')

    Set-Location -LiteralPath $proofDir
    foreach ($m in $modules) {
        Invoke-Checked $lean @('-j1', '-DElab.async=false', '-o', "$build\$m.olean", "$m.lean")
        Invoke-Checked $checker @('--verbose', $m)
    }
    $audit = Join-Path $build 'Audit.lean'
    $auditImports = @('import ConwayBridge')
    $auditClaims = @(
        '/-! Check the axiom dependencies of the obstruction and its finite certificate. -/'
        '#print axioms ConwayPrism.original_far_hits_every_seven'
        '#print axioms ConwayPrism.eleven_column_lower_bound'
        '#print axioms ConwayPrism.eleven_column_minimum_attained'
    )
    if ($IncludeB) {
        $auditImports += @('import PrismBMatching', 'import PrismBForced', 'import PrismBImages',
            'import PrismBFresh51', 'import PrismBProjectionPairs')
        $auditClaims += @(
            '#print axioms ConwayPrism.BCover.no_symmetric_projection_extension'
            '#print axioms ConwayPrism.BCover.no_invariant_matching'
            '#print axioms ConwayPrism.BCover.forced_projection_contradiction'
            '#print axioms ConwayPrism.BCover.original_far_pair_quota'
            '#print axioms ConwayPrism.BCover.Weight.seed_excluded'
            '#print axioms ConwayPrism.BCover.Weight.twenty_four_excluded'
            '#print axioms ConwayPrism.BCover.Weight.twenty_four_distinct'
            '#print axioms ConwayPrism.BCover.Fixed44.no_forty_fifth'
            '#print axioms ConwayPrism.BCover.Fixed44.fixed_packing_excluded'
            '#print axioms ConwayPrism.BCover.Fixed44.at_most_twenty_eight'
            '#print axioms ConwayPrism.BCover.Fresh51.overlap_bound'
            '#print axioms ConwayPrism.BCover.ProjectionPairs.incompatible'
            '#print axioms ConwayPrism.BCover.ProjectionPairs.example_conflict'
            '#print axioms ConwayPrism.BCover.ProjectionPairs.example_partial'
        )
    }
    ($auditImports + $auditClaims) | Set-Content -Encoding utf8 -LiteralPath $audit
    Invoke-Checked $lean @($audit)
    Invoke-Checked 'python' @('prism_search.py')
    if ($IncludeB) {
        Invoke-Checked 'python' @('b_neighborhoods.py', '--packing', 'b-six-packing.json',
            '--partial', 'b-partial-layout.json', '--partial', 'b-partial-334.json',
            '--forced-projection', 'b-forced-projection.json')
        Invoke-Checked 'python' @('b_fixed_extension.py')
        Invoke-Checked 'python' @('b_fresh_verify.py')
        Invoke-Checked 'python' @('b_fresh_symmetry.py')
    }
    Write-Output "Checked modules in $build"
} finally {
    $env:PATH = $oldPath
    $env:LEAN_PATH = $oldLeanPath
    Pop-Location
}
