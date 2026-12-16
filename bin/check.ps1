Set-StrictMode -Version Latest
$ErrorActionPreference = 'Stop'

$Root = (Resolve-Path (Join-Path $PSScriptRoot '..')).Path
$SkipProofs = $false

foreach ($arg in $args) {
    switch ($arg) {
        '--skip-proofs' { $SkipProofs = $true }
        '-SkipProofs' { $SkipProofs = $true }
        '-h' {
            Write-Output 'Usage: bin\check.ps1 [--skip-proofs]'
            Write-Output 'Runs the Cordis core verification gate (with mutations), full Lean formalization'
            Write-Output 'build, host Lean proofs and conformance bridge, and application host test suite.'
            exit 0
        }
        '--help' {
            Write-Output 'Usage: bin\check.ps1 [--skip-proofs]'
            Write-Output 'Runs the Cordis core verification gate (with mutations), full Lean formalization'
            Write-Output 'build, host Lean proofs and conformance bridge, and application host test suite.'
            exit 0
        }
        default {
            [Console]::Error.WriteLine("Unknown option: $arg")
            exit 2
        }
    }
}

$ClojureCmd = Get-Command clojure -ErrorAction SilentlyContinue
if (-not $ClojureCmd) {
    throw 'Missing Clojure CLI (clojure) on PATH.'
}

$CallerDir = (Get-Location).Path
Push-Location $Root
try {
    $HasLake = [bool](Get-Command lake -ErrorAction SilentlyContinue)
    if ($SkipProofs -or -not $HasLake) {
        if (-not $SkipProofs -and -not $HasLake) {
            Write-Warning 'lake not found on PATH; running Clojure core test suite instead of Lean proof gates.'
        }
        Write-Host '==> [1/4] Core kernel test suite'
        & clojure -Srepro -M:test
        if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

        Write-Host '==> [2/4] Full Lean formalization build (skipped)'
        Write-Host '==> [3/4] Application host Lean proofs (skipped)'
    }
    else {
        Write-Host '==> [1/4] Core kernel verification & mutations'
        & clojure -Srepro -M:tools -m cordis.build.verify $CallerDir --mutations
        if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

        Write-Host '==> [2/4] Full Lean formalization build'
        Push-Location (Join-Path $Root 'proofs')
        try {
            & lake build Cordis CordisRuntime.JournalExample CordisHost
            if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
        }
        finally {
            Pop-Location
        }

        Write-Host '==> [3/4] Application host Lean proofs & differential conformance'
        Push-Location (Join-Path $Root 'proofs')
        try {
            & lake build CordisHost cordis-host-check
            if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
        }
        finally {
            Pop-Location
        }
        $hostCheckExe = Join-Path $Root 'proofs\.lake\build\bin\cordis-host-check.exe'
        if (-not (Test-Path -LiteralPath $hostCheckExe -PathType Leaf)) {
            $hostCheckExe = Join-Path $Root 'proofs\.lake\build\bin\cordis-host-check'
        }
        $tempHostDeps = Join-Path ([IO.Path]::GetTempPath()) ("cordis-host-deps-" + [Guid]::NewGuid().ToString('N') + '.edn')
        try {
            [IO.File]::WriteAllText(
                $tempHostDeps,
                '{:paths ["proofs/bindings/host"] :deps {cordis/application {:local/root "impl/application"}}}' + "`n",
                [Text.UTF8Encoding]::new($false)
            )
            & clojure -Srepro -Sdeps $tempHostDeps -M -m cordis.host-conformance $hostCheckExe
            if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
        }
        finally {
            if (Test-Path -LiteralPath $tempHostDeps -PathType Leaf) {
                Remove-Item -LiteralPath $tempHostDeps -Force -ErrorAction SilentlyContinue
            }
        }
    }

    Write-Host '==> [4/4] Application host test suite'
    & clojure -Srepro -M:host-test
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
}
finally {
    Pop-Location
}
