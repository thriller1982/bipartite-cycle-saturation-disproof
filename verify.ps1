[CmdletBinding()]
param([switch]$Clean, [string]$Python, [string]$LeanSetup)
$ErrorActionPreference = 'Stop'
if ($LeanSetup -and (Test-Path -LiteralPath $LeanSetup)) { . $LeanSetup }
$lean = (Get-Command lean -CommandType Application -ErrorAction Stop).Source
$version = & $lean --version
if ($LASTEXITCODE -ne 0 -or $version -notmatch 'version 4\.35\.0-rc2(?:,|\s)') { throw "Expected Lean 4.35.0-rc2; found $version" }
Write-Host $version
if (-not $Python) {
    $ordinary = Get-Command python.exe -CommandType Application -ErrorAction SilentlyContinue | Select-Object -First 1
    if ($ordinary -and $ordinary.Source -notmatch 'PyManager|WindowsApps\\python.exe$') { $Python = $ordinary.Source }
    if (-not $Python) {
        $pyhome = Join-Path $env:LOCALAPPDATA 'Python'
        $installed = Get-ChildItem -LiteralPath $pyhome -Directory -Filter 'pythoncore-*' -ErrorAction SilentlyContinue |
            Sort-Object Name -Descending |
            ForEach-Object { Join-Path $_.FullName 'python.exe' } |
            Where-Object { Test-Path -LiteralPath $_ } | Select-Object -First 1
        if ($installed) { $Python=$installed }
    }
    if (-not $Python) {
        $runtime = Get-ChildItem -LiteralPath "$env:ProgramFiles\WindowsApps" -Directory -Filter 'OpenAI.CodexPrimaryRuntime*' -ErrorAction SilentlyContinue |
            Sort-Object Name -Descending |
            ForEach-Object { Join-Path $_.FullName 'dependencies\python\python.exe' } |
            Where-Object { Test-Path -LiteralPath $_ } | Select-Object -First 1
        if ($runtime) { $Python = $runtime } elseif ($ordinary) { $Python = $ordinary.Source }
    }
}
if (-not $Python) { throw 'Set -Python to a Python 3 interpreter (standard library only).' }

$modules = @('C8/Model','C8/Seed','C8/Core','C8/Leaf','C8/Main',
             'C10/Model','C10/Seed','C10/Core','C10/Leaf','C10/Main')
$logs = Join-Path $PSScriptRoot '.build-logs'
if ((Test-Path -LiteralPath $logs) -and ((Get-Item -LiteralPath $logs).Attributes -band [IO.FileAttributes]::ReparsePoint)) {
    throw 'Build log path is a reparse point.'
}
$envOld = $env:LEAN_PATH
Push-Location -LiteralPath $PSScriptRoot

function Wait-LeanSlot {
    for ($i=0; $i -lt 60; $i++) {
        if (-not (Get-Process lean -ErrorAction SilentlyContinue)) { return }
        if ($i -eq 0) { Write-Host 'Waiting for an existing Lean process to finish (not terminating it).' }
        Start-Sleep -Seconds 1
    }
    throw 'Another Lean process is still running.'
}

$records = [Collections.Generic.List[string]]::new()
function Run-Lean([string]$label, [string[]]$argsLean) {
    Wait-LeanSlot
    $s = [Diagnostics.ProcessStartInfo]::new($lean)
    $s.WorkingDirectory = $PSScriptRoot
    $s.UseShellExecute = $false
    $s.CreateNoWindow = $true
    $s.RedirectStandardOutput = $true
    $s.RedirectStandardError = $true
    foreach ($arg in (@('-j1','-M1024','--trust=0',"--root=$PSScriptRoot") + $argsLean)) {
        [void]$s.ArgumentList.Add($arg)
    }
    $p = [Diagnostics.Process]::Start($s)
    try {
        $stdout = $p.StandardOutput.ReadToEndAsync()
        $stderr = $p.StandardError.ReadToEndAsync()
        [long]$peak = 0
        do {
            try { $p.Refresh(); $peak = [Math]::Max($peak, $p.PeakWorkingSet64) } catch {}
        } while (-not $p.WaitForExit(30))
        try { $peak = [Math]::Max($peak, $p.PeakWorkingSet64) } catch {}
        $out = $stdout.GetAwaiter().GetResult()
        $err = $stderr.GetAwaiter().GetResult()
        [IO.File]::WriteAllText((Join-Path $logs "$label.txt"), $out + $err, [Text.UTF8Encoding]::new($false))
        $mib = [Math]::Round($peak/1MB,2)
        $records.Add("$label exit=$($p.ExitCode) peakWorkingSetMiB=$mib")
        if ($out) { Write-Host $out.TrimEnd() }
        if ($err) { Write-Host $err.TrimEnd() }
        if ($p.ExitCode -ne 0) { throw "Lean failed: $label ($($p.ExitCode))" }
        Write-Host "$label OK; peak working set $mib MiB"
        return $out
    } finally { $p.Dispose() }
}

try {
    Wait-LeanSlot
    foreach ($namespace in @('C8','C10')) {
        if ((Get-Item -LiteralPath (Join-Path $PSScriptRoot $namespace)).Attributes -band [IO.FileAttributes]::ReparsePoint) { throw 'Source directory is a reparse point' }
    }
    [void][IO.Directory]::CreateDirectory($logs)
    $env:LEAN_PATH = $PSScriptRoot
    $sources = @(Get-ChildItem -LiteralPath @('C8','C10') -Filter '*.lean' -File | Select-Object -ExpandProperty FullName) + @(Join-Path $PSScriptRoot 'Audit.lean')
    $bad = Select-String -LiteralPath $sources -Pattern '\b(sorry|admit|axiom|native_decide|unsafe|partial)\b'
    if ($bad) { throw "Forbidden token: $bad" }
    $badImports = @(Select-String -LiteralPath $sources -Pattern '^\s*(?:public\s+)?import\b' | Where-Object {
        $_.Line -notmatch '^\s*(?:public\s+)?import\s+(Init|C(8|10)\.(Model|Seed|Core|Leaf|Main))\s*$'
    })
    if ($badImports.Count) { throw "Unexpected import: $badImports" }
    if ($Clean) {
        foreach ($module in $modules) {
            foreach ($extension in '.olean', '.olean.private', '.olean.server', '.ilean', '.ir', '.ir.sig') {
                $output = Join-Path $PSScriptRoot "$module$extension"
                if (Test-Path -LiteralPath $output) { Remove-Item -LiteralPath $output -Force }
            }
        }
    }
    foreach ($module in $modules) {
        $source = [IO.Path]::GetFullPath((Join-Path $PSScriptRoot "$module.lean"))
        $output = [IO.Path]::ChangeExtension($source, '.olean')
        [void](Run-Lean ($module.Replace('/','-')) @('-o', $output, $source))
    }
    $audit = Run-Lean 'Audit' @((Join-Path $PSScriptRoot 'Audit.lean'))
    $lines = @($audit.Trim() -split '\r?\n' | Where-Object { $_ -ne '' })
    $expected = @(Select-String -Path Audit.lean -Pattern '^#print axioms ').Count
    if ($lines.Count -ne $expected) { throw "Unexpected audit length $($lines.Count), expected $expected" }
    foreach ($line in $lines) {
        if ($line -notmatch "^'[^']+' (does not depend on any axioms|depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\])$") {
            throw "Unexpected dependencies: $line"
        }
    }
    $pythonOutput = & $Python -B check.py
    if ($LASTEXITCODE -ne 0) { throw 'Independent Python verification failed' }
    $pythonOutput | Tee-Object -FilePath (Join-Path $logs 'python.txt') | Write-Host
    $records | Set-Content -LiteralPath (Join-Path $logs 'peaks.txt') -Encoding utf8
    Write-Host "PASS: $expected audited declarations; independent checker passed."
} finally {
    $env:LEAN_PATH = $envOld
    Pop-Location
}
