# Watchdog for the r = 2 certificate pipeline of ecd-circulants.
# Idempotent: safe to run any number of times, from any session or from a scheduled task.
# Stages: (1) certificate generation -> (2) Lean files -> (3) batched Lean build -> (4) coverage check.
$ErrorActionPreference = 'Continue'
$W    = 'C:\Users\s1\projects\open-math-agents\.oma\work_ecd'
$REPO = 'C:\Users\s1\projects\ecd-circulants'
$BASH = 'C:\Users\s1\AppData\Local\Programs\Git\usr\bin\bash.exe'
$status = @()
function Running($pattern) {
  @(Get-CimInstance Win32_Process -Filter "Name='python.exe' OR Name='bash.exe' OR Name='lean.exe'" |
    Where-Object { $_.CommandLine -like $pattern }).Count -gt 0
}
$logs = (Get-Content "$W\gencerts_*.log" -ErrorAction SilentlyContinue) -join ' '
$need = @(9..63 | Where-Object { $_ % 2 -eq 1 } | Where-Object { $logs -notmatch "done $_\b" })
$status += "time: $(Get-Date -Format s)"
# (1) certificate generation
if ($need.Count -gt 0) {
  $status += "stage: generation; remaining n = $($need -join ',')"
  foreach ($n in $need) {
    if (-not (Running "*gencerts.py 2 $n *")) {
      $out = "certs_r2_w$n.jsonl"
      Start-Process -FilePath python -ArgumentList 'gencerts.py','2',"$n",$out -WorkingDirectory $W `
        -RedirectStandardOutput "$W\gencerts_w$n.log" -RedirectStandardError "$W\gencerts_w$n.err" -WindowStyle Hidden
      $status += "restarted generation for n = $n"
    } else { $status += "generation running for n = $n" }
  }
}
elseif (-not (Test-Path "$W\BUILD_OK")) {
  # (2)+(3) Lean files and batched build
  if (Running '*build_r2.sh*') { $status += 'stage: Lean build running' }
  else {
    $status += 'stage: starting Lean file generation and batched build'
    Start-Process -FilePath $BASH -ArgumentList '-l',"$W\pipeline_build.sh" -WorkingDirectory $W `
      -RedirectStandardOutput "$W\pipeline_build.log" -RedirectStandardError "$W\pipeline_build.err" -WindowStyle Hidden
  }
}
elseif (-not (Test-Path "$W\COVERAGE_OK")) {
  $status += 'stage: coverage check'
  $files = Get-ChildItem "$W\certs_r2_*.jsonl" | ForEach-Object { $_.FullName }
  $res = & python "$REPO\computations\coverage_r2.py" @files 2>&1
  $res | Set-Content "$W\coverage.txt"
  if (($res -join ' ') -match 'failing independent check: \[\]' -and ($res -join ' ') -match 'uncovered connected 4-sets: 0') {
    New-Item "$W\COVERAGE_OK" -ItemType File | Out-Null
    $status += 'coverage OK'
  } else { $status += "coverage problem: $($res -join ' ')" }
}
else { $status += 'stage: DONE (ready to publish v0.5.0)' }
$status | Set-Content "$W\STATUS.md"
$status -join "`n"
