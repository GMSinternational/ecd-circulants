# Generic watchdog for the certificate pipeline of ecd-circulants: r = $R, odd n from 4r+1 to $NMAX.
# Idempotent. Stages: generation -> Lean files + batched build -> coverage check.
param([int]$R = 3, [int]$NMAX = 43, [int]$PAR = 3)
$ErrorActionPreference = 'Continue'
$W    = 'C:\Users\s1\projects\open-math-agents\.oma\work_ecd'
$REPO = 'C:\Users\s1\projects\ecd-circulants'
$BASH = 'C:\Users\s1\AppData\Local\Programs\Git\usr\bin\bash.exe'
$tag  = "r$R"
$status = @("time: $(Get-Date -Format s)", "pipeline: r = $R, n <= $NMAX")
function Running($pattern) {
  @(Get-CimInstance Win32_Process -Filter "Name='python.exe' OR Name='bash.exe' OR Name='lean.exe'" |
    Where-Object { $_.CommandLine -like $pattern }).Count -gt 0
}
$all  = @((4*$R+1)..$NMAX | Where-Object { $_ % 2 -eq 1 })
$need = @($all | Where-Object { -not (Test-Path "$W\done_r${R}_$_") })
if ($need.Count -gt 0) {
  $status += "stage: generation; remaining n = $($need -join ',')"
  # one worker per residue class of the index, at most $PAR workers
  for ($k = 0; $k -lt $PAR; $k++) {
    $mine = @(for ($i = $k; $i -lt $need.Count; $i += $PAR) { $need[$i] })
    if ($mine.Count -eq 0) { continue }
    $list = $mine -join ','
    if (-not (Running "*gencerts.py $R *certs_${tag}_w$k.jsonl*")) {
      Start-Process -FilePath python -ArgumentList 'gencerts.py',"$R",$list,"certs_${tag}_w$k.jsonl" -WorkingDirectory $W `
        -RedirectStandardOutput "$W\gen_${tag}_w$k.log" -RedirectStandardError "$W\gen_${tag}_w$k.err" -WindowStyle Hidden
      $status += "started worker $k for n = $list"
    } else { $status += "worker $k running" }
  }
}
elseif (-not (Test-Path "$W\BUILD_OK_$tag")) {
  if (Running "*pipeline_build_r.sh*") { $status += 'stage: Lean build running' }
  else {
    $status += 'stage: starting Lean file generation and batched build'
    Start-Process -FilePath $BASH -ArgumentList '-l',"$W\pipeline_build_r.sh","$R" -WorkingDirectory $W `
      -RedirectStandardOutput "$W\pipeline_build_$tag.log" -RedirectStandardError "$W\pipeline_build_$tag.err" -WindowStyle Hidden
  }
}
elseif (-not (Test-Path "$W\COVERAGE_OK_$tag")) {
  $status += 'stage: coverage check'
  $files = Get-ChildItem "$W\certs_${tag}_*.jsonl" | ForEach-Object { $_.FullName }
  $res = & python "$REPO\computations\coverage.py" $R $NMAX @files 2>&1
  $res | Set-Content "$W\coverage_$tag.txt"
  $j = $res -join ' '
  if ($j -match 'failing independent check: \[\]' -and $j -match 'uncovered connected sets: 0') {
    New-Item "$W\COVERAGE_OK_$tag" -ItemType File | Out-Null; $status += 'coverage OK'
  } else { $status += "coverage problem: $j" }
}
else { $status += "stage: DONE (r = $R ready to publish)" }
$status | Set-Content "$W\STATUS_$tag.md"
$status -join "`n"
