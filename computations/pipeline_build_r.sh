#!/bin/bash
# Generic: merge certificates for r = $1, regenerate Lean files, build in batches of 4 modules.
R=$1
W=/c/Users/s1/projects/open-math-agents/.oma/work_ecd
REPO=/c/Users/s1/projects/ecd-circulants
export PATH="$HOME/.elan/bin:$PATH"
cd "$REPO"
python - "$R" <<'PY'
import json,glob,sys
R=sys.argv[1]; W='C:/Users/s1/projects/open-math-agents/.oma/work_ecd/'
seen={}
for f in sorted(glob.glob(W+f'certs_r{R}_*.jsonl')):
    for line in open(f):
        d=json.loads(line); seen[(d['n'],tuple(d['J']))]=line
open(W+f'merged_r{R}.jsonl','w').writelines(seen.values())
print('merged',len(seen))
PY
rm -f EcdCirculants/Instances/R$R/*.lean
python computations/mklean.py "$R" "$W/merged_r$R.jsonl" || exit 1
mods=$(sed 's/^import //' EcdCirculants/Instances/R$R.lean)
batch=(); fail=0
for m in $mods; do
  batch+=("$m")
  if [ ${#batch[@]} -ge 4 ]; then
    lake build "${batch[@]}" > "$W/lastbatch_r$R.log" 2>&1 || { fail=1; echo "FAILED: ${batch[*]}"; }
    batch=()
  fi
done
if [ ${#batch[@]} -gt 0 ]; then lake build "${batch[@]}" > "$W/lastbatch_r$R.log" 2>&1 || { fail=1; echo "FAILED: ${batch[*]}"; }; fi
echo "BATCHES DONE fail=$fail"
[ $fail -eq 0 ] && touch "$W/BUILD_OK_r$R"
