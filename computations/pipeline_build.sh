#!/bin/bash
# Merge all certificates, regenerate Lean files, build in batches; mark BUILD_OK on success.
W=/c/Users/s1/projects/open-math-agents/.oma/work_ecd
R=/c/Users/s1/projects/ecd-circulants
cd "$R"
python - <<'PY'
import json,glob
W='C:/Users/s1/projects/open-math-agents/.oma/work_ecd/'
seen={}
for f in sorted([f for f in glob.glob(W+'certs_r2_*.jsonl') if not f.endswith('all.jsonl.tmp')]):
    for line in open(f):
        d=json.loads(line); seen[(d['n'],tuple(d['J']))]=line
open(W+'certs_r2_all.jsonl.tmp','w').writelines(seen.values())
print('merged',len(seen))
PY
mv "$W/certs_r2_all.jsonl.tmp" "$W/merged_r2.jsonl"
rm -f EcdCirculants/Instances/R2/*.lean
python computations/mklean.py "$W/merged_r2.jsonl" || exit 1
bash "$W/build_r2.sh" > "$W/build_r2.log" 2>&1
if grep -q "BATCHES DONE fail=0" "$W/build_r2.log"; then touch "$W/BUILD_OK"; echo BUILD_OK; else echo BUILD_FAILED; fi
