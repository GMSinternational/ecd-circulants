#!/bin/bash
export PATH="$HOME/.elan/bin:$PATH"
cd /c/Users/s1/projects/ecd-circulants
mods=$(sed 's/^import //' EcdCirculants/Instances/R2.lean)
batch=()
fail=0
for m in $mods; do
  batch+=("$m")
  if [ ${#batch[@]} -ge 4 ]; then
    lake build "${batch[@]}" > /tmp/b.log 2>&1 || { fail=1; grep -i "error" /tmp/b.log | head -3; }
    batch=()
  fi
done
[ ${#batch[@]} -gt 0 ] && { lake build "${batch[@]}" > /tmp/b.log 2>&1 || { fail=1; grep -i error /tmp/b.log | head -3; }; }
echo "BATCHES DONE fail=$fail"
