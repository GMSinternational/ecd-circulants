import math, itertools, sys, json
from twostraight import run
cases = []
for n in range(15, 62, 2):
    for c in range(2, n - 1):
        if math.gcd(c, n) != 1 or c in (1, n - 1): continue
        t = pow(c, -1, n)
        if c % 2 == t % 2: continue
        if (1 + c) % n in (0,) or c in (n - 1,): continue
        cases.append((n, c))
print(len(cases), file=sys.stderr)
out = {}
for n, c in cases:
    k, sols = run(n, c)
    out[f'{n},{c}'] = [k, [list(T) for T, b in sols]]
    print(n, c, k, len(sols), file=sys.stderr, flush=True)
json.dump(out, open('sols.json', 'w'))
