import math, itertools, sys, collections
from twostraight import check
NMIN, NMAX = int(sys.argv[1]), int(sys.argv[2])
tab = collections.defaultdict(collections.Counter)
for n in range(NMIN, NMAX + 1, 2):
    for c in range(2, n - 1):
        if math.gcd(c, n) != 1: continue
        t = pow(c, -1, n)
        if c % 2 == t % 2: continue
        Q = {0, 1, (1 + c) % n, c}
        for d in (1, -1):
            for u in range(n):
                w = (u + c + d) % n
                T = {u, w}
                if len(T) < 2 or T & Q: continue
                # neighbours in the small square must avoid Q too
                ju, jw = u * t % n, w * t % n
                fa = lambda v: 'A1' if 2 <= v <= c - 1 else 'A2'
                fb = lambda j: 'B1' if 2 <= j <= t - 1 else 'B2'
                key = (c % 2, d, fa(u), u % 2, fb(ju), ju % 2, fa(w), w % 2, fb(jw), jw % 2)
                ok = any(check(n, c, T, b) for b in itertools.product((0, 1), repeat=4))
                tab[key][ok] += 1
mixed = {k: v for k, v in tab.items() if len(v) == 2}
print('keys', len(tab), 'mixed', len(mixed))
for k, v in sorted(tab.items()):
    if v[True]: print(k, dict(v))
for k, v in list(mixed.items())[:10]: print('MIXED', k, dict(v))
