import math, collections
from posdata import check_family
from const import vals
def famE(n, s, t):
    sq = [(0, 0), (1, t), (s, 1), (s + 1, t + 1)]
    L = sq + [(2, 2 * t), (s + 3, 3 * t + 1), (3, 3 * t), (s + 2, 2 * t + 1)]
    return dict(p=2, q=s + 3, pp=2 * t, qq=3 * t + 1, x1=0, x2=0, y1=1, y2=0, EA={2, s + 2}, EB={3 * t, 2 * t}, L=L)
seen = collections.Counter(); bad = 0; tot = 0; mins = collections.defaultdict(lambda: 10**9)
for n in range(7, 302, 2):
    for s in range(2, n, 2):
        if math.gcd(s, n) != 1: continue
        t = pow(s, -1, n)
        if t % 2 == 0 or not (2 * s > n and 3 * t < n): continue
        tot += 1; F = famE(n, s, t); e = check_family(n, s, t, **F)
        if e: bad += 1; print(n, s, t, e[:3])
        seen[vals(n, s, t, F)] += 1
        for k, v in {'n-s-3': n - s - 3, 'n-3t-2': n - 3 * t - 2, 't': t, 's-4': s - 4, 'n-s':n-s}.items(): mins[k] = min(mins[k], v)
print('E tot', tot, 'bad', bad, 'patterns', len(seen), dict(mins))
for v in seen: print(v)
