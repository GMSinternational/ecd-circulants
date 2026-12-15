import math, collections
from posdata import clsS, prev, famH
def vals(n, s, t, F):
    out = []
    for i, j in F['L']:
        p, q, pp, qq = F['p'], F['q'], F['pp'], F['qq']
        out.append(((clsS(s, p, q, F['x1'], F['x2'], i), i in F['EA']), (clsS(s, p, q, F['x1'], F['x2'], prev(n, i)), prev(n, i) in F['EA']),
                    (clsS(t, pp, qq, F['y1'], F['y2'], j), not (j in F['EB'])), (clsS(t, pp, qq, F['y1'], F['y2'], prev(n, j)), not (prev(n, j) in F['EB']))))
    return tuple(out)
def region_H(n, s, t): return 2 * s > n and 2 * t < n < 3 * t
seen = collections.Counter()
for n in range(7, 302, 2):
    for s in range(2, n, 2):
        if math.gcd(s, n) != 1: continue
        t = pow(s, -1, n)
        if t % 2 == 0 or not region_H(n, s, t): continue
        seen[vals(n, s, t, famH(n, s, t))] += 1
print(len(seen))
for v, k in seen.items():
    print(k)
    for row in v: print('  ', row)
