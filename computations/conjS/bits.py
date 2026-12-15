import itertools, math, collections, sys
from short import short_ok
FAM = {'A': (lambda c: 2, lambda c: -c), 'C': (lambda c: 1 + 2 * c, lambda c: 1), 'H': (lambda c: 2, lambda c: c), 'E': (lambda c: 2, lambda c: c + 1)}
def rule(n, c, t):
    if c == 2: return 'C'
    if 2 * c < n: return 'A'
    if 2 * t > n: return 'C'
    if 3 * t > n: return 'H'
    return 'E'
tab = collections.defaultdict(collections.Counter)
for n in range(7, 102, 2):
    for c in range(2, n - 1, 2):
        if math.gcd(c, n) != 1: continue
        t = pow(c, -1, n)
        if t % 2 == 0: continue
        f = rule(n, c, t); u, d = FAM[f][0](c), FAM[f][1](c)
        bs = tuple(b for b in itertools.product((0, 1), repeat=4) if short_ok(n, c, u, d, 3, b))
        tab[(f, 2 * t < n, c == 2)][bs] += 1
for k, v in sorted(tab.items()): print(k, dict(v))
