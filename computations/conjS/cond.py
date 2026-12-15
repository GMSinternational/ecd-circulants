import math, itertools, collections
from twostraight import check
def ok(n, c, u, d):
    Q = {0, 1, (1 + c) % n, c}; T = {u % n, (u + c + d) % n}
    return len(T) == 2 and not T & Q and any(check(n, c, T, b) for b in itertools.product((0, 1), repeat=4))
rows = []
for n in range(15, 62, 2):
    for c in range(2, n - 1, 2):
        if math.gcd(c, n) != 1: continue
        t = pow(c, -1, n)
        if t % 2 == 0: continue
        rows.append((n, c, t, ok(n, c, 2, 1), ok(n, c, c - 2, 1), ok(n, c, -2*c, -1), ok(n,c,1+2*c,-1)))
tab = collections.Counter()
for n, c, t, A, B, C, D in rows:
    tab[(t < n // 2, (2 * t) % n % 2, c < n // 2, A, B, C, D)] += 1
for k, v in sorted(tab.items()): print(k, v)
