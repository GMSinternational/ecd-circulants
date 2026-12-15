"""Candidate case rule for Conjecture S, invertible case C_n(1,c), c even, c^{-1} odd.
Two straight vertices T={u,u+delta}; verified with the short-path test and with the full check."""
import itertools, math, sys, collections
from short import short_ok
from twostraight import check
FAM = {'A': (2, lambda c: -c), 'C': (lambda c: 1 + 2 * c, lambda c: 1), 'H': (2, lambda c: c), 'E': (2, lambda c: c + 1)}
def fam(name, c):
    u, d = FAM[name]; u = u(c) if callable(u) else u; return u, d(c)
def rule(n, c, t):
    if c == 2: return 'C'
    if 2 * c < n: return 'A'
    if 2 * t > n: return 'C'
    if 3 * t > n: return 'H'
    return 'E'
N0, N = int(sys.argv[1]), int(sys.argv[2]); bad = []; tot = 0; tab = collections.defaultdict(collections.Counter)
for n in range(N0, N + 1, 2):
    for c in range(2, n - 1, 2):
        if math.gcd(c, n) != 1: continue
        t = pow(c, -1, n)
        if t % 2 == 0: continue
        tot += 1
        okf = {}
        for f in FAM:
            u, d = fam(f, c)
            bs = [b for b in itertools.product((0, 1), repeat=4) if short_ok(n, c, u, d, 3, b)]
            okf[f] = bs
        tab[(c == 2, 2 * c < n, 2 * t < n, 3 * t < n)][''.join(f for f in FAM if okf[f])] += 1
        f = rule(n, c, t); u, d = fam(f, c)
        if not okf[f] or not check(n, c, {u % n, (u + d) % n}, okf[f][0]): bad.append((n, c, t, f))
print('tot', tot, 'bad', len(bad), bad[:20])
for k, v in sorted(tab.items()): print(k, dict(v))
