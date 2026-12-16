"""For r=2 sets closed only by 'Theorem 5 pair + vexpaer-type pair', classify the vexpaer-type pair (p,q):
if one jump is a unit u, normalise to (1, q*u^-1) and record (L = n/g, w = q'/g mod L up to sign);
otherwise record 'no unit'.  Also for all uncovered sets with such a pair.  usage: python mixedtypes.py n..."""
import sys
from math import gcd
from itertools import combinations
from known_r2 import vex, thm1
from thm5count import pairings, t5pair, vexpair


def norm(n, p, q):
    for x, y in ((p, q), (q, p)):
        if gcd(n, x) == 1:
            y2 = y * pow(x, -1, n) % n
            g = gcd(n, y2)
            L = n // g
            w = (y2 // g) % L
            w = min(w, L - w)
            return ('unit', L, g, w)
    return ('nounit', n // gcd(n, p), n // gcd(n, q))


for n in [int(x) for x in sys.argv[1:]]:
    h = (n - 1) // 2
    hist = {}
    for J in combinations(range(1, h + 1), 4):
        g = n
        for j in J:
            g = gcd(g, j)
        if g != 1 or all(gcd(n, j) == 1 for j in J) or thm1(n, J) or vex(n, J, True):
            continue
        if any(all(t5pair(n, p, q) for p, q in P) for P in pairings(J)):
            continue
        keys = set()
        for P in pairings(J):
            if all(t5pair(n, p, q) or vexpair(n, p, q) for p, q in P):
                for p, q in P:
                    if not t5pair(n, p, q):
                        keys.add(norm(n, p, q))
        if keys:
            k = min(keys)
            hist[k] = hist.get(k, 0) + 1
    print(n, dict(sorted(hist.items())), flush=True)
