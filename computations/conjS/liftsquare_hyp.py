"""r = 2 (2026-12-19): hypothetical test for the sets left by liftexact.py / liftexact_neg.py: if
every connected pair (p, q) had a colouring whose class 2 is the 4-cycle {0, p, p+q, q} (with sign
variants), would the exact lift close the set?  Only a guide for where a support-4 colouring
(cf. sqsat.py) would help; no such colouring is proved for non-unit pairs.  usage: python liftsquare_hyp.py N"""
import sys
from math import gcd
from itertools import combinations
from known_r2 import isprime, vex, thm1
from thm5count import pairings
from thm6count import t6pair
from liftcount import lift_ok
from liftexact import lift_exact
from liftexact_neg import b_squares2


def hyp(n, A, B):
    g = gcd(n, gcd(*B))
    if g == 1 or gcd(n, gcd(*A)) != 1:
        return False
    m = n // g
    a1, b1 = B[0] // g, B[1] // g
    if gcd(a1, m) != 1 or gcd(b1, m) != 1 or m < 7 or a1 == b1:
        return False
    p, q = A
    for s, t in ((1, 1), (1, -1), (-1, 1), (-1, -1)):
        S0 = {0, s * p % n, (s * p + t * q) % n, t * q % n}
        T = [set() for _ in range(g)]
        for v in S0:
            T[v % g].add(v // g % m)
        for S1 in b_squares2(m, a1, b1):
            if all(len({(x - y) % m for x in Ti for y in S1}) < m for Ti in T):
                return True
    return False


if __name__ == "__main__":
    n = int(sys.argv[1])
    h = (n - 1) // 2
    left = new = 0
    rest = []
    for J in combinations(range(1, h + 1), 4):
        g = n
        for j in J:
            g = gcd(g, j)
        if g != 1 or all(gcd(n, j) == 1 for j in J) or thm1(n, J) or vex(n, J, True):
            continue
        if any(all(t6pair(n, p, q) for p, q in P) for P in pairings(J)):
            continue
        if any(lift_ok(n, *P) or lift_ok(n, P[1], P[0]) or lift_exact(n, *P, False)
               or lift_exact(n, P[1], P[0], False) for P in pairings(J)):
            continue
        left += 1
        if any(hyp(n, *P) or hyp(n, P[1], P[0]) for P in pairings(J)):
            new += 1
        else:
            rest.append(J)
    print(n, "left", left, "closed_if_square_support", new, "rest_sample", rest[:6], flush=True)
