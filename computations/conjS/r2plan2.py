"""Refinement of r2plan.py: when A is connected and B is disconnected (g_B copies of order m_B),
use the actual support shape of A and count its points per coset of g_B*Z_n:
need max_coset |S_A cap coset| * s_B < m_B.  Shapes: support-4 pairs -> square {0,p,p+q,q};
Case 2a -> the 8 points x*a + y*b of vexpaer's construction (a = jump with smaller gcd)."""
import sys
from math import gcd
from itertools import combinations
from known_r2 import isprime, vex, thm1
from thm5count import pairings
from r2plan import pair_info, closes


def shape(n, p, q, s):
    if s == 4:
        return [0, p % n, (p + q) % n, q % n]
    a, b = (p, q) if gcd(n, p) <= gcd(n, q) else (q, p)
    d = gcd(n, b); L = n // d
    c = a * pow(b // d, -1, L) % L
    pts = [(d - 2, L - 3), (d - 2, L - 2), (d - 1, L - 3), (d - 1, L - 2), (d - 1, L - 1)]
    pts += [(0, (L - j + c) % L) for j in (1, 2, 3)]
    return [(x * a + y * b) % n for x, y in pts]


def closes2(n, P):
    if closes(n, P):
        return True
    infos = [pair_info(n, p, q) for p, q in P]
    if any(i is None for i in infos):
        return False
    for (A, PA), (B, PB) in (((infos[0], P[0]), (infos[1], P[1])), ((infos[1], P[1]), (infos[0], P[0]))):
        if A[0] == 1 and B[0] > 1:
            S = shape(n, PA[0], PA[1], A[2])
            mult = max(sum(1 for z in S if z % B[0] == r) for r in range(B[0]))
            if mult * B[2] < B[1]:
                return True
    return False


for n in range(int(sys.argv[1]), int(sys.argv[2]) + 1, 2):
    if isprime(n):
        continue
    h = (n - 1) // 2
    unc = ok = 0
    ex = []
    for J in combinations(range(1, h + 1), 4):
        g = n
        for j in J:
            g = gcd(g, j)
        if g != 1 or all(gcd(n, j) == 1 for j in J) or thm1(n, J) or vex(n, J, True):
            continue
        unc += 1
        if any(closes2(n, P) for P in pairings(J)):
            ok += 1
        elif len(ex) < 5:
            ex.append(J)
    print(n, 'uncovered', unc, 'closable', ok, 'left', unc - ok, ex, flush=True)
