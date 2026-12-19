"""r = 2 (2026-12-19): like liftexact.py, but pair A may also be coloured through the negated jump
(PairColouring.negFst: (n - p, q) and (p, n - q)), and B through every unit multiple u (a' -> u a',
b' -> u b', then scaled back), on the sets liftexact.py leaves.  usage: python liftexact_neg.py N"""
import sys
from math import gcd
from itertools import combinations
from known_r2 import isprime, vex, thm1
from thm5count import pairings
from thm6count import t6pair
from liftcount import lift_ok
from liftexact import tt_vertices, lift_exact


def a_supports2(n, p, q):
    out = set()
    for a, b in ((p, q), (q, p), (n - p, q), (q, n - p), (p, n - q), (n - q, p)):
        if gcd(a, n) != 1:
            continue
        for d in range(3, n + 1, 2):
            if n % d or n // d < 5:
                continue
            L = n // d
            for w in range(1, L + 1):
                if gcd(w, L) == 1 and (a * d * w - b) % n == 0:
                    out.add(frozenset(a * v % n for v in tt_vertices(d, L, w)))
    return out


def b_squares2(m, a1, b1):
    out = set()
    for u in range(1, m):
        if gcd(u, m) != 1:
            continue
        x, y = u * a1 % m, u * b1 % m
        x, y = min(x, m - x), min(y, m - y)
        if x == y:
            continue
        ui = pow(u, -1, m)
        # colourPair on (x, y), then scaled by u^-1 (with the sign changes undone by negFst)
        out.add(frozenset(ui * z % m for z in (0, x, x + y, y)))
    return out


def lift2(n, A, B):
    g = gcd(n, gcd(*B))
    if g == 1:
        return False
    m = n // g
    a1, b1 = B[0] // g, B[1] // g
    if gcd(a1, m) != 1 or gcd(b1, m) != 1 or m < 7 or a1 == b1:
        return False
    for S0 in a_supports2(n, *A):
        T = [set() for _ in range(g)]
        for v in S0:
            T[v % g].add(v // g % m)
        for S1 in b_squares2(m, a1, b1):
            if all(len({(t - s) % m for t in Ti for s in S1}) < m for Ti in T):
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
        if any(lift2(n, *P) or lift2(n, P[1], P[0]) for P in pairings(J)):
            new += 1
        else:
            rest.append(J)
    print(n, "left_after_exact", left, "closed_by_neg_and_scale", new, "rest_sample", rest[:6], flush=True)
