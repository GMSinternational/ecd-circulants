"""r = 2 (2026-12-19): among the sets left after known results and Theorem 6, count those closed by the exact form
of the two-pair lift (ecdIndexEq_two_of_lift_exact): pair A coloured by
  (i) a twisted torus colouring p * ttColouring(d, L, w) of (p, q), q = p d w (mod n), or
  (ii) colourPair of a pair of units (class 2 on {0, a, a+b, b}),
and pair B = g (a', b') (a', b' units mod m = n/g, m >= 7) coloured by colourPair in C_m (class 2 on
the 4-cycle {0, a', a'+b', b'}, with the sign variants given by negFst / swap as an option).
Condition: for every copy i (residues mod g), T_i - S_1 != Z_m.
usage: python liftexact.py NMIN NMAX [signs]"""
import sys
from math import gcd
from itertools import combinations
from known_r2 import isprime, vex, thm1
from thm5count import pairings
from thm6count import t6pair
from vex2a_check import H, V
from liftcount import lift_ok


def tt_support(d, L, c):
    """class-2 vertices (column, row) of vexpaer's Case 2a colouring of T(d, L; c)"""
    s = set()
    for x in range(d):
        for y in range(L):
            w1 = (x + 1, y) if x < d - 1 else (0, (y + c) % L)
            if H(d, L, c, x, y) >= 4:
                s.add((x, y)); s.add(w1)
            if V(d, L, c, x, y) >= 4:
                s.add((x, y)); s.add((x, (y + 1) % L))
    return s


_tt = {}


def tt_vertices(d, L, w):
    key = (d, L, w)
    if key not in _tt:
        c = pow(w, -1, L)
        sup = tt_support(d, L, c)
        _tt[key] = frozenset(v for v in range(d * L) if (v % d, (v // d) * c % L) in sup)
    return _tt[key]


def a_supports(n, p, q):
    """class-2 sets of available colourings of pair (p, q)"""
    out = []
    for a, b in ((p, q), (q, p)):
        if gcd(a, n) != 1:
            continue
        for d in range(3, n + 1, 2):
            if n % d or n // d < 5:
                continue
            L = n // d
            for w in range(1, L + 1):
                if gcd(w, L) == 1 and (a * d * w - b) % n == 0:
                    out.append(frozenset(a * v % n for v in tt_vertices(d, L, w)))
    if gcd(p, n) == 1 and gcd(q, n) == 1 and n >= 7:
        out.append(frozenset({0, p % n, (p + q) % n, q % n}))
    return out


def b_squares(m, a1, b1, signs):
    sq = [(1, 1)] if not signs else [(1, 1), (-1, 1), (1, -1), (-1, -1)]
    return [frozenset({0, s * a1 % m, (s * a1 + t * b1) % m, t * b1 % m}) for s, t in sq]


def lift_exact(n, A, B, signs):
    g = gcd(n, gcd(*B))
    if g == 1:
        return False
    m = n // g
    a1, b1 = B[0] // g, B[1] // g
    if gcd(a1, m) != 1 or gcd(b1, m) != 1 or m < 7 or a1 == b1:
        return False
    for S0 in a_supports(n, *A):
        T = [set() for _ in range(g)]
        for v in S0:
            T[v % g].add(v // g % m)
        for S1 in b_squares(m, a1, b1, signs):
            if all(len({(t - s) % m for t in Ti for s in S1}) < m for Ti in T):
                return True
    return False


def main(lo, hi, signs):
    for n in range(lo, hi + 1, 2):
        if isprime(n):
            continue
        h = (n - 1) // 2
        left = closed = cnt = both = 0
        ex = None
        rest = []
        for J in combinations(range(1, h + 1), 4):
            g = n
            for j in J:
                g = gcd(g, j)
            if g != 1 or all(gcd(n, j) == 1 for j in J) or thm1(n, J) or vex(n, J, True):
                continue
            if any(all(t6pair(n, p, q) for p, q in P) for P in pairings(J)):
                continue
            left += 1
            e = any(lift_exact(n, P[0], P[1], signs) or lift_exact(n, P[1], P[0], signs)
                    for P in pairings(J))
            c = any(lift_ok(n, P[0], P[1]) or lift_ok(n, P[1], P[0]) for P in pairings(J))
            closed += e
            cnt += c
            if e and not c:
                ex = ex or J
            if e or c:
                both += 1
            else:
                rest.append(J)
        print(n, "left_after_T6", left, "count_lift", cnt, "exact_lift", closed, "union", both,
              "exact_only_example", ex, "first_rest", rest[:3], flush=True)


if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]), len(sys.argv) > 3)
