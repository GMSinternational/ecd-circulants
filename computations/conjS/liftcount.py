"""r = 2: estimate how many sets left after known results, Theorem 5 and Theorem 6 would be closed by a
general version of ecdIndexEq_two_of_lift.  Pair B = g (a', b') with n = g m, a', b' units mod m.
Pair A: (i) twisted with d = g (at most 3 class-2 points per residue class mod g): need 3 * 4 < m;
(ii) Theorem 5 pair (4 points): 4 * 4 < m; (iii) twisted with d != g (8 points): 8 * 4 < m.
usage: python liftcount.py NMIN NMAX"""
import sys
from math import gcd
from itertools import combinations
from known_r2 import isprime, vex, thm1
from thm5count import pairings, t5pair
from thm6count import t6pair


def twisted_d(n, a, b):
    ds = set()
    if gcd(a, n) != 1:
        return ds
    for d in range(3, n + 1, 2):
        if n % d or n // d < 5:
            continue
        L = n // d
        for w in range(1, L + 1):
            if gcd(w, L) == 1 and (a * d * w - b) % n == 0:
                ds.add(d)
    return ds


def lift_ok(n, A, B, only7=False):
    g = gcd(n, gcd(*B))
    if g == 1:
        return False
    m = n // g
    a1, b1 = B[0] // g, B[1] // g
    if gcd(a1, m) != 1 or gcd(b1, m) != 1 or m < 7:
        return False
    ds = twisted_d(n, *A) | twisted_d(n, A[1], A[0])
    if not only7 and g in ds and 12 < m:
        return True
    if t5pair(n, *A) and 16 < m:
        return True
    if ds and 32 < m:
        return True
    return False


def main(lo, hi):
    for n in range(lo, hi + 1, 2):
        if isprime(n):
            continue
        h = (n - 1) // 2
        left = closed = 0
        ex = None
        for J in combinations(range(1, h + 1), 4):
            g = n
            for j in J:
                g = gcd(g, j)
            if g != 1 or all(gcd(n, j) == 1 for j in J) or thm1(n, J) or vex(n, J, True):
                continue
            if any(all(t6pair(n, p, q) for p, q in P) for P in pairings(J)):
                continue
            left += 1
            if any(lift_ok(n, P[0], P[1]) or lift_ok(n, P[1], P[0]) for P in pairings(J)):
                closed += 1
                ex = ex or J
        print(n, "left_after_T6", left, "closed_by_lift", closed, "example", ex, flush=True)


if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]))
