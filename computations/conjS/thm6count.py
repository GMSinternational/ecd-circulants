"""r = 2: count sets newly closed by Theorem 6 (ecdIndexEq_of_unit_third_twisted_pairs) beyond known
results and Theorem 5.  Twisted pair (TwistedPairCond, either orientation): a unit, n = d L with
d >= 3, L >= 5 odd, b = a d w (mod n) with 0 < w <= L, gcd(w, L) = 1.
usage: python thm6count.py NMIN NMAX"""
import sys
from math import gcd
from itertools import combinations
from known_r2 import isprime, vex, thm1
from thm5count import pairings, t5pair


def twisted(n, a, b):
    if gcd(a, n) != 1:
        return False
    for d in range(3, n + 1, 2):
        if n % d or n // d < 5:
            continue
        L = n // d
        for w in range(1, L + 1):
            if gcd(w, L) == 1 and (a * d * w - b) % n == 0:
                return True
    return False


def t6pair(n, p, q):
    return t5pair(n, p, q) or twisted(n, p, q) or twisted(n, q, p)


def main(lo, hi):
    for n in range(lo, hi + 1, 2):
        if isprime(n):
            continue
        h = (n - 1) // 2
        unc = t5 = t6 = t6_l3 = 0
        ex = None
        for J in combinations(range(1, h + 1), 4):
            g = n
            for j in J:
                g = gcd(g, j)
            if g != 1 or all(gcd(n, j) == 1 for j in J) or thm1(n, J) or vex(n, J, True):
                continue
            unc += 1
            if any(all(t5pair(n, p, q) for p, q in P) for P in pairings(J)):
                t5 += 1
                continue
            if any(all(t6pair(n, p, q) for p, q in P) for P in pairings(J)):
                t6 += 1
                ex = ex or J
        print(n, "uncovered_by_known", unc, "closed_by_T5", t5, "new_by_T6", t6, "example", ex,
              "left", unc - t5 - t6, flush=True)


if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]))
