"""r = 2, n >= 65: which connected C_n(j1..j4) (odd n, 0<j<n/2) are not covered by known results.

Known (all Lean):
  tomato414941 : all jumps coprime to n (n > 64), or n prime (n > 64).
  vexpaer      : some pairing into (p1 < p2) with gcd(n,p1,p2) = 1 and
                 (both coprime) or (gcd(n,p2) >= 3 and n/gcd(n,p2) >= 5)   [literal statement]
                 'swap' variant: also allow the condition on p1 instead of p2 (not in their Lean).
  ours Thm 1   : 5 | n and all jumps = +-u mod 5, u not 0 mod 5.
usage: python known_r2.py NMIN NMAX
"""
import sys
from math import gcd
from itertools import combinations


def isprime(n):
    return n > 1 and all(n % p for p in range(2, int(n ** .5) + 1))


def pair_ok(n, p, q, swap):
    if gcd(n, gcd(p, q)) != 1:
        return False
    if gcd(n, p) == 1 and gcd(n, q) == 1:
        return True
    if gcd(n, q) >= 3 and n // gcd(n, q) >= 5:
        return True
    if swap and gcd(n, p) >= 3 and n // gcd(n, p) >= 5:
        return True
    return False


def vex(n, J, swap):
    a, b, c, d = J
    for P in (((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c))):
        if all(pair_ok(n, p, q, swap) for p, q in P):
            return True
    return False


def thm1(n, J):
    if n % 5:
        return False
    r = {j % 5 for j in J}
    return r <= {1, 4} or r <= {2, 3}


def main(lo, hi):
    for n in range(lo, hi + 1, 2):
        if isprime(n):
            continue
        h = (n - 1) // 2
        tot = lit = sw = 0
        ex = []
        for J in combinations(range(1, h + 1), 4):
            g = n
            for j in J:
                g = gcd(g, j)
            if g != 1:
                continue
            if all(gcd(n, j) == 1 for j in J):
                continue
            tot += 1
            if thm1(n, J):
                continue
            if vex(n, J, False):
                continue
            lit += 1
            if vex(n, J, True):
                continue
            sw += 1
            if len(ex) < 4:
                ex.append(J)
        print(n, "noncoprime", tot, "uncovered_literal", lit, "uncovered_swap", sw, ex, flush=True)


if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]))
