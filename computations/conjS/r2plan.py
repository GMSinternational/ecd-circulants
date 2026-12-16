"""r = 2: which uncovered sets would close with
  (i)  Theorem 5 pairs (support 4: unit pair, or {a, n/3} with gcd(a, n/3) = 1),
  (ii) vexpaer Case 2a on a connected pair with L = n/max(gcd) >= 5 (support 8, to be ported),
  (iii) a per-coset merge for a disconnected pair: g = gcd(n,p,q) copies of C_m(p/g, q/g), m = n/g,
       each copy coloured by (i)/(ii) in Z_m and shifted separately inside its coset.
Merge (A then B): |S_A| * s_B < m_B, with |S_A| = g_A * s_A (crude bound), m_B = n / g_B.
usage: python r2plan.py NMIN NMAX"""
import sys
from math import gcd
from itertools import combinations
from known_r2 import isprime, vex, thm1
from thm5count import pairings


def conn_support(m, p, q):
    """support of a 3-ecd of the connected C_m(p,q) we can use, or None."""
    p %= m; q %= m
    p = min(p, m - p); q = min(q, m - q)
    if m < 7 or p == q or p == 0 or q == 0:
        return None
    gp, gq = gcd(m, p), gcd(m, q)
    if gp == 1 and gq == 1:
        return 4
    if m % 3 == 0 and m >= 15:
        d = m // 3
        for x, y in ((p, q), (q, p)):
            if y == d and gcd(x, d) == 1 and (x % 3 or m >= 39):
                return 4
    if m // max(gp, gq) >= 5:
        return 8
    return None


def pair_info(n, p, q):
    g = gcd(n, gcd(p, q))
    m = n // g
    s = conn_support(m, p // g, q // g)
    return None if s is None else (g, m, s)


def closes(n, P, use8=True, usecoset=True):
    infos = [pair_info(n, p, q) for p, q in P]
    if any(i is None for i in infos):
        return False
    if not use8 and any(i[2] == 8 for i in infos):
        return False
    if not usecoset and any(i[0] > 1 for i in infos):
        return False
    for A, B in ((infos[0], infos[1]), (infos[1], infos[0])):
        if A[0] * A[2] * B[2] < B[1]:
            return True
    return False


def main(lo, hi):
    for n in range(lo, hi + 1, 2):
        if isprime(n):
            continue
        h = (n - 1) // 2
        unc = c5 = c8 = cc = 0
        rest = {}
        ex = {}
        for J in combinations(range(1, h + 1), 4):
            g = n
            for j in J:
                g = gcd(g, j)
            if g != 1 or all(gcd(n, j) == 1 for j in J) or thm1(n, J) or vex(n, J, True):
                continue
            unc += 1
            Ps = pairings(J)
            if any(closes(n, P, False, False) for P in Ps):
                c5 += 1
            elif any(closes(n, P, True, False) for P in Ps):
                c8 += 1
            elif any(closes(n, P, True, True) for P in Ps):
                cc += 1
            else:
                k = tuple(sorted(str(pair_info(n, p, q)) for P in Ps for p, q in P))
                k = 'left'
                rest[k] = rest.get(k, 0) + 1
                if len(ex.setdefault(k, [])) < 5:
                    ex[k].append(J)
        print(n, 'uncovered', unc, 'T5', c5, '+port2a', c8, '+coset', cc, 'left', rest.get('left', 0), ex.get('left'), flush=True)


if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]))
