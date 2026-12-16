"""r = 2: count sets newly closed by Theorem 5 (ecdIndexEq_of_unit_or_third_pairs) beyond known results,
and classify what is left.  Theorem 5 pair condition: both jumps units, or {a, n/3} with gcd(a, n/3) = 1
(3 | a needs n >= 39).  Left-over L3 sets: describe the other pair (p, q) by (gcd(n,p), gcd(n,q), gcd(n,p,q)).
usage: python thm5count.py NMIN NMAX"""
import sys
from math import gcd
from itertools import combinations
from known_r2 import isprime, vex, thm1


def pairings(J):
    a, b, c, d = J
    return (((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c)))


def t5pair(n, p, q):
    if gcd(n, p) == 1 and gcd(n, q) == 1:
        return True
    if n % 3 == 0:
        d = n // 3
        for x, y in ((p, q), (q, p)):
            if y == d and gcd(x, d) == 1 and (x % 3 or n >= 39):
                return True
    return False


def vexpair(n, p, q):
    # swap variant of vexpaer pair condition
    if gcd(n, gcd(p, q)) != 1:
        return False
    if gcd(n, p) == 1 and gcd(n, q) == 1:
        return True
    return (gcd(n, q) >= 3 and n // gcd(n, q) >= 5) or (gcd(n, p) >= 3 and n // gcd(n, p) >= 5)


def main(lo, hi):
    for n in range(lo, hi + 1, 2):
        if isprime(n) or n % 3:
            continue
        h = (n - 1) // 2
        d = n // 3
        unc = closed = mixed = 0
        rest = {}
        ex = {}
        for J in combinations(range(1, h + 1), 4):
            g = n
            for j in J:
                g = gcd(g, j)
            if g != 1 or all(gcd(n, j) == 1 for j in J) or thm1(n, J) or vex(n, J, True):
                continue
            unc += 1
            if any(all(t5pair(n, p, q) for p, q in P) for P in pairings(J)):
                closed += 1
                continue
            # mixed: L3 pair (Thm5) + other pair covered by vexpaer's construction (support 8)
            if any(all(t5pair(n, p, q) or vexpair(n, p, q) for p, q in P) for P in pairings(J)):
                mixed += 1
                continue
            if d in J:
                best = None
                for P in pairings(J):
                    (x, y), (p, q) = (P[0], P[1]) if d in P[0] else (P[1], P[0])
                    if not t5pair(n, x, y):
                        continue
                    key = (gcd(n, p), gcd(n, q), gcd(n, gcd(p, q)))
                    key = tuple(sorted(key[:2])) + (key[2],)
                    best = key if best is None or key < best else best
                k = ("L3", best)
            else:
                k = ("noL3",)
            rest[k] = rest.get(k, 0) + 1
            ex.setdefault(k, J)
        print(n, "uncovered", unc, "closed_by_T5", closed, "T5+vexpaer_mixed", mixed, flush=True)
        for k in sorted(rest, key=str):
            print("   ", k, rest[k], ex[k], flush=True)


if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]))
