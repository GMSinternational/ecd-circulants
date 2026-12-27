"""Orders of 2s jumps for which the counting condition does not give the property AvoidsTwo (s = 2, 3).
Rule 1: pairs that generate subgroups of orders k_i >= 7 with 8 * sum(1 / k_i) < 1 (last class on fewer than n / 2 vertices).
Rule 2 (s = 3): four jumps of order m, 9 <= m <= 31, last class on 4 vertices per coset, and a pair of index h with
        8 (q + h) < n, where n = q m and q > 2 h or h = 1.
Counts only; the placement itself is not checked here.   usage: python strong_types.py s n_max"""
import sys
from math import gcd, lcm, comb
from fractions import Fraction as Fr
from itertools import combinations, combinations_with_replacement as cwr
from collections import Counter

def pairings(k):
    if not k: yield (); return
    a = k[0]
    for i in range(1, len(k)):
        for r in pairings(k[1:i] + k[i + 1:]): yield ((a, k[i]),) + r

def main():
    s, N = int(sys.argv[1]), int(sys.argv[2])
    PM = list(pairings(tuple(range(2 * s))))
    phi = lambda o: sum(1 for k in range(1, o // 2 + 1) if gcd(k, o) == 1)
    tot = 0
    for n in range(4 * s + 1, N + 1, 2):
        D = [d for d in range(3, n + 1, 2) if n % d == 0]
        cap = {d: phi(d) for d in D}
        bad = []; sets = 0
        for t in cwr(D, 2 * s):
            if lcm(*t) != n: continue
            C = Counter(t)
            if any(k > cap[o] for o, k in C.items()): continue
            ok = False
            for M in PM:
                ks = [lcm(t[a], t[b]) for a, b in M]
                if min(ks) >= 7 and 8 * sum(Fr(1, k) for k in ks) < 1: ok = True; break
            if not ok and s == 3:
                for c in combinations(range(6), 2):
                    m = lcm(*(t[i] for i in range(6) if i not in c)); k = lcm(t[c[0]], t[c[1]])
                    h, q = n // k, n // m
                    if 9 <= m <= 31 and k >= 7 and (h == 1 or q > 2 * h) and 8 * (q + h) < n: ok = True; break
            if not ok:
                w = 1
                for o, k in C.items(): w *= comb(cap[o], k)
                bad.append(t); sets += w
        if bad:
            tot += sets
            print(n, len(bad), "types,", sets, "sets", bad[:6], flush=True)
    print("total sets", tot)
main()
