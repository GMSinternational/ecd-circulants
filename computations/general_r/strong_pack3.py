"""Six jumps: for the order types left to a finite check (17 <= n <= n_max), can the 4-cycles of three pairs be placed by first
fit on fewer than n / 2 vertices?  Random jump sets of every order type; sets that fail are printed.  Numerical test only.
usage: python strong_pack3.py n_min n_max samples_per_type"""
import sys, random
from math import gcd, lcm
from itertools import combinations_with_replacement as cwr, permutations
from collections import Counter

def pairings(k):
    if not k: yield (); return
    for i in range(1, len(k)):
        for r in pairings(k[1:i] + k[i + 1:]): yield ((k[0], k[i]),) + r

def pack(n, P):
    occ = 0
    for x, y in P:
        h = gcd(gcd(n, x), y); k = n // h
        for v in range(h - 1, -1, -1):
            for t in range(k):
                s = 0
                for z in (0, x, x + y, y): s |= 1 << ((v + h * t + z) % n)
                if not occ & s: occ |= s; break
            else: return False
    return True

def ok(n, J):
    for M in PM:
        P = [(J[a], J[b]) for a, b in M]; hs = [gcd(gcd(n, x), y) for x, y in P]
        if 8 * sum(hs) < n and all(n // h >= 7 for h in hs):
            if any(pack(n, Q) for Q in permutations(P)): return True
    return False

PM = list(pairings(tuple(range(6))))
def main():
    lo, hi, S = map(int, sys.argv[1:4]); random.seed(1)
    for n in range(lo, hi + 1, 2):
        D = [d for d in range(3, n + 1, 2) if n % d == 0]
        G = {d: [k * (n // d) for k in range(1, d // 2 + 1) if gcd(k, d) == 1] for d in D}
        T = F = 0; bad = Counter(); ex = {}
        for t in cwr(D, 6):
            C = Counter(t)
            if lcm(*t) != n or any(k > len(G[o]) for o, k in C.items()): continue
            for _ in range(S):
                J = [j for o, k in C.items() for j in random.sample(G[o], k)]
                T += 1
                if not ok(n, J): bad[t] += 1; F += 1; ex[t] = sorted(J)
        if F: print(n, "tested", T, "failed", F, [(t, c, ex[t]) for t, c in bad.most_common(3)], flush=True)
    print("done", lo, hi)
main()
