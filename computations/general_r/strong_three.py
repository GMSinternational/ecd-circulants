"""Six jumps: which connected sets are left for the property AvoidsTwo after three rules?  (numerical test, random sets per order type)
A. three pairs, 4-cycles placed by first fit on fewer than n / 2 vertices;
B. four jumps of order m, 9 <= m <= 31 (last class on 4 vertices per coset), and a pair of index h: first fit such that every coset
   gets at most (m - 1) / 4 vertices of the pair, and 8 (q + h) < n, n = q m;
C. four jumps of order m >= 9 (AvoidsTwo is proved) and a pair with at most two vertices in every residue class modulo q, which
   meets fewer than q / 2 residue classes.
usage: python strong_three.py n_min n_max samples_per_type"""
import sys, random
from math import gcd, lcm
from itertools import combinations_with_replacement as cwr, permutations, combinations
from collections import Counter

def pairings(k):
    if not k: yield (); return
    for i in range(1, len(k)):
        for r in pairings(k[1:i] + k[i + 1:]): yield ((k[0], k[i]),) + r

def place(n, P, q=1, D=10**9):
    occ = 0; cnt = [0] * q
    for x, y in P:
        h = gcd(gcd(n, x), y); k = n // h
        for v in range(h - 1, -1, -1):
            for t in range(k):
                p = [(v + h * t + z) % n for z in (0, x, x + y, y)]
                if any(occ >> u & 1 for u in p): continue
                c = Counter(u % q for u in p)
                if any(cnt[r] + e > D for r, e in c.items()): continue
                for u in p: occ |= 1 << u; cnt[u % q] += 1
                break
            else: return None
    return cnt

def rule(n, J):
    for M in PM:
        P = [(J[a], J[b]) for a, b in M]; hs = [gcd(gcd(n, x), y) for x, y in P]
        if 8 * sum(hs) < n and all(n // h >= 7 for h in hs):
            if any(place(n, Q) for Q in permutations(P)): return "A"
    for c in combinations(range(6), 2):
        x, y = J[c[0]], J[c[1]]; R = [J[i] for i in range(6) if i not in c]
        q = gcd(n, *R); m = n // q; h = gcd(gcd(n, x), y)
        if n // h < 7 or m < 9: continue
        if m <= 31 and 8 * (q + h) < n and place(n, [(x, y)], q, (m - 1) // 4): return "B"
        if q > 1:
            for D in (1, 2):
                r = place(n, [(x, y)], q, D)
                if r and 2 * sum(1 for e in r if e) < q: return "C"
    return None

PM = list(pairings(tuple(range(6))))
lo, hi, S = map(int, sys.argv[1:4]); random.seed(2)
tot = Counter()
for n in range(lo, hi + 1, 2):
    D = [d for d in range(3, n + 1, 2) if n % d == 0]
    G = {d: [k * (n // d) for k in range(1, d // 2 + 1) if gcd(k, d) == 1] for d in D}
    bad = {}
    for t in cwr(D, 6):
        C = Counter(t)
        if lcm(*t) != n or any(k > len(G[o]) for o, k in C.items()): continue
        for _ in range(S):
            J = [j for o, k in C.items() for j in random.sample(G[o], k)]
            r = rule(n, J); tot[r] += 1
            if r is None: bad.setdefault(t, sorted(J))
    if bad: print(n, len(bad), "types left", list(bad.items())[:3], flush=True)
print("done", lo, hi, dict(tot))
