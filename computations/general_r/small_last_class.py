"""For odd n and connected L with |L| = 6 (up to units): a colouring of C_n(L) with six classes and a last class on fewer than n / 2
vertices.  Then one table settles every pair of vertices.  usage: python small_last_class.py n seconds_per_set [max_sets]"""
import sys, time
from itertools import combinations
from math import gcd
from ortools.sat.python import cp_model
n, lim = int(sys.argv[1]), float(sys.argv[2]); mx = int(sys.argv[3]) if len(sys.argv) > 3 else 10**9
U = [u for u in range(1, n) if gcd(u, n) == 1]; f = lambda z: min(z % n, -z % n)
R = sorted({min(tuple(sorted(f(u * j) for j in L)) for u in U) for L in combinations(range(1, (n + 1) // 2), 6) if gcd(n, *L) == 1})
t0 = time.time(); res = {}; sizes = {}
for L in R[:mx]:
    M = cp_model.CpModel(); K = 7
    x = {(j, v, c, b): M.NewBoolVar("") for j in L for v in range(n) for c in range(K) for b in (0, 1)}
    used = [M.NewBoolVar("") for _ in range(n)]
    for j in L:
        for v in range(n): M.AddExactlyOne(x[j, v, c, b] for c in range(K) for b in (0, 1))
    for v in range(n):
        for c in range(K):
            for b in (0, 1):
                e = [x[j, u, c, b] for j in L for u in (v, (v - j) % n)]
                if c < K - 1: M.AddAtMostOne(e)
                else: M.Add(sum(e) == used[v])
            if c < K - 1: M.Add(sum(x[j, u, c, 0] for j in L for u in (v, (v - j) % n)) == sum(x[j, u, c, 1] for j in L for u in (v, (v - j) % n)))
    M.Add(2 * sum(used) < n)
    S = cp_model.CpSolver(); S.parameters.num_workers = 2; S.parameters.max_time_in_seconds = lim
    r = S.StatusName(S.Solve(M)); res[r] = res.get(r, 0) + 1
    if r in ("OPTIMAL", "FEASIBLE"): k = sum(S.Value(u) for u in used); sizes[k] = sizes.get(k, 0) + 1
    else: print(n, L, r, flush=True)
print(n, "sets up to units", len(R), res, "sizes", sizes, round(time.time() - t0, 1), "s")
