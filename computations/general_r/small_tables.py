"""For odd n (13..23): for each set L of six jumps up to units, a colouring of C_n(L) with six classes and a last class (class 6)
on fewer than n / 2 vertices.  Writes small_tables_<n>.json: [[L, rows], ...], rows[i][v] = 2 * class + bit of the edge v, v + L[i].
Every table is checked independently of the solver.   usage: python small_tables.py n [seconds per set]"""
import sys, time, json
from itertools import combinations
from math import gcd
from ortools.sat.python import cp_model
n = int(sys.argv[1]); lim = float(sys.argv[2]) if len(sys.argv) > 2 else 60
U = [u for u in range(1, n) if gcd(u, n) == 1]; f = lambda z: min(z % n, -z % n)
R = sorted({min(tuple(sorted(f(u * j) for j in L)) for u in U) for L in combinations(range(1, (n + 1) // 2), 6) if gcd(n, *L) == 1})
def check(L, T):
    last = 0
    for v in range(n):
        lab = [x for j, r in zip(L, T) for x in (r[v], r[(v - j) % n])]
        assert len(set(lab)) == 12 and all(x ^ 1 in lab for x in lab)
        last += any(x // 2 == 6 for x in lab)
    assert 2 * last < n and all(0 <= x < 14 for r in T for x in r)
    return last
out = []; t0 = time.time(); bad = 0; sizes = {}
for L in R:
    M = cp_model.CpModel(); K = 7
    x = {(j, v, c, b): M.NewBoolVar("") for j in L for v in range(n) for c in range(K) for b in (0, 1)}
    used = [M.NewBoolVar("") for _ in range(n)]
    for j in L:
        for v in range(n): M.AddExactlyOne(x[j, v, c, b] for c in range(K) for b in (0, 1))
    for v in range(n):
        for c in range(K):
            e = [[x[j, u, c, b] for j in L for u in (v, (v - j) % n)] for b in (0, 1)]
            if c == K - 1: M.Add(sum(e[0]) == used[v]); M.Add(sum(e[1]) == used[v])
            else: M.AddAtMostOne(e[0]); M.AddAtMostOne(e[1]); M.Add(sum(e[0]) == sum(e[1]))
    M.Add(2 * sum(used) < n)
    S = cp_model.CpSolver(); S.parameters.num_workers = 2; S.parameters.max_time_in_seconds = lim
    if S.Solve(M) not in (cp_model.OPTIMAL, cp_model.FEASIBLE): bad += 1; print(n, L, "none found", flush=True); continue
    T = [[next(2 * c + b for c in range(K) for b in (0, 1) if S.Value(x[j, v, c, b])) for v in range(n)] for j in L]
    k = check(L, T); sizes[k] = sizes.get(k, 0) + 1; out.append([L, T])
json.dump(out, open(f"small_tables_{n}.json", "w"), separators=(",", ":"))
print(n, "sets", len(R), "tables", len(out), "missing", bad, "sizes", sizes, round(time.time() - t0, 1), "s", flush=True)
