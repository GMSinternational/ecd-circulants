"""For small odd m and connected L with |L| = 2s: is there, for every d, a colouring of C_m(L) with
2s ordinary classes and a last class that avoids both 0 and d?  (numerical test, not a proof)

usage: python avoid_two.py s m_min m_max [seconds per instance]
"""
import sys
from itertools import combinations
from math import gcd
from ortools.sat.python import cp_model


def solve(m, L, d, limit):
    s2 = len(L)
    K = s2 + 1
    M = cp_model.CpModel()
    x = {(j, v, c, b): M.NewBoolVar("") for j in L for v in range(m) for c in range(K) for b in (0, 1)}
    for j in L:
        for v in range(m):
            M.AddExactlyOne(x[j, v, c, b] for c in range(K) for b in (0, 1))
    for v in range(m):
        for c in range(K):
            e = []
            for b in (0, 1):
                e.append([x[j, u, c, b] for j in L for u in (v, (v - j) % m)])
                M.AddAtMostOne(e[b])
            M.Add(sum(e[0]) == sum(e[1]))
    for v in (0, d):
        for j in L:
            for u in (v, (v - j) % m):
                for b in (0, 1):
                    M.Add(x[j, u, s2, b] == 0)
    S = cp_model.CpSolver()
    S.parameters.num_workers = 2
    S.parameters.max_time_in_seconds = limit
    r = S.Solve(M)
    if r in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        # independent check
        for v in range(m):
            lab = [next((c, b) for c in range(K) for b in (0, 1) if S.Value(x[j, u, c, b]))
                   for j in L for u in (v, (v - j) % m)]
            assert len(set(lab)) == 2 * s2
            assert all((c, 1 - b) in lab for c, b in lab)
            assert v not in (0, d) or all(c != s2 for c, b in lab)
        return "yes"
    return "no" if r == cp_model.INFEASIBLE else "unknown"


def main():
    s, lo, hi = map(int, sys.argv[1:4])
    limit = float(sys.argv[4]) if len(sys.argv) > 4 else 20
    for m in range(lo, hi + 1, 2):
        h = (m - 1) // 2
        units = [u for u in range(1, m) if gcd(u, m) == 1]
        f = lambda z: min(z % m, -z % m)
        seen, res = set(), {"yes": 0, "no": 0, "unknown": 0}
        for L in combinations(range(1, h + 1), 2 * s):
            if gcd(m, *L) != 1:
                continue
            for d in range(1, h + 1):
                key = min((tuple(sorted(f(u * j) for j in L)), f(u * d)) for u in units)
                if key in seen:
                    continue
                seen.add(key)
                r = solve(m, key[0], key[1], limit)
                res[r] += 1
                if r != "yes":
                    print("  ", r, m, key, flush=True)
        print(f"s={s} m={m} cases={len(seen)} {res}", flush=True)


main()
