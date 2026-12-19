"""r = 2 (2026-12-19): direct CP-SAT for C_n(J), J = two pairs A, B: 3-ecd of each pair (local
condition with marks, as in sqsat.py) with the class-2 vertex sets of A and B disjoint, which by
ecdIndexEq_merge gives ecd index 5.  Both colourings are free (not lifted, not translated).
usage: python twopair_sat.py n a b c d [T]"""
import sys
from ortools.sat.python import cp_model


def pair_vars(m, n, a, b):
    E = {}
    for v in range(n):
        for j in (a, b):
            E[v, j] = [m.NewBoolVar('') for _ in range(6)]
            m.AddExactlyOne(E[v, j])
    two = []
    for v in range(n):
        inc = [E[v, a], E[v, b], E[(v - a) % n, a], E[(v - b) % n, b]]
        for c in range(6):
            m.Add(sum(e[c] for e in inc) <= 1)
        for i in range(3):
            m.Add(sum(e[2 * i] for e in inc) == sum(e[2 * i + 1] for e in inc))
        t = m.NewBoolVar('')
        m.Add(sum(e[4] for e in inc) >= 1).OnlyEnforceIf(t)
        m.Add(sum(e[4] for e in inc) == 0).OnlyEnforceIf(t.Not())
        two.append(t)
    return E, two


def solve(n, P, Q, T=60):
    m = cp_model.CpModel()
    EA, tA = pair_vars(m, n, *P)
    EB, tB = pair_vars(m, n, *Q)
    for v in range(n):
        m.Add(tA[v] + tB[v] <= 1)
    s = cp_model.CpSolver()
    s.parameters.max_time_in_seconds = T
    s.parameters.num_workers = 8
    st = s.StatusName(s.Solve(m))
    if st in ('OPTIMAL', 'FEASIBLE'):
        return st, sum(s.Value(t) for t in tA), sum(s.Value(t) for t in tB)
    return st,


if __name__ == "__main__":
    n, a, b, c, d = map(int, sys.argv[1:6])
    T = float(sys.argv[6]) if len(sys.argv) > 6 else 60
    for P, Q in (((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c))):
        print(n, P, Q, solve(n, P, Q, T), flush=True)
