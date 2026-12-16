"""Direct CP-SAT: does C_n(a,b) have a 3-ecd (local condition with marks) whose class 2 is exactly
the square {0, a, a+b, b}?  usage: python sqsat.py n a b [n a b ...]"""
import sys
from ortools.sat.python import cp_model


def solve(n, a, b, T=60):
    m = cp_model.CpModel()
    E = {}
    for v in range(n):
        for j in (a, b):
            E[v, j] = [m.NewBoolVar('') for _ in range(6)]
            m.AddExactlyOne(E[v, j])
    sq = {frozenset(p) for p in ((0, a), (a, (a + b) % n), (b, (a + b) % n), (0, b))}
    for v in range(n):
        inc = [E[v, a], E[v, b], E[(v - a) % n, a], E[(v - b) % n, b]]
        for c in range(6):
            m.Add(sum(e[c] for e in inc) <= 1)
        for i in range(3):
            m.Add(sum(e[2 * i] for e in inc) == sum(e[2 * i + 1] for e in inc))
        for j in (a, b):
            if frozenset((v, (v + j) % n)) in sq:
                m.AddBoolOr([E[v, j][4], E[v, j][5]])
            else:
                m.Add(E[v, j][4] == 0)
                m.Add(E[v, j][5] == 0)
    s = cp_model.CpSolver()
    s.parameters.max_time_in_seconds = T
    s.parameters.num_workers = 8
    return s.StatusName(s.Solve(m))


args = [int(x) for x in sys.argv[1:]]
for i in range(0, len(args), 3):
    n, a, b = args[i:i + 3]
    print(n, a, b, solve(n, a, b), flush=True)
