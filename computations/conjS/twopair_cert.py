"""r = 2 (2026-12-19): solve twopair_sat's model for C_n(a, b, c, d) with pairs (a, b), (c, d) and
emit a certificate for EcdCirculants.ecdIndexEq_of_certOK (colours: pair A classes 0, 1 -> 0..3,
pair B classes 0, 1 -> 4..7, shared class 2 -> 8, 9; four bits per vertex).  The local condition is
re-checked here independently.  usage: python twopair_cert.py n a b c d name"""
import sys
from ortools.sat.python import cp_model
from twopair_sat import pair_vars

n, a, b, c, d = map(int, sys.argv[1:6])
name = sys.argv[6]
m = cp_model.CpModel()
EA, tA = pair_vars(m, n, a, b)
EB, tB = pair_vars(m, n, c, d)
for v in range(n):
    m.Add(tA[v] + tB[v] <= 1)
s = cp_model.CpSolver()
s.parameters.max_time_in_seconds = 120
s.parameters.num_workers = 8
assert s.StatusName(s.Solve(m)) in ('OPTIMAL', 'FEASIBLE')


def colour(E, v, j, off):
    k = next(k for k in range(6) if s.Value(E[v, j][k]))
    return k + off if k < 4 else k + 4


col = {}
for v in range(n):
    for j in (a, b):
        col[v, j] = colour(EA, v, j, 0)
    for j in (c, d):
        col[v, j] = colour(EB, v, j, 4)
J = [a, b, c, d]
# independent check: at every vertex each colour at most once and colours 2i, 2i+1 paired
for v in range(n):
    cs = [col[v, j] for j in J] + [col[(v - j) % n, j] for j in J]
    assert len(set(cs)) == len(cs), (v, cs)
    for i in range(5):
        assert (2 * i in cs) == (2 * i + 1 in cs), (v, cs)
rows = [sum(col[v, j] << (4 * v) for v in range(n)) for j in J]
Js = ', '.join(map(str, J))
print(f"theorem {name} : EcdIndexEq (C {n} [{Js}].toFinset) 5 :=\n  ecdIndexEq_of_certOK {n} [{Js}]\n"
      f"    [{', '.join(map(str, rows))}]\n    (by decide +kernel)")
