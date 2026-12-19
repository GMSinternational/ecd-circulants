"""r = 2 (2026-12-19): for J = (p, q) + g (a', b') with pair A = (p, q) coloured by the twisted torus
(p * ttColouring(d, L, w)), list the class-2 positions T_i in each copy mod g and ask CP-SAT for a
3-ecd of C_m(a', b') whose class 2 avoids T_i (copies may use different colourings: Lift.lean).
usage: python copyavoid_sat.py n p q a b  (B = (a, b) disconnected)"""
import sys
from math import gcd
from ortools.sat.python import cp_model
from liftexact import tt_vertices


def avoid(m, a, b, T, Tm=30):
    mo = cp_model.CpModel()
    E = {}
    for v in range(m):
        for j in (a, b):
            E[v, j] = [mo.NewBoolVar('') for _ in range(6)]
            mo.AddExactlyOne(E[v, j])
    for v in range(m):
        inc = [E[v, a], E[v, b], E[(v - a) % m, a], E[(v - b) % m, b]]
        for c in range(6):
            mo.Add(sum(e[c] for e in inc) <= 1)
        for i in range(3):
            mo.Add(sum(e[2 * i] for e in inc) == sum(e[2 * i + 1] for e in inc))
        if v in T:
            for e in inc:
                mo.Add(e[4] == 0)
    s = cp_model.CpSolver()
    s.parameters.max_time_in_seconds = Tm
    st = s.StatusName(s.Solve(mo))
    if st in ('OPTIMAL', 'FEASIBLE'):
        H = {(v, j): next(c for c in range(6) if s.Value(E[v, j][c])) for v in range(m) for j in (a, b)}
        return st, H
    return st, None


if __name__ == "__main__":
    n, p, q, A, B = map(int, sys.argv[1:6])
    g = gcd(n, gcd(A, B)); m = n // g; a1, b1 = A // g, B // g
    for a, b in ((p, q), (q, p)):
        if gcd(a, n) != 1:
            continue
        for d in range(3, n + 1, 2):
            if n % d or n // d < 5:
                continue
            L = n // d
            for w in range(1, L + 1):
                if gcd(w, L) == 1 and (a * d * w - b) % n == 0:
                    S0 = {a * v % n for v in tt_vertices(d, L, w)}
                    T = [frozenset(v // g % m for v in S0 if v % g == i) for i in range(g)]
                    res = {Ti: avoid(m, a1, b1, Ti)[0] for Ti in set(T)}
                    print(n, (a, b), "d L w", d, L, w, "copies", g, "x C", m, (a1, b1),
                          {tuple(sorted(k)): v for k, v in res.items()}, flush=True)
