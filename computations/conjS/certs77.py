"""r = 2 (2026-12-19): certificates (as in twopair_cert.py) for representatives of the isomorphism
classes (unit multiples) of the n = 77 jump sets left after known results and Theorem 6; tries the
three pairings in turn.  Writes Lean to stdout.  usage: python certs77.py"""
from ortools.sat.python import cp_model
from twopair_sat import pair_vars

n = 77
REPS = [(1, 7, 14, 28), (1, 7, 14, 35), (1, 7, 21, 28), (1, 7, 21, 35), (1, 7, 28, 35),
        (1, 14, 21, 28), (1, 14, 21, 35), (1, 14, 28, 35), (1, 21, 28, 35),
        (7, 11, 14, 21), (7, 11, 14, 28), (7, 11, 22, 33)]


def solve(P, Q):
    m = cp_model.CpModel()
    EA, tA = pair_vars(m, n, *P)
    EB, tB = pair_vars(m, n, *Q)
    for v in range(n):
        m.Add(tA[v] + tB[v] <= 1)
    s = cp_model.CpSolver()
    s.parameters.max_time_in_seconds = 120
    s.parameters.num_workers = 8
    if s.StatusName(s.Solve(m)) not in ('OPTIMAL', 'FEASIBLE'):
        return None
    col = {}
    for E, JJ, off in ((EA, P, 0), (EB, Q, 4)):
        for v in range(n):
            for j in JJ:
                k = next(k for k in range(6) if s.Value(E[v, j][k]))
                col[v, j] = k + off if k < 4 else k + 4
    return col


for J in REPS:
    a, b, c, d = J
    for P, Q in (((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c))):
        col = solve(P, Q)
        if col:
            break
    assert col, J
    for v in range(n):
        cs = [col[v, j] for j in J] + [col[(v - j) % n, j] for j in J]
        assert len(set(cs)) == len(cs) and all((2 * i in cs) == (2 * i + 1 in cs) for i in range(5)), (J, v)
    rows = [sum(col[v, j] << (4 * v) for v in range(n)) for j in J]
    Js = ', '.join(map(str, J))
    name = 'ecdIndexEq_C77_' + '_'.join(map(str, J))
    print(f"/-- pairs {P}, {Q} -/\ntheorem {name} : EcdIndexEq (C {n} [{Js}].toFinset) 5 :=\n"
          f"  ecdIndexEq_of_certOK {n} [{Js}]\n    [{', '.join(map(str, rows))}]\n    (by decide +kernel)\n",
          flush=True)
