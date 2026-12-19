"""r = 2 (2026-12-19): n = 77.  The connected jump sets J (|J| = 4, J in {1..38}) with a jump not
coprime to 77, not covered by the known results (thm1, vexpaer with the swap) nor by Theorems 5, 6,
fall into 14 classes under multiplication by units (and j -> 77 - j); check that each class has a
representative proved in Lean (Instances/LiftExample, Cert77Example, Cert77Classes)."""
from math import gcd
from itertools import combinations
from known_r2 import vex, thm1
from thm5count import pairings
from thm6count import t6pair

n, h = 77, 38
PROVED = {(1, 7, 14, 21), (1, 11, 22, 33), (1, 7, 14, 28), (1, 7, 14, 35), (1, 7, 21, 28),
          (1, 7, 21, 35), (1, 7, 28, 35), (1, 14, 21, 28), (1, 14, 21, 35), (1, 14, 28, 35),
          (1, 21, 28, 35), (7, 11, 14, 21), (7, 11, 14, 28), (7, 11, 22, 33)}


def orbit(J):
    return {tuple(sorted(min(u * j % n, n - u * j % n) for j in J)) for u in range(1, n) if gcd(u, n) == 1}


left = []
for J in combinations(range(1, h + 1), 4):
    g = n
    for j in J:
        g = gcd(g, j)
    if g != 1 or all(gcd(n, j) == 1 for j in J) or thm1(n, J) or vex(n, J, True):
        continue
    if any(all(t6pair(n, p, q) for p, q in P) for P in pairings(J)):
        continue
    left.append(J)
bad = [J for J in left if not (orbit(J) & PROVED)]
print("left", len(left), "not covered by a proved representative", len(bad), bad[:5])
