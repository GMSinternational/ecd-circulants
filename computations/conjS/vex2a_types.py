"""Type-level form of vexpaer's Case 2a (for the Lean port, cf. ThreeSquare.lean):
column types X: 0 (x=0), 1 (odd, 1..d-3), 2 (even, 2..d-3), 3 (x=d-2), 4 (x=d-1);
row types Y: 0 (y=0), 1 (y=1), 2 (even, 2..L-4), 3 (odd, 3..L-4), 5 (L-3), 6 (L-2), 7 (L-1).
Column 0 uses r = y - c instead of y (its incoming horizontal edge comes from (d-1, r)).
Checks (1) the type tables reproduce vex2a_check.H/V, (2) the local condition for every
consistent (column, previous column) x (row, previous row) type pair."""
from vex2a_check import H as H0, V as V0

def HT(X, Y):
    if X == 0: return 0
    if X == 1: return {0: 2, 1: 3}.get(Y, 1)
    if X == 2: return 0
    if X == 3: return {0: 1, 5: 5, 6: 5, 7: 3}.get(Y, 2)
    return {5: 4, 6: 1, 7: 5}.get(Y, 3)

def par(Y):  # parity of y for a row type
    return {0: 0, 1: 1, 2: 0, 3: 1, 5: 0, 6: 1, 7: 0}[Y]

def VT(X, Y):  # for X = 0, Y is the type of r
    if X == 0: return {5: 5, 6: 4, 7: 1}.get(Y, 2 if par(Y) == 0 else 1)
    if X == 1: return 1 if Y == 0 else 2 + (1 - par(Y))   # 2 + (y-1)%2
    if X == 2: return 1 if Y == 0 else 2 + (1 - par(Y))   # 2 + (L-y)%2, L odd
    if X == 3: return {5: 4, 7: 2}.get(Y, 3 if par(Y) == 0 else 1)
    return {6: 4, 7: 2}.get(Y, par(Y))

def xt(d, x):
    if x == d - 1: return 4
    if x == d - 2: return 3
    if x == 0: return 0
    return 1 if x % 2 else 2

def yt(L, y):
    if y == L - 1: return 7
    if y == L - 2: return 6
    if y == L - 3: return 5
    if y <= 1: return y
    return 2 if y % 2 == 0 else 3

# (1) tables agree
for d in range(3, 30, 2):
    for L in range(5, 30, 2):
        for c in range(L):
            for x in range(d):
                for y in range(L):
                    assert HT(xt(d, x), yt(L, y)) == H0(d, L, c, x, y)
                    Yv = yt(L, (y - c) % L) if x == 0 else yt(L, y)
                    assert VT(xt(d, x), Yv) == V0(d, L, c, x, y), (d, L, c, x, y)
# (2) local condition on type pairs
def ok(cs):
    for i in range(3):
        k = [z for z in cs if z // 2 == i]
        if len(k) not in (0, 2) or (len(k) == 2 and k[0] == k[1]): return False
    return True
YP = [(0, 7), (1, 0), (2, 1), (2, 3), (3, 2), (5, 3), (5, 1), (6, 5), (7, 6)]
XP = [(1, 0), (2, 1), (1, 2), (3, 2), (3, 0), (4, 3)]
bad = []
for Y, Yp in YP:
    for X, Xp in XP:
        cs = [HT(X, Y), HT(Xp, Y), VT(X, Y), VT(X, Yp)]
        if not ok(cs): bad.append((X, Xp, Y, Yp, cs))
    # column 0 (types in r): incoming horizontal from column d-1 at row r
    cs = [HT(0, Y), HT(4, Y), VT(0, Y), VT(0, Yp)]
    if not ok(cs): bad.append((0, 4, Y, Yp, cs))
print('type-level failures:', bad)
# class-2 half-edges: which (column type, row type) carry class 2
print('class-2 at', sorted({(X, Y) for X in range(5) for Y in (0,1,2,3,5,6,7) for z in (HT(X, Y), VT(X, Y)) if z >= 4}))
