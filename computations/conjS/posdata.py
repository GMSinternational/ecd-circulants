"""Mirror of Straight.lean (clsS, Quad4) on positions; checks the per-family position tables."""
import math, itertools
def cnt2(p, q, lo, i): return (lo <= p <= i) + (lo <= q <= i)
def clsS(s, p, q, x1, x2, i):
    if i == 0 or i == s: return 2
    if i < s: return (x1 + (i - 1) + cnt2(p, q, 2, i)) % 2
    return (x2 + (i - s - 1) + cnt2(p, q, s + 2, i)) % 2
def quad4(e):
    for k in range(4):
        if not any(k2 != k and e[k2][0] == e[k][0] for k2 in range(4)): return False
    for k in range(4):
        for k2 in range(4):
            if k != k2 and e[k][0] == e[k2][0] and e[k][1] == e[k2][1]: return False
    return True
prev = lambda n, i: n - 1 if i == 0 else i - 1
def check_family(n, s, t, p, q, pp, qq, x1, x2, y1, y2, EA, EB, L):
    errs = []
    for i, j in L:
        if not (0 <= i < n and 0 <= j < n and (i - j * s) % n == 0): errs.append(('L', i, j)); continue
        e = [(clsS(s, p, q, x1, x2, i), i in EA), (clsS(s, p, q, x1, x2, prev(n, i)), prev(n, i) in EA),
             (clsS(t, pp, qq, y1, y2, j), not (j in EB)), (clsS(t, pp, qq, y1, y2, prev(n, j)), not (prev(n, j) in EB))]
        if not quad4(e): errs.append(('Q', i, j, e))
        if any(x[0] == 2 for x in e) and i not in (0, 1, s, s + 1): errs.append(('S', i, j))
    LA = {i for i, j in L}; LB = {j for i, j in L}
    for k in range(n):
        fa = k in (0, 1, s, s + 1, p, q) or k in EA or (k - 1 if k else 0) in EA
        fb = k in (0, 1, t, t + 1, pp, qq) or k in EB or (k - 1 if k else 0) in EB
        if fa and k not in LA: errs.append(('A', k))
        if fb and k not in LB: errs.append(('B', k))
    return errs
def famH(n, s, t):
    sq = [(0, 0), (1, t), (s, 1), (s + 1, t + 1)]
    L = sq + [(2, 2 * t), (s + 2, 2 * t + 1), (3, 3 * t - n), (s + 3, 3 * t - n + 1)]
    return dict(p=2, q=s + 2, pp=2 * t, qq=2 * t + 1, x1=0, x2=0, y1=1, y2=0, EA={2, s + 2}, EB={3 * t - n, 2 * t}, L=L)
if __name__ == '__main__':
    bad = 0; tot = 0
    for n in range(7, 302, 2):
        for s in range(2, n, 2):
            if math.gcd(s, n) != 1: continue
            t = pow(s, -1, n)
            if t % 2 == 0: continue
            if 2 * s > n and 2 * t < n < 3 * t:
                tot += 1; e = check_family(n, s, t, **famH(n, s, t))
                if e: bad += 1; print(n, s, t, e[:3])
    print('H tot', tot, 'bad', bad)
