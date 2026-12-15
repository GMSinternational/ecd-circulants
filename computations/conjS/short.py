"""T = {u, u+delta}; valid if degree conditions hold and in each class 0/1 the two straight
vertices are joined by a path of length <= L inside that class (then mark = kind XOR on-path)."""
import itertools, math, sys, collections
from local import colours, degree_ok

def dist_ok(n, c, A, B, u, w, k, L):
    nb = lambda v: [(v + 1) % n] * (A(v) == k) + [(v - 1) % n] * (A(v - 1) == k) + [(v + c) % n] * (B(v) == k) + [(v - c) % n] * (B(v - c) == k)
    fr = {u}; seen = {u}
    for _ in range(L):
        fr = {y for x in fr for y in nb(x)} - seen; seen |= fr
        if w in fr: return True
    return False

def short_ok(n, c, u, delta, L, bits):
    u %= n; w = (u + delta) % n
    Q = {0, 1, (1 + c) % n, c % n}; T = {u, w}
    if len(T) < 2 or T & Q: return False
    r = colours(n, c, T, bits)
    if r is None: return False
    A, B = r
    if not degree_ok(n, c, A, B, Q): return False
    return dist_ok(n, c, A, B, u, w, 0, L) and dist_ok(n, c, A, B, u, w, 1, L)

def deltas(c):
    D = {}
    for i in range(-2, 3):
        for j in range(-2, 3):
            if (i, j) != (0, 0): D[(i, j)] = i + j * c
    return D

if __name__ == '__main__':
    N, L = int(sys.argv[1]), int(sys.argv[2]); none = []; tot = 0; cnt = collections.Counter()
    for n in range(11, N + 1, 2):
        for c in range(2, n - 1, 2):
            if math.gcd(c, n) != 1 or pow(c, -1, n) % 2 == 0: continue
            tot += 1; good = set()
            for key, dl in deltas(c).items():
                for u in range(n):
                    if any(short_ok(n, c, u, dl, L, b) for b in itertools.product((0, 1), repeat=4)): good.add(key)
            for g in good: cnt[g] += 1
            if not good: none.append((n, c, pow(c, -1, n)))
    print('tot', tot, 'none', none); print(cnt.most_common())
