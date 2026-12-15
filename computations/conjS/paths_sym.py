"""For each family, print the joining paths (as vertex offsets in terms of c) for sample cases."""
import itertools, math
from local import colours
from bits import FAM, rule
def path(n, c, A, B, u, w, k):
    nb = lambda v: [((v + 1) % n, 'a', v)] * (A(v) == k) + [((v - 1) % n, 'a', (v - 1) % n)] * (A(v - 1) == k) + \
                   [((v + c) % n, 'b', v)] * (B(v) == k) + [((v - c) % n, 'b', (v - c) % n)] * (B(v - c) == k)
    fr = [(u, [])]
    for _ in range(3):
        nf = []
        for x, P in fr:
            for y, kind, e in nb(x):
                if y == w: return P + [(kind, e)]
                nf.append((y, P + [(kind, e)]))
        fr = nf
def sym(v, n, c):
    for i in range(-3, 4):
        for j in range(-3, 4):
            if (i + j * c - v) % n == 0: return f'{i}{j:+d}c'
seen = set()
for n in range(15, 80, 2):
    for c in range(2, n - 1, 2):
        if math.gcd(c, n) != 1 or pow(c, -1, n) % 2 == 0: continue
        t = pow(c, -1, n); f = rule(n, c, t); u, d = FAM[f][0](c), FAM[f][1](c); w = (u + d) % n; u %= n
        bits = {'A': (0, 1, 1, 1), 'C': (0, 1, 0, 1), 'H': (0, 0, 1, 0), 'E': (0, 0, 1, 0)}[f]
        A, B = colours(n, c, {u, w}, bits)
        out = []
        for k in (0, 1):
            P = path(n, c, A, B, u, w, k)
            out.append(' '.join(f'{kd}@{sym(e, n, c)}' for kd, e in P))
        key = (f, c == 2, 2 * t < n, tuple(out))
        if key not in seen: seen.add(key); print(f, 'c=2' if c == 2 else '', n, c, t, 'u', sym(u, n, c), 'w', sym(w, n, c), '|', out[0], '|', out[1])
