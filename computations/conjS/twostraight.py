"""Conjecture S, invertible case C_n(1,c): search T19-style colourings with a set T of 'straight' vertices.
Classes 0/1 on non-square edges; a-edges alternate along a-paths except at straight vertices (same class), same for b.
Prints all (T, start bits) giving a valid 3-ecd with third class the square {0,1,1+c,c}."""
import sys, itertools, math

def paths(n, step, cuts):
    # cycle v_i = i*step, edge i: v_i -> v_{i+1}; cut edges in cuts; return list of paths (list of edge indices in order)
    cs = sorted(cuts); res = []
    for k in range(len(cs)):
        lo, hi = cs[k] + 1, (cs[(k + 1) % len(cs)] if k + 1 < len(cs) else cs[0] + n)
        res.append([i % n for i in range(lo, hi)])
    return res

def colour_path(n, step, P, start, T):
    col = {}; c = start
    for k, i in enumerate(P):
        if k > 0:
            v = (i * step) % n  # vertex between edge i-1 and edge i
            if v not in T: c ^= 1
        col[i] = c
    return col

def check(n, c, T, bits):
    a, b = 1, c
    s = c % n; t = pow(c, -1, n)
    Pa = paths(n, a, [0, s]); Pb = paths(n, b, [0, t])
    if any(len(P) == 0 for P in Pa + Pb): return None
    ca, cb = {}, {}
    for P, x in zip(Pa, bits[:2]): ca.update(colour_path(n, a, P, x, T))
    for P, x in zip(Pb, bits[2:]): cb.update(colour_path(n, b, P, x, T))
    # edge colour: ('a',v) edge v->v+1 class ca[pos], pos=v ; ('b',v) edge v->v+c, pos = v*t
    def cls(kind, v):
        if kind == 'a': return ca.get(v % n, 2)
        return cb.get((v * t) % n, 2)
    Q = {0, 1, (1 + c) % n, c % n}
    adj = {}
    for v in range(n):
        inc = [('a', v), ('a', (v - 1) % n), ('b', v), ('b', (v - c) % n)]
        cl = [cls(*e) for e in inc]
        for k in (0, 1, 2):
            if cl.count(k) not in (0, 2): return None
        if (v in Q) != (cl.count(2) == 2): return None
    # even cycles in classes 0,1,2
    edges = [('a', v) for v in range(n)] + [('b', v) for v in range(n)]
    ends = lambda e: (e[1], (e[1] + (1 if e[0] == 'a' else c)) % n)
    for k in (0, 1, 2):
        E = [e for e in edges if cls(*e) == k]
        nb = {}
        for e in E:
            u, w = ends(e); nb.setdefault(u, []).append(w); nb.setdefault(w, []).append(u)
        seen = set()
        for v0 in nb:
            if v0 in seen: continue
            L = 0; prev, cur = None, v0
            while True:
                seen.add(cur); nx = nb[cur][0] if nb[cur][0] != prev or len(nb[cur]) == 1 else nb[cur][1]
                if nb[cur][0] == nb[cur][1] == prev: nx = prev
                prev, cur = cur, nx; L += 1
                if cur == v0: break
            if L % 2: return None
    return True

def run(n, c, maxT=2):
    sols = []
    Q = {0, 1, (1 + c) % n, c % n}
    cand = [v for v in range(n) if v not in Q]
    for k in range(maxT + 1):
        for T in itertools.combinations(cand, k):
            for bits in itertools.product((0, 1), repeat=4):
                if check(n, c, set(T), bits): sols.append((T, bits))
        if sols: return k, sols
    return None, []

if __name__ == '__main__':
    for arg in sys.argv[1:]:
        n, c = map(int, arg.split(','))
        s, t = c, pow(c, -1, n)
        k, sols = run(n, c)
        print(n, c, 's', s, 't', t, 'k', k, 'nsol', len(sols), sols[:6], flush=True)
