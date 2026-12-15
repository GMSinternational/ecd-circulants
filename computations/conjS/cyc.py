import sys
from local import colours
def cycles(n, c, T, bits):
    A, B = colours(n, c, T, bits)
    out = {}
    for k in (0, 1):
        E = [(v, (v + 1) % n, 'a') for v in range(n) if A(v) == k] + [(v, (v + c) % n, 'b') for v in range(n) if B(v) == k]
        nb = {}
        for x, y, s in E: nb.setdefault(x, []).append((y, s, '+')); nb.setdefault(y, []).append((x, s, '-'))
        seen = set(); cs = []
        for v0 in sorted(nb):
            if v0 in seen: continue
            cyc = [v0]; prev = None; cur = v0; seen.add(v0); steps = []
            while True:
                opts = [e for e in nb[cur] if e[0] != prev] or nb[cur]
                nx = opts[0]; steps.append(nx[1] + nx[2]); prev, cur = cur, nx[0]
                if cur == v0: break
                cyc.append(cur); seen.add(cur)
            cs.append(list(zip(cyc, steps)))
        out[k] = cs
    return out
if __name__ == '__main__':
    n, c, u, w = map(int, sys.argv[1:5]); bits = tuple(map(int, sys.argv[5]))
    for k, cs in cycles(n, c, {u, w}, bits).items():
        for cy in cs: print(k, len(cy), ' '.join(f'{v}{s}' for v, s in cy))
