"""Local sufficient condition for the diagonal two-straight colouring of C_n(1,c).
T = {u, w}, w = u+c+d (d = +-1). Colours as in twostraight.py. Valid if
 (i) degree conditions at every vertex (reduces to parities), and
 (ii) in each class 0/1, u and w are joined by the 2-edge path through a corner of the small square
      (then mark = kind XOR on-path certifies every cycle even)."""
import itertools, math
from twostraight import paths, colour_path, check

def colours(n, c, T, bits):
    t = pow(c, -1, n)
    Pa = paths(n, 1, [0, c % n]); Pb = paths(n, c, [0, t])
    if any(len(P) == 0 for P in Pa + Pb): return None
    ca, cb = {}, {}
    for P, x in zip(Pa, bits[:2]): ca.update(colour_path(n, 1, P, x, T))
    for P, x in zip(Pb, bits[2:]): cb.update(colour_path(n, c, P, x, T))
    A = lambda v: ca.get(v % n, 2)          # a-edge v -> v+1
    B = lambda v: cb.get((v * t) % n, 2)    # b-edge v -> v+c
    return A, B

def degree_ok(n, c, A, B, Q):
    for v in range(n):
        cl = [A(v), A(v - 1), B(v), B(v - c)]
        for k in (0, 1, 2):
            if cl.count(k) not in (0, 2): return False
        if (v in Q) != (cl.count(2) == 2): return False
    return True

def local_ok(n, c, u, d, bits):
    u %= n; w = (u + c + d) % n
    Q = {0, 1, (1 + c) % n, c % n}; T = {u, w}
    if len(T) < 2 or T & Q: return False
    r = colours(n, c, T, bits)
    if r is None: return False
    A, B = r
    if not degree_ok(n, c, A, B, Q): return False
    if d == 1:   # corners u+1 (a then b), u+c (b then a)
        p1 = [A(u), B(u + 1)]; p2 = [B(u), A(u + c)]
    else:        # w = u+c-1, corners u-1 (a back then b), u+c (b then a back)
        p1 = [A(u - 1), B(u - 1)]; p2 = [B(u), A(u + c - 1)]
    return p1[0] == p1[1] and p2[0] == p2[1] and p1[0] != p2[0] and 2 not in p1 + p2

if __name__ == '__main__':
    import sys
    N = int(sys.argv[1]); sound = 0; extra = 0; tot = 0
    for n in range(11, N + 1, 2):
        for c in range(2, n - 1, 2):
            if math.gcd(c, n) != 1 or pow(c, -1, n) % 2 == 0: continue
            for u in range(n):
                for d in (1, -1):
                    for b in itertools.product((0, 1), repeat=4):
                        L = local_ok(n, c, u, d, b)
                        if L:
                            tot += 1
                            T = {u, (u + c + d) % n}
                            if not check(n, c, T, b): sound += 1; print('UNSOUND', n, c, u, d, b)
    print('local cases', tot, 'unsound', sound)
