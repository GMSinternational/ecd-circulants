"""Ladder version: T = {u, w}, w = u + k(c+d). Class-alpha path: staircase starting with an a-edge,
class-beta path: staircase starting with a b-edge; both of length 2k along the strip of k small squares."""
import itertools, math, sys, collections
from local import colours, degree_ok

def ladder_ok(n, c, u, d, k, bits):
    u %= n; w = (u + k * (c + d)) % n
    Q = {0, 1, (1 + c) % n, c % n}; T = {u, w}
    if len(T) < 2 or T & Q: return False
    r = colours(n, c, T, bits)
    if r is None: return False
    A, B = r
    if not degree_ok(n, c, A, B, Q): return False
    ae = (lambda x: A(x)) if d == 1 else (lambda x: A(x - 1))   # a-step from x in direction d
    p1, p2, x, y = [], [], u, u
    for i in range(k):
        p1 += [ae(x), B(x + d)]; x = (x + d + c) % n
        p2 += [B(y), ae(y + c)]; y = (y + c + d) % n
    inner = {(u + i * (c + d) + d) % n for i in range(k)} | {(u + i * (c + d) + c) % n for i in range(k)} | {(u + i * (c + d)) % n for i in range(1, k)}
    if inner & (T | Q): return False
    return len(set(p1)) == 1 and len(set(p2)) == 1 and p1[0] != p2[0]

if __name__ == '__main__':
    N, K = int(sys.argv[1]), int(sys.argv[2]); none = []; tot = 0; mink = collections.Counter()
    for n in range(11, N + 1, 2):
        for c in range(2, n - 1, 2):
            if math.gcd(c, n) != 1 or pow(c, -1, n) % 2 == 0: continue
            tot += 1; found = None
            for k in range(1, K + 1):
                g = [(u, d) for u in range(n) for d in (1, -1) if any(ladder_ok(n, c, u, d, k, b) for b in itertools.product((0, 1), repeat=4))]
                if g: found = (k, g[:4]); break
            if not found: none.append((n, c, pow(c, -1, n)))
            else: mink[found[0]] += 1
            if found and found[0] > 1 and n <= 33: print(n, c, pow(c, -1, n), found)
    print('tot', tot, 'mink', dict(mink), 'none', none)
