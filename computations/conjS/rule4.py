import math, itertools, sys
from twostraight import check
for arg in sys.argv[1:]:
    n, c = map(int, arg.split(','))
    t = pow(c, -1, n); Q = {0, 1, (1 + c) % n, c}
    for d in (c + 1, c - 1):
        us = []
        for u in range(n):
            T = {u, (u + d) % n}
            if len(T) < 2 or T & Q: continue
            bs = [b for b in itertools.product((0, 1), repeat=4) if check(n, c, T, b)]
            if bs: us.append((u, (u * t) % n, bs[0]))
        print(n, c, 't', t, 'd', d - c, [(u, j) for u, j, b in us])
