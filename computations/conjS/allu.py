import math, itertools, sys
from local import local_ok
N = int(sys.argv[1]); none = []; tot = 0
for n in range(11, N + 1, 2):
    for c in range(2, n - 1, 2):
        if math.gcd(c, n) != 1: continue
        t = pow(c, -1, n)
        if t % 2 == 0: continue
        tot += 1
        g = [(u, d) for u in range(n) for d in (1, -1) if any(local_ok(n, c, u, d, b) for b in itertools.product((0, 1), repeat=4))]
        if not g: none.append((n, c, t))
        elif n <= 21: print(n, c, t, g)
print('tot', tot, 'none', len(none), none)
