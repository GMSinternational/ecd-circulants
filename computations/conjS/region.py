import itertools, math, sys
from short import short_ok
N = int(sys.argv[1])
for n in range(11, N + 1, 2):
    for c in range(2, n - 1, 2):
        if math.gcd(c, n) != 1: continue
        t = pow(c, -1, n)
        if t % 2 == 0 or not (2 * c > n and 2 * t < n < 3 * t): continue
        out = []
        for dn, dl in (('+1', 1), ('+c', c), ('+c+1', c + 1), ('+c-1', c - 1)):
            for u in range(n):
                if any(short_ok(n, c, u, dl, 3, b) for b in itertools.product((0, 1), repeat=4)):
                    out.append((dn, u, u * t % n))
        print(n, c, t, out)
