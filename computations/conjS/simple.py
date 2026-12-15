import math, itertools, sys, collections
from twostraight import check
NMIN, NMAX = int(sys.argv[1]), int(sys.argv[2])
cnt = collections.Counter(); tot = 0; bad = []
for n in range(NMIN, NMAX + 1, 2):
    for c in range(2, n - 1, 2):
        if math.gcd(c, n) != 1: continue
        t = pow(c, -1, n)
        if t % 2 == 0: continue
        tot += 1; Q = {0, 1, (1 + c) % n, c}
        names = {'2': 2, '3': 3, 'c-2': c - 2, 'c-1': c - 1, 'c+2': c + 2, 'c+3': c + 3, '-1': -1, '-2': -2, '-3': -3,
                 '2c': 2 * c, '3c': 3 * c, '1+2c': 1 + 2 * c, '-c': -c, '-2c': -2 * c, '1-c': 1 - c, '1-2c': 1 - 2 * c}
        good = set()
        for nm, u in names.items():
            for d in (1, -1):
                T = {u % n, (u + c + d) % n}
                if len(T) == 2 and not T & Q and any(check(n, c, T, b) for b in itertools.product((0, 1), repeat=4)):
                    good.add((nm, d))
        for g in good: cnt[g] += 1
        if not good: bad.append((n, c, t))
print('tot', tot, 'none', bad[:20])
for g, k in cnt.most_common(12): print(g, k)
