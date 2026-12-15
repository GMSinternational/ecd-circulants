import math, itertools, sys, collections
from local import local_ok
N = int(sys.argv[1])
names = lambda c, t, n: {'2': 2, 'c-2': c - 2, '-2c': -2 * c, '1+2c': 1 + 2 * c, '3': 3, 'c-3': c - 3, '-2': -2,
    '2c': 2 * c, '1-2c': 1 - 2 * c, '-1-c': -1 - c, '2+c': 2 + c, '-c-2': -c - 2}
cnt = collections.Counter(); none = []; rows = []
for n in range(11, N + 1, 2):
    for c in range(2, n - 1, 2):
        if math.gcd(c, n) != 1: continue
        t = pow(c, -1, n)
        if t % 2 == 0: continue
        good = set()
        for nm, u in names(c, t, n).items():
            for d in (1, -1):
                if any(local_ok(n, c, u, d, b) for b in itertools.product((0, 1), repeat=4)): good.add((nm, d))
        rows.append((n, c, t, good))
        for g in good: cnt[g] += 1
        if not good: none.append((n, c, t))
print('tot', len(rows), 'none', len(none), none[:20])
for g, k in cnt.most_common(24): print(g, k)
import pickle; pickle.dump(rows, open('cover_%d.pkl' % N, 'wb'))
