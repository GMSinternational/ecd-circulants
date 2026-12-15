import itertools, math, sys, collections, pickle
from short import short_ok
N = int(sys.argv[1])
def cands(n, c, t):
    base = {'2': 2, '3': 3, '-2': -2, '-3': -3, 'c-2': c - 2, 'c-3': c - 3, 'c+2': c + 2, 'c+3': c + 3,
            '2c': 2 * c, '-2c': -2 * c, '1+2c': 1 + 2 * c, '1-2c': 1 - 2 * c, '2-c': 2 - c, '-1-c': -1 - c,
            '-c-2': -c - 2, '3-c': 3 - c, '1+c+c': 1 + 2 * c}
    return base
rows = []; cnt = collections.Counter(); none = []
for n in range(11, N + 1, 2):
    for c in range(2, n - 1, 2):
        if math.gcd(c, n) != 1: continue
        t = pow(c, -1, n)
        if t % 2 == 0: continue
        good = set()
        for nm, u in cands(n, c, t).items():
            for dn, dl in (('+1', 1), ('-1', -1), ('+c', c), ('-c', -c), ('+c+1', c + 1), ('+c-1', c - 1)):
                if any(short_ok(n, c, u, dl, 3, b) for b in itertools.product((0, 1), repeat=4)): good.add((nm, dn))
        rows.append((n, c, t, good)); cnt.update(good)
        if not good: none.append((n, c, t))
pickle.dump(rows, open('adj_%d.pkl' % N, 'wb'))
print('tot', len(rows), 'none', none)
for g, k in cnt.most_common(30): print(g, k)
