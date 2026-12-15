import math, itertools, sys
from twostraight import check
NMAX = int(sys.argv[1])
cases = [(n, c) for n in range(11, NMAX + 1, 2) for c in range(2, n - 1)
         if math.gcd(c, n) == 1 and c % 2 != pow(c, -1, n) % 2]
print('cases', len(cases))
rules = {}
for u0 in range(2, 5):
    for d in ('c', 'c+1', 'c-1', 'c+2', '1', '2', '-1', '-c', '1-c', '2*c', '2*c+1'):
        rules[(u0, d)] = lambda n, c, u0=u0, d=d: {u0 % n, (u0 + eval(d, {'c': c})) % n}
ok = {k: 0 for k in rules}; tot = 0
fails = {k: [] for k in rules}
for n, c in cases:
    tot += 1
    Q = {0, 1, (1 + c) % n, c}
    for k, R in rules.items():
        T = R(n, c)
        if len(T) == 2 and not (T & Q) and any(check(n, c, T, b) for b in itertools.product((0, 1), repeat=4)):
            ok[k] += 1
        else:
            fails[k].append((n, c))
for k in sorted(ok, key=lambda k: -ok[k])[:8]:
    print(k, ok[k], '/', tot, 'fails', fails[k][:12])
