import math, itertools, sys, collections
from twostraight import check
NMAX = int(sys.argv[1])
cases = [(n, c) for n in range(11, NMAX + 1, 2) for c in range(2, n - 1)
         if math.gcd(c, n) == 1 and c % 2 != pow(c, -1, n) % 2]
stat = collections.Counter(); bad = []
for n, c in cases:
    Q = {0, 1, (1 + c) % n, c}
    found = None
    for d in ('c+1', 'c-1', '1-c', '-1-c'):
        for u in range(2, n):
            T = {u, (u + eval(d, {'c': c})) % n}
            if len(T) < 2 or T & Q: continue
            bs = [b for b in itertools.product((0, 1), repeat=4) if check(n, c, T, b)]
            if bs: found = (d, u, bs[0]); break
        if found: break
    if found: stat[found[0]] += 1; print(n, c, 'c%2', c % 2, 't', pow(c, -1, n), found)
    else: bad.append((n, c))
print(stat, 'bad', bad)
