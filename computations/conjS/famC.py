import math, collections, io, contextlib
with contextlib.redirect_stdout(io.StringIO()):
    from posdata import check_family
    from const import vals
def famC(n, s, t, wrap):
    w = n if wrap else 0
    sq = [(0, 0), (1, t), (s, 1), (s + 1, t + 1)]
    L = sq + [(2 * s + 1 - w, t + 2), (2 * s + 2 - w, 2 * t + 2 - n), (s + 2, 2 * t + 1 - n)]
    return dict(p=2 * s + 1 - w, q=2 * s + 2 - w, pp=t + 2, qq=2 * t + 2 - n, x1=0, x2=1, y1=0, y2=1,
                EA={2 * s + 1 - w, s + 1}, EB={t + 1, 2 * t + 1 - n}, L=L)
for name, wrap, cond in (('C2', False, lambda n, s, t: s == 2), ('Cbig', True, lambda n, s, t: 2 * s > n and 2 * t > n)):
    seen = collections.Counter(); bad = 0; tot = 0
    for n in range(7, 202, 2):
        for s in range(2, n, 2):
            if math.gcd(s, n) != 1: continue
            t = pow(s, -1, n)
            if t % 2 == 0 or not cond(n, s, t): continue
            tot += 1; D = famC(n, s, t, wrap); e = check_family(n, s, t, **D)
            if e: bad += 1; bad < 3 and print(name, n, s, t, e[:2])
            else: seen[vals(n, s, t, D)] += 1
    print(name, 'tot', tot, 'bad', bad, 'patterns', len(seen))
    for v in seen: print(v)
