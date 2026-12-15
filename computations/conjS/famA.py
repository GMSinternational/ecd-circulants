import math, collections, io, contextlib
with contextlib.redirect_stdout(io.StringIO()):
    from posdata import check_family
    from const import vals
def famA_left(n, s, t):  # 2t < n
    sq = [(0, 0), (1, t), (s, 1), (s + 1, t + 1)]
    L = sq + [(2, 2 * t), (n + 2 - s, 2 * t - 1), (n + 1 - s, t - 1)]
    return dict(p=2, q=n + 2 - s, pp=2 * t, qq=2 * t - 1, x1=0, x2=1, y1=1, y2=1, EA={1, n + 1 - s}, EB={t - 1, 2 * t - 1}, L=L)
def famA_left2(n, s, t):  # 2t > n, try same left path
    sq = [(0, 0), (1, t), (s, 1), (s + 1, t + 1)]
    L = sq + [(2, 2 * t - n), (n + 2 - s, 2 * t - n - 1), (n + 1 - s, t - 1)]
    return dict(p=2, q=n + 2 - s, pp=2 * t - n, qq=2 * t - n - 1, x1=0, x2=1, y1=1, y2=1, EA={1, n + 1 - s}, EB={t - 1, 2 * t - n - 1}, L=L)
for name, F, cond in (('left', famA_left, lambda n, s, t: 2 * t < n), ('left2', famA_left2, lambda n, s, t: 2 * t > n)):
    seen = collections.Counter(); bad = 0; tot = 0
    for n in range(7, 202, 2):
        for s in range(4, n, 2):
            if math.gcd(s, n) != 1 or 2 * s > n: continue
            t = pow(s, -1, n)
            if t % 2 == 0 or not cond(n, s, t): continue
            tot += 1; D = F(n, s, t); e = check_family(n, s, t, **D)
            if e: bad += 1; bad < 3 and print(name, n, s, t, e[:2])
            else: seen[vals(n, s, t, D)] += 1
    print(name, 'tot', tot, 'bad', bad, 'patterns', len(seen))
