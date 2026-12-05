"""Coverage and independent re-check for certified 4r-regular circulants.

Usage: python computations/coverage.py R NMAX certs1.jsonl [certs2.jsonl ...]

Re-checks every certificate independently of Lean (local condition of Proposition 2 of
Diko-Mazak at every vertex) and checks that every connected 2R-set J of jumps 0 < j < n/2,
n odd, 2R+1 <= ... <= NMAX, is a unit multiple of a certified set (the isomorphism
EcdCirculants.circulantIsoMul)."""
import json, math, itertools, sys

R = int(sys.argv[1]); NMAX = int(sys.argv[2])
K = 2 * R + 1
certs = {}
for f in sys.argv[3:]:
    for line in open(f):
        d = json.loads(line)
        certs[(d['n'], tuple(d['J']))] = d['cert']


def norm(n, x):
    x %= n
    return min(x, n - x)


def check(n, J, rows):
    for v in range(n):
        cols = []
        for j, row in zip(J, rows):
            row = int(row)
            cols.append((row >> (4 * v)) % 16)
            cols.append((row >> (4 * ((v - j) % n))) % 16)
        if len(set(cols)) != len(cols) or any(c >= 2 * K for c in cols):
            return False
        if any((c ^ 1) not in cols for c in cols):
            return False
    return True


bad = [k for k, rows in certs.items() if not check(k[0], k[1], rows)]
print('certificates:', len(certs), 'failing independent check:', bad)
missing = []
for n in range(4 * R + 1, NMAX + 1, 2):
    units = [u for u in range(1, n) if math.gcd(u, n) == 1]
    for J in itertools.combinations(range(1, (n + 1) // 2), 2 * R):
        g = n
        for j in J:
            g = math.gcd(g, j)
        if g != 1:
            continue
        if not any((n, tuple(sorted(norm(n, u * j) for j in J))) in certs for u in units):
            missing.append((n, J))
print('uncovered connected sets:', len(missing), missing[:5])
