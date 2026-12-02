"""Check that the certified isomorphism classes cover every connected 8-regular circulant C_n(J)
of odd order n <= 63, and re-check every certificate independently of Lean.

For each 4-set J of jumps 0 < j < n/2 with gcd(J, n) = 1 we compute a unit u with ±uJ = ±K for a
certified K (this is the isomorphism of EcdCirculants.circulantIsoMul)."""
import json,math,itertools,sys
certs={}
for f in sys.argv[1:]:
    for line in open(f):
        d=json.loads(line); certs[(d['n'],tuple(d['J']))]=d['cert']
def norm(n,x): x%=n; return min(x,n-x)
def check(n,J,rows):
    for v in range(n):
        cols=[]
        for j,row in zip(J,rows):
            row=int(row)
            cols.append((row>>(4*v))%16); cols.append((row>>(4*((v-j)%n)))%16)
        if len(set(cols))!=len(cols) or any(c>=10 for c in cols): return False
        if any((c^1) not in cols for c in cols): return False
    return True
bad=[k for k,rows in certs.items() if not check(k[0],k[1],rows)]
print('certificates:',len(certs),'failing independent check:',bad)
missing=[]
for n in range(9,64,2):
    units=[u for u in range(1,n) if math.gcd(u,n)==1]
    for J in itertools.combinations(range(1,(n+1)//2),4):
        g=n
        for j in J: g=math.gcd(g,j)
        if g!=1: continue
        if not any((n,tuple(sorted(norm(n,u*j) for j in J))) in certs for u in units):
            missing.append((n,J))
print('uncovered connected 4-sets:',len(missing),missing[:5])
