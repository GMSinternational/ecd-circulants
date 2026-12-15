"""D-type sets (every pairing has a pair with gcd(n,p,q)>1): best pairing by component order.
For a pairing, cost = (number of disconnected pairs, -min component order m=n/g over disconnected pairs, K5 component?)."""
import sys
from math import gcd
from itertools import combinations
from known_r2 import isprime, vex, thm1
def pairings(J):
    a,b,c,d=J
    return (((a,b),(c,d)),((a,c),(b,d)),((a,d),(b,c)))
for n in range(int(sys.argv[1]), int(sys.argv[2])+1, 2):
    if isprime(n): continue
    h=(n-1)//2; hist={}; ex={}
    for J in combinations(range(1,h+1),4):
        g=n
        for j in J: g=gcd(g,j)
        if g!=1 or all(gcd(n,j)==1 for j in J) or thm1(n,J) or vex(n,J,True): continue
        best=None
        for P in pairings(J):
            gs=[gcd(n,gcd(p,q)) for p,q in P]
            if all(x==1 for x in gs): continue
            bad=sum(1 for x in gs if x>1)
            ms=[n//x for x in gs if x>1]
            k5=any(n//x==5 and sorted(((p//x)%5,(q//x)%5)) in ([1,2],[3,4],[1,3],[2,4]) for (p,q),x in zip(P,gs) if x>1)
            key=(bad, -min(ms), k5)
            if best is None or key<best: best=key
        if best is None: continue
        k=(best[0], min(-best[1],17), best[2])   # m capped at 17 (= ">16")
        hist[k]=hist.get(k,0)+1; ex.setdefault(k,J)
    print(n, dict(sorted(hist.items())), ex, flush=True)
