"""Layer construction for the cases of special_n.py.  Choose a jump s of order o with gcd(o, n/o) = 1 such that two of
the other jumps are 0 mod o, and the last one, a, is nonzero mod o.  Then Z_n = Z_o x Z_{n/o}, s = (1, 0) after scaling,
a = (g, *), and the a-edges get a digit depending on the layer only, so * does not matter.  The rows Z_{n/o} with the two
other jumps are reduced as in quotient_keys.py and pumped_keys.py.  Key: (o, g, (R, Y, k))."""
import sys,pickle
from math import gcd
from collections import Counter
from functools import lru_cache
from special_n import S,rest
from pumped_keys import pps
from quotient_keys import keys
from pumped_keys import base as base3
pps=lru_cache(None)(pps)
divs=lru_cache(None)(lambda m:[d for d in range(3,m+1,2) if m%d==0])
units=lru_cache(None)(lambda m:[u for u in range(1,m) if gcd(u,m)==1])
@lru_cache(None)
def row(m,Y):
    best=None
    for d in divs(m):
        if not all(y%d for y in Y): continue
        pump=set(); R=d
        for p,P in pps(d):
            nz=[i for i in range(2) if Y[i]%P]
            if P>=7 and len(nz)==1 and Y[nz[0]]%p and Y[nz[0]]%(d//P)==0 and nz[0] not in pump: pump.add(nz[0]); R//=P
        k=len(pump); sz=R*5**k
        if best is None or sz<best[0]:
            Z=[Y[i]%R for i in range(2) if i not in pump]
            best=(sz,(R,min(tuple(sorted(min(u*z%R,-u*z%R) for z in Z)) for u in units(R)) if R>1 else (),k))
    return best
def layer(n,J):
    out=set()
    for i in range(4):
        s=J[i]; o=n//gcd(n,s)
        if o>31 or gcd(o,n//o)>1: continue
        z=[J[j] for j in range(4) if j!=i and J[j]%o==0]; w=[J[j] for j in range(4) if j!=i and J[j]%o]
        if len(z)!=2: continue
        m=n//o; r=row(m,tuple(sorted(min(y%m,-y%m) for y in z)))
        if r is None: continue
        g=w[0]*pow(s%o,-1,o)%o; g=min(g,o-g)
        out.add((o,g,r[1]))
    return frozenset(out)
if __name__=="__main__":
    part,np=int(sys.argv[1]),int(sys.argv[2]); K=Counter(); left=[]
    for n,X in [t for t in S if t[0]>63][part::np]:
        for a in rest(n,X):
            b=layer(n,X+[a])
            if b: K[b]+=1
            else: left.append((n,tuple(X+[a])))
    pickle.dump((K,left),open(f'layer_{part}.pkl','wb'))
