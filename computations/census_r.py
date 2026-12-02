import math,sys,itertools,time
from ecd3 import has_kecd
def canon(n,J):
    best=None
    for u in range(1,n):
        if math.gcd(u,n)!=1: continue
        K=tuple(sorted(min(j*u%n,n-j*u%n) for j in J))
        if best is None or K<best: best=K
    return best
r=int(sys.argv[1]); N1,N2=int(sys.argv[2]),int(sys.argv[3])
k=2*r+1
for n in range(N1,N2+1,2):
    seen=set(); cnt=0; bad=[]; t0=time.time()
    for J in itertools.combinations(range(1,(n+1)//2),2*r):
        g=n
        for j in J: g=math.gcd(g,j)
        if g!=1: continue
        c=canon(n,J)
        if c in seen: continue
        seen.add(c); cnt+=1
        ok,_=has_kecd(n,list(c),k,timeout=120)
        if not ok: bad.append((c,ok))
    print(f"r={r} n={n} classes={cnt} not_found={bad} {time.time()-t0:.0f}s",flush=True)
