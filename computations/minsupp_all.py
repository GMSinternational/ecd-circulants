import math,sys
from minsupp import minsupp
N1,N2=int(sys.argv[1]),int(sys.argv[2])
for n in range(N1,N2+1,2):
    worst=[]
    for a in range(1,(n+1)//2):
        for b in range(a+1,(n+1)//2):
            if math.gcd(math.gcd(a,b),n)!=1: continue
            # canonical up to multiplier
            ok=True
            for u in range(2,n):
                if math.gcd(u,n)!=1: continue
                K=tuple(sorted(min(j*u%n,n-j*u%n) for j in (a,b)))
                if K<(a,b): ok=False;break
            if not ok: continue
            v,bd,st=minsupp(n,a,b,timeout=60)
            if v!=4: worst.append((a,b,v,bd,st))
    print(n,'non-4:',worst,flush=True)
