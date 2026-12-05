import math,sys,itertools,json,os
from ecd3 import has_kecd
def canon(n,J):
    best=None
    for u in range(1,n):
        if math.gcd(u,n)!=1: continue
        K=tuple(sorted(min(j*u%n,n-j*u%n) for j in J))
        if best is None or K<best: best=K
    return best
r=int(sys.argv[1]); ns=[int(x) for x in sys.argv[2].split(',')]; out=sys.argv[3]
k=2*r+1
done=set()
if os.path.exists(out):
    for line in open(out):
        d=json.loads(line); done.add((d['n'],tuple(d['J'])))
f=open(out,'a')
for n in ns:
    reps=set()
    for J in itertools.combinations(range(1,(n+1)//2),2*r):
        g=n
        for j in J: g=math.gcd(g,j)
        if g==1: reps.add(canon(n,J))
    for K in sorted(reps):
        if (n,K) in done: continue
        ok,sol=has_kecd(n,list(K),k,timeout=300)
        if not ok:
            f.write(json.dumps({'n':n,'J':K,'cert':None,'status':str(ok)})+'\n'); f.flush(); continue
        rows=[]
        for j in K:
            row=0
            for v in range(n):
                e=(min(v,(v+j)%n),max(v,(v+j)%n))
                row|=sol[e]<<(4*v)
            rows.append(str(row))
        f.write(json.dumps({'n':n,'J':K,'cert':rows})+'\n'); f.flush()
    open(f'done_r{r}_{n}','w').close()
    print('done',n,flush=True)
