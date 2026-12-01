import sys,math,time
from ortools.sat.python import cp_model
def edges(n,steps):
    E=set()
    for v in range(n):
        for s in steps:
            u=(v+s)%n; E.add((min(u,v),max(u,v)))
    return sorted(E)
def has_kecd(n,steps,k,timeout=60):
    E=edges(n,steps); m=cp_model.CpModel()
    x={(e,c):m.NewBoolVar('') for e in E for c in range(2*k)}
    for e in E: m.AddExactlyOne(x[e,c] for c in range(2*k))
    inc={v:[] for v in range(n)}
    for e in E: inc[e[0]].append(e); inc[e[1]].append(e)
    for v in range(n):
        for c in range(2*k): m.Add(sum(x[e,c] for e in inc[v])<=1)
        for i in range(k): m.Add(sum(x[e,2*i] for e in inc[v])==sum(x[e,2*i+1] for e in inc[v]))
    # symmetry: edge (0,steps[0]) colour 0
    m.Add(x[E[0],0]==1)
    s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=timeout; s.parameters.num_workers=8
    r=s.Solve(m)
    if r==cp_model.OPTIMAL or r==cp_model.FEASIBLE:
        return True,{e:[c for c in range(2*k) if s.Value(x[e,c])][0] for e in E}
    return (False if r==cp_model.INFEASIBLE else None),None
def covered(n,a,b):
    if math.gcd(a,n)==1 and math.gcd(b,n)==1:
        s=b*pow(a,-1,n)%n; t=a*pow(b,-1,n)%n
        if s%2==t%2: return 'T19'
    if (a,b) in ((1,2),(1,3)): return 'T20'
    return None
N1,N2=(int(sys.argv[1]),int(sys.argv[2])) if __name__=="__main__" else (0,-1)
for n in range(N1,N2+1,2):
    for a in range(1,(n+1)//2):
        for b in range(a+1,(n+1)//2):
            if math.gcd(math.gcd(a,b),n)!=1: continue
            cv=covered(n,a,b)
            if cv: continue
            t=time.time(); ok,_=has_kecd(n,[a,b],3)
            print(n,a,b,'gcd',math.gcd(a,n),math.gcd(b,n),'3-ecd' if ok else ('NO' if ok is False else 'TIMEOUT'),round(time.time()-t,2),flush=True)
