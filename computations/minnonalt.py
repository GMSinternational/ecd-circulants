import sys,math
from ortools.sat.python import cp_model
def solve(n,a,b,timeout=120):
    # edges keyed (v,step) forward
    E=[(v,s) for v in range(n) for s in (a,b)]
    m=cp_model.CpModel()
    x={(e,c):m.NewBoolVar('') for e in E for c in range(6)}
    for e in E: m.AddExactlyOne(x[e,c] for c in range(6))
    inc=lambda v:[(v,a),((v-a)%n,a),(v,b),((v-b)%n,b)]
    Q={0,a%n,(a+b)%n,b%n}
    nonalt=[]
    for v in range(n):
        I=inc(v)
        for c in range(6): m.Add(sum(x[e,c] for e in I)<=1)
        for i in range(3): m.Add(sum(x[e,2*i] for e in I)==sum(x[e,2*i+1] for e in I))
        inQ=v in Q
        m.Add(sum(x[e,4]+x[e,5] for e in I)==(2 if inQ else 0))
        if not inQ:
            # alternating at v: the two a-edges in different classes (0/1 vs 2/3)
            ca=[m.NewBoolVar('') for _ in range(2)]
            for k,e in enumerate(I[:2]): m.Add(x[e,0]+x[e,1]==1).OnlyEnforceIf(ca[k]); m.Add(x[e,0]+x[e,1]==0).OnlyEnforceIf(ca[k].Not())
            na=m.NewBoolVar('')
            m.Add(ca[0]==ca[1]).OnlyEnforceIf(na); m.Add(ca[0]!=ca[1]).OnlyEnforceIf(na.Not())
            nonalt.append(na)
    m.Minimize(sum(nonalt))
    S=cp_model.CpSolver();S.parameters.max_time_in_seconds=timeout;S.parameters.num_workers=8
    r=S.Solve(m)
    return S.ObjectiveValue(),S.BestObjectiveBound(),S.StatusName(r)
for arg in sys.argv[1:]:
    n,a,b=map(int,arg.split(','))
    s=b*pow(a,-1,n)%n if math.gcd(a,n)==1 and math.gcd(b,n)==1 else None
    t=pow(s,-1,n) if s else None
    print(n,a,b,'s,t',s,t,solve(n,a,b),flush=True)
