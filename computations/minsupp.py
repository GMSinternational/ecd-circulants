import sys,math
from ortools.sat.python import cp_model
def minsupp(n,a,b,timeout=120):
    E=sorted({(min(v,(v+s)%n),max(v,(v+s)%n)) for v in range(n) for s in (a,b)})
    m=cp_model.CpModel(); k=3
    x={(e,c):m.NewBoolVar('') for e in E for c in range(6)}
    for e in E: m.AddExactlyOne(x[e,c] for c in range(6))
    inc={v:[] for v in range(n)}
    for e in E: inc[e[0]].append(e); inc[e[1]].append(e)
    y={}
    for v in range(n):
        for c in range(6): m.Add(sum(x[e,c] for e in inc[v])<=1)
        for i in range(3): m.Add(sum(x[e,2*i] for e in inc[v])==sum(x[e,2*i+1] for e in inc[v]))
        y[v]=m.NewBoolVar('')
        m.Add(sum(x[e,4] for e in inc[v])==y[v])
    m.Minimize(sum(y.values()))
    S=cp_model.CpSolver();S.parameters.max_time_in_seconds=timeout;S.parameters.num_workers=8
    r=S.Solve(m)
    return (S.ObjectiveValue(),S.BestObjectiveBound(),S.StatusName(r))
for arg in (sys.argv[1:] if __name__=="__main__" else []):
    n,a,b=map(int,arg.split(','))
    print(n,a,b,'gcds',math.gcd(a,n),math.gcd(b,n),minsupp(n,a,b),flush=True)
