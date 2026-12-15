"""C_n(a,b): 3-ecd whose class 2 is exactly the square {0,a,a+b,b}? (CP-SAT). usage: l3sq.py  -> tests C_{3d}(1,d) and C_{3d}(3e,d)"""
import sys, math, time
sys.path.insert(0,'..')
from ortools.sat.python import cp_model
def edges(n,steps):
    E=set()
    for v in range(n):
        for s in steps:
            u=(v+s)%n; E.add((min(u,v),max(u,v)))
    return sorted(E)
def sq_ecd(n,a,b,timeout=60):
    E=edges(n,[a,b]); m=cp_model.CpModel()
    x={(e,c):m.NewBoolVar('') for e in E for c in range(6)}
    for e in E: m.AddExactlyOne(x[e,c] for c in range(6))
    sq=[0,a%n,(a+b)%n,b%n]
    SQ={tuple(sorted((sq[i],sq[(i+1)%4]))) for i in range(4)}
    for e in E:
        if e in SQ: m.AddBoolOr([x[e,4],x[e,5]])
        else: m.Add(x[e,4]==0); m.Add(x[e,5]==0)
    inc={v:[] for v in range(n)}
    for e in E: inc[e[0]].append(e); inc[e[1]].append(e)
    for v in range(n):
        for c in range(6): m.Add(sum(x[e,c] for e in inc[v])<=1)
        for i in range(3): m.Add(sum(x[e,2*i] for e in inc[v])==sum(x[e,2*i+1] for e in inc[v]))
    s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=timeout; s.parameters.num_workers=8
    r=s.Solve(m)
    if r in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        return True,{e:[c for c in range(6) if s.Value(x[e,c])][0] for e in E}
    return (False if r==cp_model.INFEASIBLE else None),None
if __name__=="__main__":
    for d in range(int(sys.argv[1]),int(sys.argv[2])+1,2):
        n=3*d
        cands=[1]+[a for a in range(3,(n+1)//2,3) if math.gcd(a,d)==1 and a!=d][:3]
        for a in cands:
            if a==d: continue
            t=time.time(); ok,_=sq_ecd(n,a,d)
            print(n,(a,d),'square-3ecd' if ok else ('NO' if ok is False else 'TIMEOUT'),round(time.time()-t,1),flush=True)
