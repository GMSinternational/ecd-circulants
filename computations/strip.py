import sys
from ortools.sat.python import cp_model
# twisted prism T_m == C_{3m}(1,m): vertex v=x+j*m ; edges (v,'L'): v->v+1 ; (v,'F'): v->v+m
def solve(m,p,lo,hi,timeout=120,k=3):
    n=3*m
    E=[(v,s) for v in range(n) for s in 'LF']
    st={'L':1,'F':m}
    M=cp_model.CpModel()
    X={(e,c):M.NewBoolVar('') for e in E for c in range(2*k)}
    for e in E: M.AddExactlyOne(X[e,c] for c in range(2*k))
    for v in range(n):
        inc=[(v,'L'),((v-1)%n,'L'),(v,'F'),((v-m)%n,'F')]
        for c in range(2*k): M.Add(sum(X[e,c] for e in inc)<=1)
        for i in range(k): M.Add(sum(X[e,2*i] for e in inc)==sum(X[e,2*i+1] for e in inc))
    for x in range(lo,hi+1):
        assert x+p+1<=m-1
        for j in range(3):
            for s in 'LF':
                for c in range(2*k):
                    M.Add(X[(x+j*m,s),c]==X[(x+p+j*m,s),c])
    S=cp_model.CpSolver();S.parameters.max_time_in_seconds=timeout;S.parameters.num_workers=8
    r=S.Solve(M)
    if r in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        return {e:[c for c in range(2*k) if S.Value(X[e,c])][0] for e in E}
    return 'INF' if r==cp_model.INFEASIBLE else 'UNK'
if __name__=='__main__':
    for m in [7,9,11]:
        for p in [2]:
            r=solve(m,p,1,m-2-p-1)
            print(m,p,'found' if isinstance(r,dict) else r,flush=True)
