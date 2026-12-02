import sys,json
from ortools.sat.python import cp_model
def solve(m,p,lo,hi,timeout=120,k=3):
    n=3*m
    E=[(v,s) for v in range(n) for s in 'LF']
    M=cp_model.CpModel()
    X={(e,c):M.NewBoolVar('') for e in E for c in range(2*k)}
    for e in E: M.AddExactlyOne(X[e,c] for c in range(2*k))
    Q={0,1,1+m,m}
    sq={(0,'L'),(m,'L'),(0,'F'),(1,'F')}
    for v in range(n):
        inc=[(v,'L'),((v-1)%n,'L'),(v,'F'),((v-m)%n,'F')]
        for c in range(2*k): M.Add(sum(X[e,c] for e in inc)<=1)
        for i in range(k): M.Add(sum(X[e,2*i] for e in inc)==sum(X[e,2*i+1] for e in inc))
    for e in E:
        M.Add(X[e,4]+X[e,5]==(1 if e in sq else 0))
    for x in range(lo,hi+1):
        assert x+p+1<=m-1
        for j in range(3):
            for s in 'LF':
                for c in range(2*k):
                    M.Add(X[(x+j*m,s),c]==X[(x+p+j*m,s),c])
    S=cp_model.CpSolver();S.parameters.max_time_in_seconds=timeout;S.parameters.num_workers=8
    r=S.Solve(M)
    if r in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        return {f'{v}{s}':[c for c in range(2*k) if S.Value(X[(v,s),c])][0] for (v,s) in E}
    return S.StatusName(r)
for m in [9,11,13]:
    r=solve(m,2,3,m-2-2-1)
    print(m,'found' if isinstance(r,dict) else r,flush=True)
    if isinstance(r,dict): json.dump(r,open(f'basesq{m}.json','w'))
