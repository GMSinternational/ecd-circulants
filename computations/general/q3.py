"""q = 3 (n = 3m): search a 5-class local colouring of the column bundle with constant wrap gap (no pumping)."""
from ortools.sat.python import cp_model
def solve3(m,X,K=5,tl=60):
    q=3; md=cp_model.CpModel(); V={}
    def var(key):
        V[key]=[[md.NewBoolVar('') for b in range(2)] for k in range(K)]
        md.AddExactlyOne(v for row in V[key] for v in row)
    for c in range(q):
        for y in range(m):
            for x in X: var(('x',c,y,x))
            var(('g',c,y))
    inc={}
    for c in range(q):
        for y in range(m):
            for x in X:
                inc.setdefault((c,y),[]).append(V[('x',c,y,x)]); inc.setdefault((c,(y+x)%m),[]).append(V[('x',c,y,x)])
            inc.setdefault((c,y),[]).append(V[('g',c,y)]); inc.setdefault(((c+1)%q,y),[]).append(V[('g',c,y)])
    for key,L in inc.items():
        for k in range(K):
            s0=sum(e[k][0] for e in L); s1=sum(e[k][1] for e in L); md.Add(s0==s1); md.Add(s0<=1)
    for y in range(m): md.Add(V[('g',q-1,y)][0][0]==1)
    s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=tl; s.parameters.num_workers=4
    return s.StatusName(s.Solve(md))
if __name__=="__main__":
    import shapes
    S=sorted(shapes.shapes(27))
    from collections import Counter
    res=Counter()
    for m,X in S:
        r=solve3(m,X); res[r]+=1
        if r!='OPTIMAL': print(m,X,r,flush=True)
    print(dict(res))
