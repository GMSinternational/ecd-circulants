"""C_{3d}(1,d), class 2 = square {0,1,1+d,d}: search a column-type table (left K special cols, right K special, middle period 2)
valid for several d at once. vertex x+d*t, 0<=x<d, t in 0..2. forward edges: (v,v+1) and (v,v+d)."""
import sys
from ortools.sat.python import cp_model
K=int(sys.argv[1]) if len(sys.argv)>1 else 3
DS=[int(s) for s in sys.argv[2].split(',')] if len(sys.argv)>2 else [2*K+5,2*K+7,2*K+9,2*K+11]
def typ(x,d):
    if x<K: return ('L',x)
    if x>=d-K: return ('R',d-1-x)
    return ('M',x%2)
m=cp_model.CpModel()
types=[('L',i) for i in range(K)]+[('R',i) for i in range(K)]+[('M',0),('M',1)]
V={}
for ty in types:
    for t in range(3):
        for j in (1,'d'):
            V[ty,t,j]=[m.NewBoolVar('') for c in range(6)]
            m.AddExactlyOne(V[ty,t,j])
for d in DS:
    n=3*d
    if any(typ(x,d)[0]=='M' for x in [K-1]) : pass
    def ecol(v,j):  # forward edge from v with jump j
        x,t=v%d,v//d
        return V[typ(x,d),t,j]
    sq={(0,1),(1,1+d),(d,1+d),(0,d)}
    for v in range(n):
        inc=[ecol(v,1),ecol(v,'d'),ecol((v-1)%n,1),ecol((v-d)%n,'d')]
        for c in range(6): m.Add(sum(e[c] for e in inc)<=1)
        for i in range(3): m.Add(sum(e[2*i] for e in inc)==sum(e[2*i+1] for e in inc))
    for v in range(n):
        for j,w in ((1,(v+1)%n),('d',(v+d)%n)):
            e=(min(v,w),max(v,w))
            if e in sq: m.AddBoolOr([ecol(v,j)[4],ecol(v,j)[5]])
            else: m.Add(ecol(v,j)[4]==0); m.Add(ecol(v,j)[5]==0)
s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=120; s.parameters.num_workers=8
r=s.Solve(m)
print('K',K,'DS',DS,s.StatusName(r))
if r in (cp_model.OPTIMAL,cp_model.FEASIBLE):
    for ty in types:
        print(ty,'1-jump',[[c for c in range(6) if s.Value(V[ty,t,1][c])][0] for t in range(3)],
              'd-jump',[[c for c in range(6) if s.Value(V[ty,t,'d'][c])][0] for t in range(3)])
