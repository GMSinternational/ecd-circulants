"""C_3 x C_d (= C_{3d}(3,d), 3 not | d): vertex (y,t). forward edges: row (y,t)-(y+1,t), tri (y,t)-(y,t+1).
class 2 = square {(0,0),(1,0),(1,1),(0,1)}. column-type table (K left/right special, middle period 2)."""
import sys
from ortools.sat.python import cp_model
K=int(sys.argv[1]); DS=[int(s) for s in sys.argv[2].split(',')]
def typ(x,d):
    if x<K: return ('L',x)
    if x>=d-K: return ('R',d-1-x)
    return ('M',x%2)
m=cp_model.CpModel()
types=[('L',i) for i in range(K)]+[('R',i) for i in range(K)]+[('M',0),('M',1)]
V={(ty,t,j):[m.NewBoolVar('') for c in range(6)] for ty in types for t in range(3) for j in 'rt'}
for v in V.values(): m.AddExactlyOne(v)
for d in DS:
    def E(y,t,j): return V[typ(y%d,d),t%3,j]
    sq={((0,0),(1,0)),((1,0),(1,1)),((0,1),(1,1)),((0,0),(0,1))}
    for y in range(d):
        for t in range(3):
            inc=[E(y,t,'r'),E(y,t,'t'),E(y-1,t,'r'),E(y,t-1,'t')]
            for c in range(6): m.Add(sum(e[c] for e in inc)<=1)
            for i in range(3): m.Add(sum(e[2*i] for e in inc)==sum(e[2*i+1] for e in inc))
            for j,w in (('r',((y+1)%d,t)),('t',(y,(t+1)%3))):
                key=tuple(sorted(((y,t),w)))
                e=E(y,t,j)
                if key in sq: m.AddBoolOr([e[4],e[5]])
                else: m.Add(e[4]==0); m.Add(e[5]==0)
s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=120; s.parameters.num_workers=8
r=s.Solve(m); print('K',K,DS,s.StatusName(r))
if r in (cp_model.OPTIMAL,cp_model.FEASIBLE):
    for ty in types:
        print(ty,'row',[[c for c in range(6) if s.Value(V[ty,t,'r'][c])][0] for t in range(3)],
              'tri',[[c for c in range(6) if s.Value(V[ty,t,'t'][c])][0] for t in range(3)])
