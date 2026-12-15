"""C_{3d}(3,d), 3 not | d, coordinates v = x + d t. forward edges: (v, v+3), (v, v+d).
class 2 = square {0,3,3+d,d}. types: x < KL special, x >= d-KR special, else parity of x."""
import sys
from ortools.sat.python import cp_model
P=int(sys.argv[4]) if len(sys.argv)>4 else 2
KL=int(sys.argv[1]); KR=int(sys.argv[2]); DS=[int(s) for s in sys.argv[3].split(',')]
def typ(x,d):
    if x<KL: return ('L',x)
    if x>=d-KR: return ('R',d-1-x)
    return ('M',x%P)
types=[('L',i) for i in range(KL)]+[('R',i) for i in range(KR)]+[('M',i) for i in range(P)]
m=cp_model.CpModel()
V={(ty,t,j):[m.NewBoolVar('') for c in range(6)] for ty in types for t in range(3) for j in (3,'d')}
for v in V.values(): m.AddExactlyOne(v)
for d in DS:
    n=3*d
    def E(v,j): return V[typ(v%d,d),v//d,j]
    sq={frozenset(p) for p in ((0,3),(3,3+d),(d,3+d),(0,d))}
    for v in range(n):
        inc=[E(v,3),E(v,'d'),E((v-3)%n,3),E((v-d)%n,'d')]
        for c in range(6): m.Add(sum(e[c] for e in inc)<=1)
        for i in range(3): m.Add(sum(e[2*i] for e in inc)==sum(e[2*i+1] for e in inc))
        for j,w in ((3,(v+3)%n),('d',(v+d)%n)):
            e=E(v,j)
            if frozenset((v,w)) in sq: m.AddBoolOr([e[4],e[5]])
            else: m.Add(e[4]==0); m.Add(e[5]==0)
s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=180; s.parameters.num_workers=8
r=s.Solve(m); print(KL,KR,DS,s.StatusName(r),flush=True)
if r in (cp_model.OPTIMAL,cp_model.FEASIBLE):
    for ty in types:
        print(ty,'jump3',[[c for c in range(6) if s.Value(V[ty,t,3][c])][0] for t in range(3)],
              'jumpd',[[c for c in range(6) if s.Value(V[ty,t,'d'][c])][0] for t in range(3)])
