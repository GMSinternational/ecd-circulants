"""Search a 5-class local colouring of the column bundle of shape (m, X): columns c = 0..q-1, each a copy of C_m(X);
gap edges (c,y)-(c+1,y) and the wrap gap (q-1,y)-(0,y+t). The wrap gap has one constant colour, so t does not matter.
Column states at c0 and c0+2 are equal, so inserting two columns keeps the conditions: every odd q' >= q works."""
import sys
from ortools.sat.python import cp_model
def solve(m,X,q,c0=1,K=5,tl=60):
    md=cp_model.CpModel(); V={}
    def var(key):
        V[key]=[[md.NewBoolVar('') for b in range(2)] for k in range(K)]
        md.AddExactlyOne(v for row in V[key] for v in row); return V[key]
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
            s0=sum(e[k][0] for e in L); s1=sum(e[k][1] for e in L)
            md.Add(s0==s1); md.Add(s0<=1)
    for y in range(m): md.Add(V[('g',q-1,y)][0][0]==1)
    for y in range(m):
        for key in [('g',c0,y)]+[('x',c0,y,x) for x in X]:
            k2=(key[0],c0+2)+key[2:]
            for k in range(K):
                for b in range(2): md.Add(V[key][k][b]==V[k2][k][b])
    s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=tl; s.parameters.num_workers=4
    r=s.Solve(md); return s.StatusName(r)
if __name__=="__main__":
    for m,X in [(7,(1,2,3)),(9,(1,2,3)),(9,(1,2,4)),(15,(1,3,5)),(15,(3,5,6)),(25,(1,5,10))]:
        for q in (5,7):
            print(m,X,q,solve(m,X,q),flush=True)
