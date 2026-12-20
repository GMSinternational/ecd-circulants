"""Independent check: take a pumping solution for shape (m,X) at q, pump it to larger odd q, and check the
local condition on the real circulant C_{mq}(a, qX) for every a with gcd(a,q)=1 (vertex v = c*a + q*y)."""
from math import gcd
from ortools.sat.python import cp_model
import pump
def sol(m,X,q,c0=1,K=5):
    md=cp_model.CpModel(); V={}
    # reuse model by copying pump.solve but returning colours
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
    for y in range(m):
        for key in [('g',c0,y)]+[('x',c0,y,x) for x in X]:
            k2=(key[0],c0+2)+key[2:]
            for k in range(K):
                for b in range(2): md.Add(V[key][k][b]==V[k2][k][b])
    s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=60; s.parameters.num_workers=4
    assert s.Solve(md) in (cp_model.OPTIMAL,cp_model.FEASIBLE)
    col={}
    for key,M in V.items():
        for k in range(K):
            for b in range(2):
                if s.Value(M[k][b]): col[key]=(k,b)
    return col
def pumpcol(col,m,X,q,c0,extra):
    # insert columns c0+1..c0+2 (a copy of states at c0+1, c0+2 ... ) 'extra' times: state(c) for new index
    def src(c):
        if c<=c0+2: return c
        if c<=c0+2+2*extra: return c0+1+((c-c0-1)%2)
        return c-2*extra
    Q=q+2*extra; new={}
    for c in range(Q):
        for y in range(m):
            for x in X: new[('x',c,y,x)]=col[('x',src(c),y,x)]
            new[('g',c,y)]=col[('g',src(c),y)]
    return new,Q
def check(col,m,X,q):
    n=m*q; bad=0
    for a in range(1,n):
        if gcd(a,q)!=1 or a%q==0: continue
        if q==1: continue
        cnt={}
        def add(v,cb): cnt.setdefault(v,[]).append(cb)
        for c in range(q):
            for y in range(m):
                v=(c*a+q*y)%n
                for x in X:
                    add(v,col[('x',c,y,x)]); add((v+q*x)%n,col[('x',c,y,x)])
                add(v,col[('g',c,y)]); add((v+a)%n,col[('g',c,y)])
        for v,L in cnt.items():
            assert len(L)==8
            for k in range(5):
                s0=L.count((k,0)); s1=L.count((k,1))
                if s0!=s1 or s0>1: bad+=1; break
        if bad: return a
    return None
if __name__=="__main__":
    for m,X in [(7,(1,2,3)),(15,(3,5,6)),(25,(1,5,10))]:
        col=sol(m,X,5)
        for extra in (0,1,2,3):
            c2,Q=pumpcol(col,m,X,5,1,extra)
            print(m,X,'q=',Q,'n=',m*Q,'first bad a:',check(c2,m,X,Q),flush=True)
