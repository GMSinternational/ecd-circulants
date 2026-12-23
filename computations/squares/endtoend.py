"""End-to-end test (needs OR-Tools): for random connected sets J of four jumps, 65 <= n <= 99, follow the proof in docs/r2, find the
3-class colourings of Lemma 1 by CP-SAT, merge them to 5 classes and check the local condition on C_n(J).
usage: endtoend.py SEED COUNT     every second set is of the exceptional kind of Section 4"""
import json,random,sys
from math import gcd
from ortools.sat.python import cp_model
TAB=json.load(open('columns.json'))
def three(k,p,q):
    """digits of C_k(p,q) with class 2 on {0,p,q,p+q}"""
    md=cp_model.CpModel(); V=[[[md.NewBoolVar('') for _ in range(6)] for _ in (0,1)] for _ in range(k)]
    sq={0,p%k,q%k,(p+q)%k}
    for v in range(k):
        for i in (0,1): md.AddExactlyOne(V[v][i])
        E=[V[v][0],V[(v-p)%k][0],V[v][1],V[(v-q)%k][1]]
        for c in range(3):
            s0=sum(e[2*c] for e in E); s1=sum(e[2*c+1] for e in E); md.Add(s0==s1); md.Add(s0==int(v in sq) if c==2 else s0<=1)
    s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=8; s.parameters.num_workers=2
    if s.Solve(md) not in (cp_model.OPTIMAL,cp_model.FEASIBLE): return None
    return [[next(x for x in range(6) if s.Value(V[v][i][x])) for i in (0,1)] for v in range(k)]
def groups(n,J):
    """the squares given by the proof: Lemma 3, or Lemma 4 with columns.json"""
    for i,j,k in ((1,2,3),(2,1,3),(3,1,2)):
        A,B=(J[0],J[i]),(J[j],J[k]); g,h=[gcd(gcd(n,p),q) for p,q in (A,B)]
        if g>h: A,B,g,h=B,A,h,g
        if n//h>16:
            S={(v+z)%n for v in range(g) for z in (0,*A,sum(A))}
            return [(*A,list(range(g))),(*B,[next(w for w in range(r,n,h) if not {(w+z)%n for z in (0,*B,sum(B))}&S) for r in range(h)])]
    for a in J:
        X=[x for x in J if x!=a]; q=gcd(gcd(gcd(n,X[0]),X[1]),X[2]); m=n//q
        for r in TAB:
            if r['m']!=m: continue
            for u in range(1,m):
                Y=[u*r[x]*q%n for x in ('x1','x2','x3')]
                if gcd(u,m)==1 and {min(y,n-y) for y in Y}==set(X):
                    U=next(w for w in range(u,n,m) if gcd(w,n)==1); b=a*pow(U,-1,n)%n; x1,x2,x3=r['x1'],r['x2'],r['x3']; h=gcd(gcd(n,b),q*x1)
                    S=[next((c*b+q*y)%n for c,y in r['S'] if (c*b+q*y)%h==t) for t in range(h)]; T=[(c*b+q*(r['T'][c][0] if c<3 else 0))%n for c in range(q)]
                    f=lambda L:[U*v%n for v in L]
                    return [(a,Y[0],f(S)),(Y[1],Y[2],f(T))]
    return None
def test(n,J):
    G=groups(n,J)
    if G is None: assert n%7==0 and {n//7,2*n//7,3*n//7}<=set(J); return 'seven'
    D={}; K=[]
    for t,(p,q,L) in enumerate(G):
        g=gcd(gcd(n,p),q); k=n//g; d=three(k,p//g,q//g)
        if d is None: return 'timeout'
        for v0 in L:
            for z in range(k):
                for i,j in ((0,p),(1,q)): x=d[z][i]; D[(v0+g*z)%n,j]=x+4*t if x<4 else x+4
        K+=[p,q]
    assert len(D)==4*n and {min(j,n-j) for j in K}==set(J)
    for v in range(n):
        E=[D[v,j] for j in K]+[D[(v-j)%n,j] for j in K]
        assert all(E.count(2*c)==E.count(2*c+1)<=1 for c in range(5)),(n,J,v)
    return 'checked'
if __name__=="__main__":
    rng=random.Random(int(sys.argv[1])); out={}
    for i in range(int(sys.argv[2])):
        while True:
            n=rng.randrange(65,100,2); J=rng.sample(range(1,(n+1)//2),4)
            if i%2:
                M=[m for m in (7,9,11,13,15) if n%m==0]
                if not M: continue
                m=rng.choice(M); J=[n//m*x for x in rng.sample(range(1,(m+1)//2),3)]+J[:1]
            if len(set(J))==4 and gcd(gcd(gcd(gcd(n,J[0]),J[1]),J[2]),J[3])==1: break
        r=test(n,J); out[r]=out.get(r,0)+1
    print('end to end:',out)
