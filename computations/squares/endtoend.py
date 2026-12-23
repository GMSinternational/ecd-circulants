"""End-to-end test on real graphs.  For a remaining set (n, J): take the pairs and the squares, find for each pair a local 3-class colouring
whose class 2 is the given square on every component (CP-SAT, one component), merge to 5 classes and check C_n(J) directly.
usage: endtoend.py SEED COUNT"""
import json,random,sys
from math import gcd
from ortools.sat.python import cp_model
def three(k,p,q):
    """digits of C_k(p,q): class 2 = {0,p,q,p+q}"""
    md=cp_model.CpModel(); V=[[[md.NewBoolVar('') for _ in range(6)] for _ in (0,1)] for _ in range(k)]
    sq={0,p%k,q%k,(p+q)%k}
    for v in range(k):
        for i in (0,1): md.AddExactlyOne(V[v][i])
        E=[V[v][0],V[(v-p)%k][0],V[v][1],V[(v-q)%k][1]]
        for c in range(3):
            s0=sum(e[2*c] for e in E); s1=sum(e[2*c+1] for e in E); md.Add(s0==s1); md.Add(s0==int(v in sq) if c==2 else s0<=1)
    s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=20; s.parameters.num_workers=2
    if s.Solve(md) not in (cp_model.OPTIMAL,cp_model.FEASIBLE): return None
    return [[next(x for x in range(6) if s.Value(V[v][i][x])) for i in (0,1)] for v in range(k)]
def colour(n,groups):
    D={}; J=[]
    for t,(p,q,L) in enumerate(groups):
        g=gcd(gcd(n,p),q); k=n//g; d=three(k,p//g,q//g)
        if d is None: return None
        f=lambda x: x+4*t if x<4 else x+4
        for v0 in L:
            for z in range(k):
                v=(v0+g*z)%n; D[v,p]=f(d[z][0]); D[v,q]=f(d[z][1])
        J+=[p,q]
    assert len(D)==4*n and len({min(j,n-j) for j in J})==4
    for v in range(n):
        E=[D[v,j] for j in J]+[D[(v-j)%n,j] for j in J]
        assert all(E.count(2*c)==E.count(2*c+1)<=1 for c in range(5)),(n,J,v)
    return J
if __name__=="__main__":
    rng=random.Random(int(sys.argv[1])); N=int(sys.argv[2]); done=skip=0
    R=[json.loads(l) for f in ['square_columns.jsonl'] for l in open(f)]
    R=[r for r in R if r['md']==r['m']<=60]
    for _ in range(N):
        r=rng.choice(R); m,X,i=r['m'],r['X'],r['i']; q=rng.choice((3,5,7,9)); n=m*q; x1=X[i]; x2,x3=[X[j] for j in range(3) if j!=i]
        a=rng.choice([a for a in range(1,(n+1)//2) if gcd(a,q)==1]); h=gcd(gcd(n,a),q*x1); g=gcd(gcd(m,x2),x3)
        S=[]
        for t in range(h): S.append(next((c*a+q*y)%n for c,y in r['S'] if (c*a+q*y)%h==t))
        T=[(c*a+q*(r['T'][c][j] if c<3 else j))%n for c in range(q) for j in range(g)]
        J=colour(n,[(a,q*x1,S),(q*x2,q*x3,T)])
        if J is None: skip+=1
        else: done+=1
    print('end to end: checked',done,'timeouts',skip)
