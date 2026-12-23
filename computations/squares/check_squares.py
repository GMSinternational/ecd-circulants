"""Checks for the square packings.  Imports nothing from the search scripts.  usage: check_squares.py shapes|columns|special PART NPARTS|c13|seven
shapes : the list shapes_all.json is complete: the orbits of the listed X under the units of Z_m (and signs) are disjoint and their
         union is the set of all triples {x1,x2,x3} generating Z_m with all orders <= 32 and one <= 16, for every m that occurs.
columns: every shape except (7,{1,2,3}) has a correct packing in square_columns.jsonl.
special: for every listed (n, X) with n > 63 and every a, the set X + {a} is covered by truth-mines #25/#235, or contains another triple
         with orders <= 32, one <= 16, generating a proper subgroup, or has a correct packing.
c13    : the tables for C_k(1,3), and the repetition for all odd 7 <= k <= 301.
seven  : the tables for the shape (7, {1,2,3}): the graphs C_{7q}(a, q, 2q, 3q) for all odd 3 <= q <= 21 and all a with gcd(a, q) = 1."""
import gzip,json,sys
from math import gcd
from itertools import combinations,product
import numpy as np
def order(n,x): return n//gcd(n,x)
def lcm(a,b): return a*b//gcd(a,b)
SH=json.load(open('shapes_all.json'))
def shapes():
    odd=range(3,32,2); M=sorted({lcm(lcm(a,b),c) for a,b,c in product(odd,repeat=3) if min(a,b,c)<=16})
    by={}
    for m,X in SH: by.setdefault(m,[]).append(X)
    assert set(by)<=set(M); tot=0
    for m in M:
        sm=[x for x in range(1,(m+1)//2) if order(m,x)<=32]
        want={X for X in combinations(sm,3) if min(order(m,x) for x in X)<=16 and gcd(gcd(gcd(m,X[0]),X[1]),X[2])==1}
        U=np.array([u for u in range(1,m) if gcd(u,m)==1],dtype=np.int64); have=set()
        for X in by.get(m,[]):
            Z=(U[:,None]*np.array(X))%m; Z=np.minimum(Z,m-Z); Z.sort(axis=1)
            orb=set(map(tuple,np.unique(Z,axis=0).tolist())); assert not orb&have,(m,X); have|=orb
        assert have==want,(m,len(have),len(want)); tot+=len(want)
    print('shapes: values of m',len(M),'max',max(M),'listed',len(SH),'triples',tot,'complete')
def squares_ok(d,groups):
    """groups: list of (p,q,[v..]); disjoint squares, one in each coset of <p,q>, pair simple, order >= 7"""
    seen=set()
    for p,q,L in groups:
        g=gcd(gcd(d,p),q)
        if d//g<7 or p%d==0 or q%d==0 or (p-q)%d==0 or (p+q)%d==0: return False
        if sorted(v%g for v in L)!=list(range(g)): return False
        for v in L:
            for z in (0,p,q,p+q):
                w=(v+z)%d
                if w in seen: return False
                seen.add(w)
    return True
def columns():
    R={}
    for f in ['square_columns.jsonl']:
        for l in open(f): r=json.loads(l); R[r['m'],tuple(r['X'])]=r
    miss=[(m,X) for m,X in SH if (m,tuple(X)) not in R]; real=0
    for (m,X),r in R.items():
        e=r['md']; i=r['i']; x1=X[i]%e; x2,x3=[X[j]%e for j in range(3) if j!=i]
        assert m%e==0 and x1 and x2 and x3 and (x2-x3)%e and (x2+x3)%e
        g=gcd(gcd(e,x2),x3); d=gcd(e,x1); assert e//g>=7 and len(r['S'])==d and len(r['T'])==3
        cells=[]
        for j,(c,y) in enumerate(r['S']):
            assert c in (0,1) and y%d==j; cells+=[(c,y%e),(c,(y+x1)%e),(c+1,y%e),(c+1,(y+x1)%e)]
        for c,L in enumerate(r['T']):
            assert sorted(y%g for y in L)==list(range(g)); cells+=[(c,(y+z)%e) for y in L for z in (0,x2,x3,x2+x3)]
        assert len(cells)==len(set(cells)),(m,X)
        # the packing it gives in Z_n, n = e*q, for some q and a
        for q in (3,5,7,15) if e<=200 else (3,):
            n=e*q
            for a in [a for a in range(1,n) if gcd(a,q)==1][:: max(1,n//12)]:
                h=gcd(gcd(n,a),q*x1); S=[]
                for t in range(h):
                    c,y=next((c,y) for j,(c,y) in enumerate(r['S']) if (c*a+q*y)%h==t); S.append((c*a+q*y)%n)
                T=[(c*a+q*(r['T'][c][j] if c<3 else j))%n for c in range(q) for j in range(g)]
                assert squares_ok(n,[(a,q*x1%n,S),(q*x2%n,q*x3%n,T)]),(m,X,q,a); real+=1
    print('columns: correct',len(R),'without packing',miss,'checked in Z_n for',real,'(shape, q, a)')
def special(part,np_):
    sol={}; cases={}
    for l in gzip.open('special_squares.jsonl.gz','rt'): d,p,q,s,t,A,B=json.loads(l); sol[d,(p,q),(s,t)]=[A,B]
    for l in gzip.open('special_cases.txt.gz','rt'): n,x,y,z,a,*k=map(int,l.split()); cases[n,x,y,z,a]=tuple(k)
    use=set(); cnt=dict(tm=0,column=0,packed=0); memo={}
    U={}
    for idx,(n,X) in enumerate(SH):
        if n<=63 or idx%np_!=part: continue
        for a in range(1,(n+1)//2):
            if a in X: continue
            J=X+[a]; o=[order(n,x) for x in J]
            conn=any(gcd(gcd(n,J[3]),J[i])==1 and gcd(gcd(n,J[j]),J[k])==1 for i,j,k in ((0,1,2),(1,0,2),(2,0,1)))
            if (n>16 and conn) or min(o)>16 or sum(t>32 for t in o)>=2: cnt['tm']+=1; continue
            if any(max(o[i] for i in t)<=32 and min(o[i] for i in t)<=16 and gcd(gcd(gcd(n,J[t[0]]),J[t[1]]),J[t[2]])>1 for t in combinations(range(4),3)): cnt['column']+=1; continue
            d,p,q,s,t=cases[(n,*X,a)]; assert n%d==0
            R=tuple(min(x%d,-x%d) for x in J); key=(R[:3]+(R[3],),d,p,q,s,t)
            if key not in memo:
                if d not in U: U[d]=np.array([u for u in range(1,d) if gcd(u,d)==1],dtype=np.int64)
                Z=(U[d][:,None]*np.array(R))%d; Z=np.minimum(Z,d-Z); good=False
                for i,j,k in ((0,1,2),(1,0,2),(2,0,1)):
                    A=[np.minimum(Z[:,3],Z[:,i]),np.maximum(Z[:,3],Z[:,i])]; B=[np.minimum(Z[:,j],Z[:,k]),np.maximum(Z[:,j],Z[:,k])]
                    for A,B in ((A,B),(B,A)): good=good or bool(((A[0]==p)&(A[1]==q)&(B[0]==s)&(B[1]==t)).any())
                memo[key]=good
            assert memo[key],(n,J,d); use.add((d,(p,q),(s,t))); cnt['packed']+=1
    for d,P,Q in use:
        r=sol[d,P,Q]; assert squares_ok(d,[(*P,r[0]),(*Q,r[1])]),(d,P,Q)
    print('special part',part,cnt,'packings used and correct',len(use),flush=True)
def c13():
    T=json.load(open('c13.json')); done=[]
    for k in range(7,302,2):
        r=next(o for o in T if o['k']==k or (o['w'] and k>o['k'] and (k-o['k'])%o['w']==0)); d=r['d']
        if k>r['k']: t,w=r['t'],r['w']; assert d[t:t+3]==d[t+w:t+w+3]; d=d[:t]+d[t:t+w]*((k-r['k'])//w)+d[t:]
        assert len(d)==k
        for v in range(k):
            E=[d[v][0],d[v-1][0],d[v][1],d[v-3][1]]
            assert all(E.count(2*c)==E.count(2*c+1)<=1 for c in range(3)) and ((4 in E)==(v in (0,1,3,4))),(k,v)
        done.append(k)
    print('c13: k = 7..301 odd, correct:',len(done))
def seven():
    T={r['q']:r['t'] for r in json.load(open('seven.json'))}; done=0
    for q in range(3,22,2):
        t=T[3 if q==3 else 5]; col=[t[28*c:28*c+28] for c in range(len(t)//28)]
        if q>5: assert col[1]==col[3]; col=[col[0]]+[col[1],col[2]]*((q-3)//2)+[col[3],col[4]]
        assert len(col)==q and all(col[-1][4*y+3]=='0' for y in range(7)); n=7*q
        for a in range(1,n):
            if gcd(a,q)>1: continue
            at=[[] for _ in range(n)]
            for c in range(q):
                for y in range(7):
                    v=(c*a+q*y)%n
                    for i,j in enumerate((q,2*q,3*q,a)): at[v].append(col[c][4*y+i]); at[(v+j)%n].append(col[c][4*y+i])
            assert all(len(E)==8 and all(E.count(str(2*c))==E.count(str(2*c+1))<=1 for c in range(5)) for E in at),(q,a); done+=1
    print('seven: q = 3..21, correct for all',done,'pairs (q, a)')
if __name__=="__main__":
    a=sys.argv[1]
    if a=='special': special(int(sys.argv[2]),int(sys.argv[3]))
    else: globals()[a]()
