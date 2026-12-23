"""Square packing for the cases (n, X, a) of special_n.py (n = m, the three small jumps generate Z_n).
For a quotient Z_d (d | n), a split of the four jumps into pairs {p,q}, {s,t} is admissible if all jumps are nonzero mod d,
p != +-q, s != +-t mod d, and both pairs generate subgroups of order >= 7.  Wanted: a translate of {0,p,q,p+q} in each coset
of <p,q> and a translate of {0,s,t,s+t} in each coset of <s,t>, all pairwise disjoint.
usage: square_special.py PART NPARTS -> square_special_PART.json: solved keys {"d p q s t": [[..],[..]]} and the open cases;
also square_special_cases_PART.txt: one line per case with the key used."""
import json,sys,time,random
from math import gcd
from functools import lru_cache
from ortools.sat.python import cp_model
from special_n import S,rest
def exact(d,P,Q,tl=10):
    md=cp_model.CpModel(); at=[[] for _ in range(d)]; V=[]
    for (p,q) in (P,Q):
        g=gcd(gcd(d,p),q); W=[]
        for v in range(d):
            b=md.NewBoolVar(''); W.append(b)
            for z in (0,p,q,p+q): at[(v+z)%d].append(b)
        for j in range(g): md.AddExactlyOne(W[j::g])
        V.append((g,W))
    for L in at: md.AddAtMostOne(L)
    s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=tl; s.parameters.num_workers=1
    r=s.Solve(md)
    if r not in (cp_model.OPTIMAL,cp_model.FEASIBLE): return s.StatusName(r),None
    return 'OK',[[next(v for v in range(j,d,g) if s.Value(W[v])) for j in range(g)] for g,W in V]
def greedy(d,P,Q,rng):
    for _ in range(6):
        used=set(); out=[]
        for p,q in (P,Q):
            g=gcd(gcd(d,p),q); L=[]
            for j in range(g):
                k=d//g; s=rng.randrange(k)
                for i in range(k):
                    v=(j+g*((s+i)%k))%d; sq={v,(v+p)%d,(v+q)%d,(v+p+q)%d}
                    if not sq&used: used|=sq; L.append(v); break
                else: break
            if len(L)<g: break
            out.append(L)
        if len(out)==2: return out
    return None
units=lru_cache(None)(lambda d:[u for u in range(1,d) if gcd(u,d)==1])
divs=lru_cache(None)(lambda n:[d for d in range(7,n+1,2) if n%d==0])
def ab(d,x): x%=d; return min(x,d-x)
@lru_cache(None)
def canon(d,P,Q):
    return min(tuple(sorted((tuple(sorted((ab(d,u*P[0]),ab(d,u*P[1])))),tuple(sorted((ab(d,u*Q[0]),ab(d,u*Q[1]))))))) for u in units(d))
sol={}; bad={}; rng=random.Random(1)
@lru_cache(None)
def solve(d,P,Q):
    r=greedy(d,P,Q,rng) or greedy(d,Q,P,rng) and None
    if r is None:
        st,r=exact(d,P,Q)
        if r is None: bad[(d,P,Q)]=st
    if r: sol[(d,P,Q)]=r
    return r is not None
def case(n,J):
    for d in divs(n):
        R=[ab(d,x) for x in J]
        if 0 in R: continue
        for i in (1,2,3):
            o=[k for k in (1,2,3) if k!=i]
            P=tuple(sorted((R[0],R[i]))); Q=tuple(sorted((R[o[0]],R[o[1]])))
            if P[0]==P[1] or Q[0]==Q[1]: continue
            if d//gcd(gcd(d,P[0]),P[1])<7 or d//gcd(gcd(d,Q[0]),Q[1])<7: continue
            if d<=315: P,Q=canon(d,*sorted((P,Q)))
            if solve(d,P,Q): return d,P,Q
    return None
if __name__=="__main__":
    part,np=int(sys.argv[1]),int(sys.argv[2]); T=[t for t in S if t[0]>63]; T=T[part::np]; t0=time.time(); tot=0; left=[]
    with open(f'square_special_cases_{part}.txt','w') as f:
        for idx,(n,X) in enumerate(T):
            for a in rest(n,X):
                tot+=1; r=case(n,list(X)+[a])
                if r: f.write(f"{n} {X[0]} {X[1]} {X[2]} {a} {r[0]} {r[1][0]} {r[1][1]} {r[2][0]} {r[2][1]}\n")
                else: left.append((n,list(X)+[a]))
            if idx%25==0: print(part,idx,len(T),'n',n,'cases',tot,'left',len(left),'keys',len(sol),round(time.time()-t0),flush=True)
    json.dump({'sol':[[d,P,Q,r] for (d,P,Q),r in sol.items()],'left':left,'bad':[[d,P,Q,s] for (d,P,Q),s in bad.items()]},open(f'square_special_{part}.json','w'))
    print('DONE',part,'cases',tot,'left',len(left),'keys',len(sol),'max d',max(k[0] for k in sol),'bad',len(bad),round(time.time()-t0),left[:20],flush=True)
