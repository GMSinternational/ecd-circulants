"""Square packing for the column shapes (m, X) of shapes_all.json.
Jumps a, x1 (cosets of <a, q x1>) and x2, x3 (cosets of K = <x2, x3> in every column).  Rows Z_m, columns 0, 1, 2.
Wanted, pairwise disjoint: for each residue j mod d = gcd(m, x1) a square {(c,y),(c,y+x1),(c+1,y),(c+1,y+x1)}, c in {0,1},
y = j mod d; and in each column, for each coset of K, a translate of {0, x2, x3, x2+x3}.
This may be done in a quotient Z_m', m' | m, as long as x1, x2, x3 are nonzero, x2 != +-x3 and |K| >= 7 there.
Output square_columns.jsonl: {"m","X","md","i","S","T"}: md = m', i = index of x1, S = [[c, y]] by residue, T = [[t per coset] per column]."""
import json,random,sys,time
from math import gcd
from ortools.sat.python import cp_model
def greedy(m,x1,x2,x3,d,g,rng):
    """random placement: first the d squares, then the cosets of K"""
    for _ in range(20):
        used=set(); S=[]; T=[]
        for j in range(d):
            for _ in range(200):
                c=rng.randrange(2); y=j+d*rng.randrange(m//d); q={(c,y),(c,(y+x1)%m),(c+1,y),(c+1,(y+x1)%m)}
                if not q&used: used|=q; S.append([c,y]); break
            else: break
        if len(S)<d: continue
        for c in range(3):
            L=[]
            for j in range(g):
                y=next((y for y in range(j,m,g) if not any((c,(y+z)%m) in used for z in (0,x2,x3,x2+x3))),None)
                if y is None: break
                L.append(y)
            if len(L)<g: break
            T.append(L)
        if len(T)==3: return S,T
    return None
def pack(m,x1,x2,x3,tl=20):
    d=gcd(m,x1); g=gcd(gcd(m,x2),x3); k=m//g
    if k<7 or (x2-x3)%m==0 or (x2+x3)%m==0: return 'NA',None
    if m>200:
        r=greedy(m,x1,x2,x3,d,g,random.Random(1))
        if r: return 'OK',r
    md=cp_model.CpModel(); at={(c,y):[] for c in range(3) for y in range(m)}; S={}; T={}
    for j in range(d):
        for y in range(j,m,d):
            for c in (0,1):
                v=S[c,y]=md.NewBoolVar('')
                for p in ((c,y),(c,(y+x1)%m),(c+1,y),(c+1,(y+x1)%m)): at[p].append(v)
        md.AddExactlyOne(S[c,y] for y in range(j,m,d) for c in (0,1))
    for c in range(3):
        for j in range(g):
            for y in range(j,m,g):
                v=T[c,y]=md.NewBoolVar('')
                for z in (0,x2,x3,x2+x3): at[c,(y+z)%m].append(v)
            md.AddExactlyOne(T[c,y] for y in range(j,m,g))
    for L in at.values(): md.AddAtMostOne(L)
    s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=tl; s.parameters.num_workers=2
    r=s.Solve(md)
    if r not in (cp_model.OPTIMAL,cp_model.FEASIBLE): return s.StatusName(r),None
    return 'OK',([next([c,y] for y in range(j,m,d) for c in (0,1) if s.Value(S[c,y])) for j in range(d)],
                 [[next(y for y in range(j,m,g) if s.Value(T[c,y])) for j in range(g)] for c in range(3)])
def attempt(m,X,limit=400):
    log=[]
    for md in [e for e in range(7,m+1,2) if m%e==0 and all(x%e for x in X)]:
        if md>limit and log and md!=m: continue
        for i in range(3):
            x=[t%md for t in X]; o=[x[j] for j in range(3) if j!=i]
            st,sol=pack(md,x[i],*o)
            if st!='NA': log.append((md,i,st))
            if sol: return (md,i)+sol,log
    return None,log
if __name__=="__main__":
    part,np=int(sys.argv[1]),int(sys.argv[2]); S=json.load(open('shapes_all.json')); t0=time.time(); ok=0; cache={}
    with open(f'square_columns_{part}.jsonl','w') as f:
        for m,X in S[part::np]:
            r,log=attempt(m,X)
            if r: ok+=1; f.write(json.dumps({'m':m,'X':X,'md':r[0],'i':r[1],'S':r[2],'T':r[3]})+'\n'); f.flush()
            else: print('NONE',m,X,log,flush=True)
    print('part',part,'ok',ok,'of',len(S[part::np]),round(time.time()-t0),'s',flush=True)
