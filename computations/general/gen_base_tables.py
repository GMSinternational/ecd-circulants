"""Search the local colourings for the 161 bases of pumped_keys.py.
Base (R, Y, k): group H0 = Z_R x Z_5^k; steps: the k unit vectors of Z_5^k and the elements Y of Z_R (3 steps in all).
Vertices (c, h), c in Z_q, h in H0; edges (c,h)-(c,h+s_i) for i = 0,1,2 and (c,h)-(c+1,h) for i = 3.
Each edge gets a digit 2k+b (class k < 5, side b).  At every vertex the numbers of (k,0) and (k,1) are equal and <= 1.
The edges from column q-1 to column 0 have digit 0.  For q = 5, columns 1 and 3 have the same digits.
In each Z_5-direction, layers 1 and 3 have the same digits.
Output: base_tables.jsonl, {"R","Y","k","q","t"}; h = (r, l_1..l_k) is numbered r + R*(l_1 + 5*l_2 + ...)."""
import json,os,sys,time
from ortools.sat.python import cp_model
from quotient_keys import keys
from pumped_keys import base
def group(R,Y,k):
    n=R*5**k
    def dec(h):
        v=[h%R]; h//=R
        for _ in range(k): v.append(h%5); h//=5
        return v
    def enc(v):
        s=0
        for j in range(k,0,-1): s=s*5+v[j]%5
        return s*R+v[0]%R
    steps=[[0]+[int(i==j) for i in range(k)] for j in range(k)]+[[y]+[0]*k for y in Y]
    return n,dec,enc,steps
def solve(R,Y,k,q,tl,workers=8):
    n,dec,enc,steps=group(R,Y,k); md=cp_model.CpModel()
    rep={}                       # identify digits that must agree
    def canon(c,h,i):
        if q==5 and c==3: c=1
        v=dec(h)
        for j in range(1,k+1):
            if v[j]==3: v[j]=1
        return (c,enc(v),i)
    def var(c,h,i):
        key=canon(c,h,i)
        if key not in rep:
            rep[key]=[md.NewBoolVar('') for _ in range(10)]; md.AddExactlyOne(rep[key])
        return rep[key]
    inc=[[] for _ in range(q*n)]
    for c in range(q):
        for h in range(n):
            v=dec(h)
            for i,s in enumerate(steps):
                e=var(c,h,i); inc[c*n+h].append(e); inc[c*n+enc([a+b for a,b in zip(v,s)])].append(e)
            e=var(c,h,3); inc[c*n+h].append(e); inc[(c+1)%q*n+h].append(e)
            if c==q-1: md.Add(e[0]==1)
    for L in inc:
        for a in range(5):
            s0=sum(e[2*a] for e in L); md.Add(s0==sum(e[2*a+1] for e in L)); md.Add(s0<=1)
    s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=tl; s.parameters.num_workers=workers
    r=s.Solve(md)
    if r not in (cp_model.OPTIMAL,cp_model.FEASIBLE): return s.StatusName(r),None
    return 'OK',''.join(str(next(d for d in range(10) if s.Value(var(c,h,i)[d]))) for c in range(q) for h in range(n) for i in range(4))
if __name__=="__main__":
    tl=float(sys.argv[1]); fn='base_tables.jsonl'; done=set()
    if os.path.exists(fn):
        for l in open(fn): r=json.loads(l); done.add((r['R'],tuple(r['Y']),r['k'],r['q']))
    B=sorted({base(m,X) for m,X in keys()},key=lambda b:(b[0]*5**b[2],b))
    t0=time.time(); fail=[]
    with open(fn,'a') as f:
        for b in B:
            for q in (3,5):
                if b+(q,) in done: continue
                t=time.time(); st,tab=solve(*b,q,tl)
                if tab: f.write(json.dumps({'R':b[0],'Y':b[1],'k':b[2],'q':q,'t':tab})+'\n'); f.flush(); print('ok',b,q,round(time.time()-t,1),flush=True)
                else: fail.append((b,q)); print('FAIL',b,q,st,flush=True)
    print('bases',len(B),'fail',fail,round(time.time()-t0),'s')
