"""Tables for the layer construction (special_layer.py).  Key (o, g, (R, Y, k)): vertices (c, h), c in Z_o,
h in H0 = Z_R x Z_5^k; edges i = 0,1: row steps in H0; i = 2: (c,h)-(c+1,h); and the a-edges (c,*)-(c+g,*), whose
digit A[c] depends on c only.  Layers 1 and 3 in each Z_5-direction agree."""
import json,time
from ortools.sat.python import cp_model
def solve(o,g,rb,tl,workers=8):
    R,Y,k=rb; n=R*5**k; md=cp_model.CpModel()
    def dec(h):
        v=[h%R]; h//=R
        for _ in range(k): v.append(h%5); h//=5
        return v
    def enc(v):
        s=0
        for j in range(k,0,-1): s=s*5+v[j]%5
        return s*R+v[0]%R
    steps=[[0]+[int(i==j) for i in range(k)] for j in range(k)]+[[y]+[0]*k for y in Y]
    new=lambda:[md.NewBoolVar('') for _ in range(10)]
    rep={}
    def var(c,h,i):
        v=dec(h); key=(c,enc([v[0]]+[1 if t==3 else t for t in v[1:]]),i)
        if key not in rep: rep[key]=new(); md.AddExactlyOne(rep[key])
        return rep[key]
    A=[new() for _ in range(o)]
    for v in A: md.AddExactlyOne(v)
    inc=[[A[i//n],A[(i//n-g)%o]] for i in range(o*n)]
    for c in range(o):
        for h in range(n):
            v=dec(h)
            for i,s in enumerate(steps):
                e=var(c,h,i); inc[c*n+h].append(e); inc[c*n+enc([a+b for a,b in zip(v,s)])].append(e)
            e=var(c,h,2); inc[c*n+h].append(e); inc[(c+1)%o*n+h].append(e)
    for L in inc:
        for a in range(5):
            s0=sum(e[2*a] for e in L); md.Add(s0==sum(e[2*a+1] for e in L)); md.Add(s0<=1)
    s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=tl; s.parameters.num_workers=workers
    r=s.Solve(md)
    if r not in (cp_model.OPTIMAL,cp_model.FEASIBLE): return s.StatusName(r),None
    dig=lambda v:str(next(d for d in range(10) if s.Value(v[d])))
    return 'OK',(''.join(map(dig,A)),''.join(dig(var(c,h,i)) for c in range(o) for h in range(n) for i in range(3)))
if __name__=="__main__":
    for key in [(5,2,(7,(1,1),0)),(5,1,(7,(1,2),0)),(3,1,(7,(1,2),0)),(3,1,(1,(),2)),(7,2,(3,(1,),1)),(13,4,(3,(1,1),0)),(11,3,(1,(),2))]:
        t=time.time(); r=solve(*key,8); print(key,r[0],r[1] and r[1][0],round(time.time()-t,1),flush=True)
