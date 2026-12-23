"""C_k(1,3), k odd >= 7: a local 3-class colouring whose class 2 is exactly the 4-cycle 0, 1, 4, 3 (the square {0,1,3,4}).
State of row v = digits of the edges v->v+1 and v->v+3.  If rows t..t+2 equal rows t+w..t+w+2 the block of w rows can be repeated.
Search a table for some k with a repeatable block of even length 2 or 4 (or 6), so all larger k in that residue class follow.
Output c13.json: list of {"k","t","w","d"}; d[v] = [digit of v->v+1, digit of v->v+3]."""
import json
from ortools.sat.python import cp_model
def solve(k,t=None,w=0):
    md=cp_model.CpModel(); V=[[[md.NewBoolVar('') for _ in range(6)] for _ in (0,1)] for _ in range(k)]
    for v in range(k):
        for i in (0,1): md.AddExactlyOne(V[v][i])
    for v in range(k):
        E=[V[v][0],V[(v-1)%k][0],V[v][1],V[(v-3)%k][1]]
        for c in range(3):
            s0=sum(e[2*c] for e in E); s1=sum(e[2*c+1] for e in E); md.Add(s0==s1); md.Add(s0==(1 if v in (0,1,3,4) else 0) if c==2 else s0<=1)
    if t is not None:
        for j in range(3):
            for i in (0,1):
                for x in range(6): md.Add(V[t+j][i][x]==V[t+j+w][i][x])
    s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=10; s.parameters.num_workers=2
    if s.Solve(md) not in (cp_model.OPTIMAL,cp_model.FEASIBLE): return None
    return [[next(x for x in range(6) if s.Value(V[v][i][x])) for i in (0,1)] for v in range(k)]
if __name__=="__main__":
    out=[]; k=7
    while True:
        hit=None
        for w in (2,4,6):
            for t in range(5,k-w-2):
                d=solve(k,t,w)
                if d: hit=(t,w,d); break
            if hit: break
        if hit: out.append({'k':k,'t':hit[0],'w':hit[1],'d':hit[2]}); print(k,'t',hit[0],'w',hit[1],hit[2])
        else:
            d=solve(k); print(k,'plain' if d else 'NONE'); out.append({'k':k,'t':None,'w':0,'d':d})
        w=max([o['w'] for o in out]);
        if w and all(any(o['w'] and k2>=o['k'] and (k2-o['k'])%o['w']==0 for o in out) for k2 in range(k,k+13,2)): break
        k+=2
        if k>31: break
    json.dump(out,open('c13.json','w'))
