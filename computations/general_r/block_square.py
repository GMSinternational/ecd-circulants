"""Search for (2s+1)-class colourings of C_m(J), |J| = 2s, whose last class is one 4-cycle (0, a, a+b, b) with a, b in J.
Every vertex off the 4-cycle sees each of the other 2s classes twice (bits 0 and 1); a vertex of the 4-cycle misses one of them.
One representative per class of connected jump sets under multiplication by units is tested with CP-SAT; every solution is rechecked.
Output: one JSON line per representative.  usage: block_square.py M SIZE SECONDS [LIMIT]"""
import json,sys
from itertools import combinations
from math import gcd
from ortools.sat.python import cp_model
def reps(m,k):
    U=[u for u in range(1,m) if gcd(u,m)==1]; seen=set()
    for J in combinations(range(1,(m+1)//2),k):
        g=m
        for j in J: g=gcd(g,j)
        if g>1 or J in seen: continue
        for u in U: seen.add(tuple(sorted(min(u*j%m,m-u*j%m) for j in J)))
        yield J
def solve(m,J,a,b,sec):
    k=len(J); M=cp_model.CpModel(); sq=[0,a,(a+b)%m,b]
    last={(a,0):0,(b,a):1,(a,b):0,(b,0):1}   # edge (j,v) -> bit; cycle 0-a-(a+b)-b-0
    x={(j,v,c):M.NewBoolVar('') for j in J for v in range(m) if (j,v) not in last for c in range(2*k)}
    for j in J:
        for v in range(m):
            if (j,v) not in last: M.AddExactlyOne(x[j,v,c] for c in range(2*k))
    for v in range(m):
        inc=[e for j in J for e in ((j,v),(j,(v-j)%m)) if e not in last]
        if v not in sq:
            for c in range(2*k): M.AddExactlyOne(x[e[0],e[1],c] for e in inc)
        else:
            assert len(inc)==2*k-2
            for c in range(k):
                s0=[x[e[0],e[1],2*c] for e in inc]; s1=[x[e[0],e[1],2*c+1] for e in inc]
                M.AddAtMostOne(s0); M.AddAtMostOne(s1); M.Add(sum(s0)==sum(s1))
    S=cp_model.CpSolver(); S.parameters.max_time_in_seconds=sec; S.parameters.num_workers=1
    st=S.Solve(M)
    if st not in (cp_model.OPTIMAL,cp_model.FEASIBLE): return S.StatusName(st)
    T=[[2*k+last[j,v] if (j,v) in last else next(c for c in range(2*k) if S.Value(x[j,v,c])) for v in range(m)] for j in J]
    for v in range(m):
        L=[T[i][v] for i in range(k)]+[T[i][(v-j)%m] for i,j in enumerate(J)]
        assert len(set(L))==2*k and all(c^1 in L for c in L) and (v in sq or max(L)<2*k)
    return T
if __name__=='__main__':
    m,k,sec=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]); lim=int(sys.argv[4]) if len(sys.argv)>4 else 10**9
    for n,J in enumerate(reps(m,k)):
        if n>=lim: break
        r='none'
        for a,b in combinations(J,2):
            r=solve(m,J,a,b,sec)
            if not isinstance(r,str): break
        print(json.dumps({'m':m,'J':J,'square':[a,b],'res':r}),flush=True)
