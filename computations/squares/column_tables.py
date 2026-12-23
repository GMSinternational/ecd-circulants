"""tables for every triple x1<x2<x3 <= (m-1)/2 generating Z_m, m in 7,9,11,13,15: column types 0,1,2,3; adjacent (type,prev): (1,0),(2,1),(1,2),(3,1); wrap digit 0"""
from ortools.sat.python import cp_model
from itertools import combinations
from math import gcd
import json,sys,time
def solve(m,X,tl=30):
    md=cp_model.CpModel(); V={}
    for k in range(4):
        for y in range(m):
            for i in range(4):
                V[k,y,i]=[md.NewBoolVar('') for _ in range(10)]; md.AddExactlyOne(V[k,y,i])
    for y in range(m): md.Add(V[3,y,3][0]==1)
    for k,p in ((0,3),(1,0),(2,1),(1,2),(3,1)):
        for y in range(m):
            E=[V[k,y,i] for i in range(4)]+[V[k,(y-X[i])%m,i] for i in range(3)]+[V[p,y,3]]
            for c in range(5):
                a=sum(e[2*c] for e in E); md.Add(a==sum(e[2*c+1] for e in E)); md.Add(a<=1)
    s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=tl; s.parameters.num_workers=4
    if s.Solve(md) not in (2,4): return None
    return [[[next(d for d in range(10) if s.Value(V[k,y,i][d])) for i in range(4)] for y in range(m)] for k in range(4)]
out=[]; t0=time.time()
for m in (7,9,11,13,15):
    for X in combinations(range(1,(m+1)//2),3):
        if gcd(gcd(gcd(m,X[0]),X[1]),X[2])>1: continue
        r=solve(m,X); 
        if r is None: print('FAIL',m,X)
        else: out.append((m,X,r))
json.dump(out,open(sys.argv[1]+'/cols.json','w')); print(len(out),round(time.time()-t0))
