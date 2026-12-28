"""Eight jumps: which multisets of orders are left by sufficient conditions that only use the orders?  (exploration, not part of a proof)
Choose 2 s jumps (s = 0, 1, 2, 3) that generate the subgroup of order m, n = q m; they have the property AvoidsTwo.  Split the others into
pairs of indices h_i.  Modulo q the 4-cycles of a pair form h_i / g_i copies of four intervals of length g_i = gcd(h_i, q).  Two copies can be
kept apart by a shift if 16 (g_i + g_j) <= q; for several copies the numbers are added.  Fewer than q / 2 classes may be met.
s = 0: q = n, and the last class needs fewer than n / 2 vertices.
usage: types_r4.py n_min n_max"""
import sys,time
from math import gcd,lcm
from itertools import combinations,combinations_with_replacement as cwr
from collections import Counter
from functools import lru_cache
def phi2(o): return sum(1 for k in range(1,o//2+1) if gcd(k,o)==1)
def pairings(k):
    if not k: yield (); return
    for i in range(1,len(k)):
        for r in pairings(k[1:i]+k[i+1:]): yield ((k[0],k[i]),)+r
def fits(q,hs):
    if 8*sum(hs)>=q: return False
    c=[]
    for h in hs: g=gcd(h,q); c+=[g]*(h//g)
    c.sort()
    for i in range(1,len(c)):
        if 16*sum(c[i]+c[j]-1 for j in range(i))>=q: return False
    return True
def ok(n,t):
    seen=set()
    for s in (0,3,2,1):
        for S in combinations(range(8),2*s):
            m=lcm(1,*(t[i] for i in S)); q=n//m
            if s and (m<7 or q<9): continue
            R=tuple(sorted(t[i] for i in range(8) if i not in S))
            if (m,R) in seen: continue
            seen.add((m,R))
            for M in pairings(R):
                k=[lcm(a,b) for a,b in M]
                if min(k)>=7 and fits(q,[n//x for x in k]): return True
    return False
def left(n):
    D=[d for d in range(3,n+1,2) if n%d==0]; cap={d:phi2(d) if d<17 else 8 for d in D}; r=[]; tot=0
    for t in cwr(D,8):
        if any(k>cap[o] for o,k in Counter(t).items()) or lcm(*t)!=n: continue
        tot+=1
        # at least four orders >= 65: pair them with the others
        if t[4]>=65: continue
        if not ok(n,t): r.append(t)
    return n,tot,r
if __name__=='__main__':
    from multiprocessing import Pool
    a,b=map(int,sys.argv[1:3]); s=time.time()
    ns=[n for n in range(a|1,b+1,2) if len([d for d in range(3,n+1,2) if n%d==0])<=int(sys.argv[3])]
    with Pool(3) as p:
        T=0
        for n,tot,r in p.imap(left,ns):
            T+=len(r)
            if r: print(n,tot,len(r),r[:2],flush=True)
    print('n',len(ns),'left',T,round(time.time()-s))
