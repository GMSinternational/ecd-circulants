"""r = 3, six orders <= 31, sets left by the theorems (large_r3.py): can the 4-cycles be placed?  One random connected jump set per multiset of
orders with n > 43.  Splits: three pairs of order >= 7, or 4 jumps of order 9..31 and a pair of order >= 7.  Blocks are placed coset by coset, the
smallest subgroup last, choosing at random among the free translates (several restarts).  The square of a 4-set is taken from any two of its jumps
that generate at least 7 elements; that a colouring with this square exists is assumed.  A test, not a proof.  usage: left_r3.py PART PARTS SEED"""
import random,sys
from math import lcm,gcd
from itertools import combinations,combinations_with_replacement as cwr
from collections import Counter
from residual_r3 import PM,phi
part,parts,seed=map(int,sys.argv[1:]); rng=random.Random(seed)
O=range(3,32,2); cap={o:phi(o)//2 for o in O}; T=[]
for t in cwr(O,6):
    if any(k>cap[o] for o,k in Counter(t).items()): continue
    n=lcm(*t)
    if n<=43 or any(all(lcm(t[a],t[b])>32 for a,b in M) for M in PM): continue
    for c in combinations(range(6),2):
        m=lcm(*(t[i] for i in range(6) if i not in c)); k=lcm(t[c[0]],t[c[1]]); h=n//k; q=n//m
        if (17<=m<=31 and k>16) or (9<=m<=15 and q>1 and q>16*(h-1)): break
    else: T.append(t)
def place(n,blocks):
    used=set()
    for k,(a,b) in sorted(blocks,key=lambda x:-x[0]):
        g=n//k; new=[]
        for v in range(g):
            z=[0,a,(a+b)%n,b]; s=list(range(v,n,g)); rng.shuffle(s)
            p=next((p for p in s if not any((p+x)%n in used for x in z)),None)
            if p is None: return False
            new+=[(p+x)%n for x in z]
        used|=set(new)
    return True
bad=[]; small=[]; cnt=0
for i,t in enumerate(T):
    if i%parts!=part: continue
    n=lcm(*t); J=[]; cnt+=1
    for o in t: J.append(rng.choice([n//o*u for u in range(1,(o+1)//2) if gcd(u,o)==1 and n//o*u not in J]))
    ordr=lambda x:lcm(*(t[J.index(y)] for y in x)); S=[]
    for M in PM:
        B=[(J[a],J[b]) for a,b in M]
        if min(map(ordr,B))>=7: S.append([(ordr(p),p) for p in B])
    for c in combinations(J,2):
        L=[x for x in J if x not in c]; m=ordr(L)
        if 9<=m<=31 and ordr(c)>=7:
            S+=[[(m,p),(ordr(c),c)] for p in combinations(L,2)]
    S=[s for s in S if sum(4/k for k,_ in s)<=1]; rng.shuffle(S)
    if not any(place(n,s) for _ in range(6) for s in S[:60]): (small if not S else bad).append((n,t,J))
print('part',part,'types',cnt,'not placed',len(bad),'no split',len(small),bad[:6],small[:6])
