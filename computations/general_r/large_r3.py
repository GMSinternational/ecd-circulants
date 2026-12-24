"""r = 3, all odd n: which multisets of orders are left by the theorems about blocks, and for which n?  (Orders as in residual_r3.py.)
Rules: three pairs of order > 32; 4 jumps of order 17..31 and a pair of order > 16; 4 jumps of order 9..15 with q = n/m > 1 and a pair of index h
with q > 16 (h-1).  If at least three orders exceed 32 the first rule applies.  Otherwise at most two orders exceed 32; a large order only matters
through n, so the number of multisets of small orders is finite.
Part 1: six orders <= 31.  Part 2: four or five orders <= 31 and one or two larger ones: checks the claim that some four small orders have lcm
m in 9..31, so that only sets with m <= 15 and q <= 16 (h-1) can be left."""
from math import lcm,gcd
from itertools import combinations,combinations_with_replacement as cwr
from collections import Counter
from residual_r3 import PM,phi
O=range(3,32,2); cap={o:phi(o)//2 for o in O}
ok=lambda t: all(k<=cap[o] for o,k in Counter(t).items())
left=Counter(); mx={}
for t in cwr(O,6):
    if not ok(t): continue
    n=lcm(*t)
    if any(all(lcm(t[a],t[b])>32 for a,b in M) for M in PM): continue
    good=False
    for c in combinations(range(6),2):
        m=lcm(*(t[i] for i in range(6) if i not in c)); k=lcm(t[c[0]],t[c[1]]); h=n//k; q=n//m
        if (17<=m<=31 and k>16) or (9<=m<=15 and q>1 and q>16*(h-1)): good=True; break
    if not good: left[n]+=1; mx[n]=t
print('six small orders: multisets left',sum(left.values()),'values of n',len(left),'largest',sorted(left)[-6:],[mx[n] for n in sorted(left)[-3:]])
bad4=[t for t in cwr(O,4) if ok(t) and not lcm(t[0],t[1])>32 and all(lcm(a,b)<=32 for a,b in combinations(t,2)) and not 9<=lcm(*t)<=31]
print('four small orders, all pairs small, lcm outside 9..31:',bad4)
bad5=[]
for t in cwr(O,5):
    if not ok(t): continue
    if any(all(lcm(t[M[0]],t[M[1]])>32 for M in ((a,b),(c,d))) for a,b,c,d in [(p[0],p[1],r[0],r[1]) for p in combinations(range(5),2) for r in combinations([x for x in range(5) if x not in p],2)]): continue
    if not any(all(lcm(a,b)<=32 for a,b in combinations(s,2)) for s in combinations(t,4)): bad5.append(t)
print('five small orders without two disjoint large pairs and without four pairwise small:',bad5)
