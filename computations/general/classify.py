"""Classify the r = 2 sets left by truth-mines at given n: does some choice of 3 jumps lie in a proper subgroup H
of order m with q = n/m >= 5 (column-bundle form), q = 3, or neither?"""
from math import gcd
from itertools import combinations
from tm_cover import tm, connected
def kind(n,J):
    best=None
    for i in range(4):
        h=[J[k] for k in range(4) if k!=i]; a=J[i]
        g=n
        for x in h: g=gcd(g,x)
        q=g; m=n//q        # H = qZ_n has order m
        if q>1 and gcd(a,q)==1:
            k='q>=5' if q>=5 else 'q=3'
            if best is None or k=='q>=5': best=k
    return best or 'other'
if __name__=="__main__":
    from collections import Counter
    for n in range(65,107,2):
        if all(n%p for p in range(3,int(n**.5)+1,2)): continue
        L=[J for J in combinations(range(1,(n+1)//2),4) if connected(n,J) and not tm(n,J)]
        print(n,len(L),dict(Counter(kind(n,J) for J in L)),flush=True)
