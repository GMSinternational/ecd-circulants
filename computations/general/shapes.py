"""Shapes of the r = 2 sets left by truth-mines #25 and #235 for general n.
A left set (for n large) is {a} + three jumps h1,h2,h3 of order <= 32 (one <= 16).
H = <h1,h2,h3> has odd order m, n = m q, and h_i = q x_i with X = {x1,x2,x3} in Z_m generating Z_m.
Shape = (m, X up to sign) modulo multiplication by units of Z_m."""
from math import gcd
from itertools import combinations
def order(m,x): return m//gcd(m,x)
def canon(m,X):
    best=None
    for u in range(1,m):
        if gcd(u,m)!=1: continue
        Y=tuple(sorted(min(u*x%m,(-u*x)%m) for x in X))
        if best is None or Y<best: best=Y
    return best
def shapes(M):
    out=set()
    for m in range(3,M+1,2):
        reps=range(1,(m+1)//2)
        small=[x for x in reps if order(m,x)<=32]
        for X in combinations(small,3):
            if gcd(gcd(gcd(m,X[0]),X[1]),X[2])!=1: continue
            if min(order(m,x) for x in X)>16: continue
            out.add((m,canon(m,X)))
    return out
if __name__=="__main__":
    import sys
    M=int(sys.argv[1]) if len(sys.argv)>1 else 200
    S=shapes(M)
    from collections import Counter
    c=Counter(m for m,_ in S)
    print('shapes with m <=',M,':',len(S)); print(sorted(c.items())[:40])
