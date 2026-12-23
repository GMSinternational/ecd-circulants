"""Step 1: all shapes (m, X): X = {x1,x2,x3} in Z_m (up to sign), each of order <= 32, at least one of order <= 16,
generating Z_m (so m = lcm of the orders), modulo multiplication by units of Z_m.
Claim (proved in the text): for n not in M = {m}, every r = 2 set left by truth-mines #25, #235 is
C_{mq}(a, qX) with (m, X) a shape, q = n/m >= 3 odd, gcd(a, q) = 1."""
from math import gcd
from itertools import combinations
import json, sys
def lcm(a,b): return a*b//gcd(a,b)
def order(m,x): return m//gcd(m,x)
ODD=list(range(3,33,2))
def ms():
    S=set()
    for a in ODD:
        for b in ODD:
            for c in ODD:
                if min(a,b,c)<=16: S.add(lcm(lcm(a,b),c))
    return sorted(S)
def gens(m):
    G=[m-1]; seen={1}; frontier=[1]
    def closure(G):
        seen={1}; st=[1]
        while st:
            x=st.pop()
            for g in G:
                y=x*g%m
                if y not in seen: seen.add(y); st.append(y)
        return len(seen)
    phi=sum(1 for k in range(1,m) if gcd(k,m)==1)
    p=2
    while closure(G)<phi:
        if gcd(p,m)==1 and all(p%d for d in range(2,int(p**.5)+1)): G.append(p)
        p+=1
    return G
def norm(m,X): return tuple(sorted(min(x%m,(-x)%m) for x in X))
def shapes_m(m):
    small=[x for x in range(1,(m+1)//2) if order(m,x)<=32]
    cand=set()
    for X in combinations(small,3):
        o=[order(m,x) for x in X]
        if min(o)>16 or lcm(lcm(o[0],o[1]),o[2])!=m: continue
        cand.add(X)
    G=gens(m); reps=[]; seen=set()
    for X in sorted(cand):
        if X in seen: continue
        reps.append(X); st=[X]; seen.add(X)
        while st:
            Y=st.pop()
            for g in G:
                Z=norm(m,[g*y for y in Y])
                if Z not in seen: seen.add(Z); st.append(Z)
    assert seen==cand
    return reps
if __name__=="__main__":
    out=[]
    for m in ms():
        R=shapes_m(m); out+= [[m,list(X)] for X in R]
    json.dump(out,open('shapes_all.json','w'))
    from collections import Counter
    print('M size',len(ms()),'max',max(ms()),'shapes',len(out))
    c=Counter(m for m,_ in out)
    for lim in (27,45,63,105,225,1000,20000): print('m <=',lim,':',sum(v for k,v in c.items() if k<=lim))
