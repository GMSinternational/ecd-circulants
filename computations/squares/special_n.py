"""Sets at n in M outside the listed column shapes.  For n in M, every remaining set contains a listed triple T
(|orders| <= 32, one <= 16).  If some such T generates a proper subgroup the set is in column form with a listed shape.
Otherwise T generates Z_n; up to units T is a shape (n, X), and a is any other jump.  List the (n, X, a) with
no listed triple of proper index, not covered by truth-mines #25, #235."""
import json
from math import gcd
from itertools import combinations
from collections import Counter
from tm_cover import tm
S=json.load(open('shapes_all.json'))
def rest(n,X):
    o=lambda x:n//gcd(n,x)
    for a in range(1,(n+1)//2):
        if a in X: continue
        J=tuple(sorted(X+[a])); ok=True
        if o(a)<=32:
            for i in range(3):
                T=[X[j] for j in range(3) if j!=i]+[a]
                if min(map(o,T))<=16 and gcd(gcd(gcd(n,T[0]),T[1]),T[2])>1: ok=False;break
        if ok and not tm(n,J): yield a
if __name__=="__main__":
    c=Counter(); col=Counter(); tot=0
    for n,X in S:
        if n<=63: continue
        k=0
        for a in rest(n,X):
            k+=1
            if any(gcd(gcd(gcd(n,p),q),a)>1 for p,q in combinations(X,2)): col['proper index with a']+=1
            else: col['all triples generate']+=1
        tot+=k; c[n]+=k
    print('n values',len([1 for v in c.values() if v]),'cases (n,X,a)',tot,dict(col)); print(sorted(c.items())[:25])
