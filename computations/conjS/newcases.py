# r=3: among 6-sets of unit jumps in [1,(n-1)/2], fraction with NO pairing satisfying Theorem 3's parity condition.
import random, sys
from math import gcd
def ok(a,b,n):
    s=b*pow(a,-1,n)%n; t=a*pow(b,-1,n)%n
    return s%2==t%2
def pairings(xs):
    if not xs: yield []; return
    a=xs[0]
    for i in range(1,len(xs)):
        for p in pairings(xs[1:i]+xs[i+1:]): yield [(a,xs[i])]+p
random.seed(1)
N=int(sys.argv[1]) if len(sys.argv)>1 else 3000
for n in range(45,73,2):
    U=[j for j in range(1,(n-1)//2+1) if gcd(j,n)==1]
    if len(U)<6: continue
    bad=0
    for _ in range(N):
        J=random.sample(U,6)
        if not any(all(ok(a,b,n) for a,b in p) for p in pairings(J)): bad+=1
    print(n,len(U),f"{bad/N:.3f}")
