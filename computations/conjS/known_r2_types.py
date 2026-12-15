"""classify the r=2 sets not covered (swap variant) by known_r2.py: L3 = contains n/3, D = every pairing has a disconnected pair."""
import sys
from math import gcd
from itertools import combinations
from known_r2 import isprime, vex, thm1
def pairings(J):
    a,b,c,d=J
    return (((a,b),(c,d)),((a,c),(b,d)),((a,d),(b,c)))
for n in range(int(sys.argv[1]), int(sys.argv[2])+1, 2):
    if isprime(n): continue
    h=(n-1)//2; cnt={}; ex={}
    for J in combinations(range(1,h+1),4):
        g=n
        for j in J: g=gcd(g,j)
        if g!=1 or all(gcd(n,j)==1 for j in J) or thm1(n,J) or vex(n,J,True): continue
        L3 = n%3==0 and n//3 in J
        D = all(any(gcd(n,gcd(p,q))>1 for p,q in P) for P in pairings(J))
        k=("L3" if L3 else "")+("D" if D else "")
        if not k: k="other"
        cnt[k]=cnt.get(k,0)+1; ex.setdefault(k,J)
    print(n,cnt,ex,flush=True)
