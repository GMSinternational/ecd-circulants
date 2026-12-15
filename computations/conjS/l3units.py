"""L3-only uncovered sets: fraction where some pairing = (pair containing n/3, connected) + (unit pair)."""
import sys
from math import gcd
from itertools import combinations
from known_r2 import isprime, vex, thm1
def pairings(J):
    a,b,c,d=J
    return (((a,b),(c,d)),((a,c),(b,d)),((a,d),(b,c)))
for n in [int(x) for x in sys.argv[1:]]:
    h=(n-1)//2; tot=ok=0; ex=None
    for J in combinations(range(1,h+1),4):
        g=n
        for j in J: g=gcd(g,j)
        if g!=1 or all(gcd(n,j)==1 for j in J) or thm1(n,J) or vex(n,J,True) or n//3 not in J: continue
        tot+=1
        good=False
        for P in pairings(J):
            P3=[pq for pq in P if n//3 in pq]; Po=[pq for pq in P if n//3 not in pq]
            p,q=P3[0]; a,b=Po[0]
            if gcd(n,gcd(p,q))==1 and gcd(n,a)==1 and gcd(n,b)==1: good=True
        if good: ok+=1
        elif ex is None: ex=J
    print(n,'L3 uncovered',tot,'unit+L3 pairing',ok,'example not',ex,flush=True)
