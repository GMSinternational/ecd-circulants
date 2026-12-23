"""Test of the reduction itself: for odd n, list every connected set of four jumps not covered by truth-mines #25/#235 directly
(no shapes, no columns), and look for a square packing in Z_n or a quotient.  The sets without one should be exactly those
containing {n/7, 2n/7, 3n/7}.  usage: crosscheck.py N [N ...]"""
import sys
from math import gcd
from itertools import combinations
from square_special import case
from tm_cover import tm
for n in map(int,sys.argv[1:]):
    o=[0]+[n//gcd(n,x) for x in range(1,(n+1)//2)]
    small=[x for x in range(1,len(o)) if o[x]<=32]; tot=packed=seven=0; other=[]; seen=set()
    for T in combinations(small,3):
        for a in range(1,len(o)):
            J=tuple(sorted({*T,a}))
            if len(J)<4 or J in seen: continue
            seen.add(J)
            if gcd(gcd(gcd(gcd(n,J[0]),J[1]),J[2]),J[3])>1 or tm(n,J): continue
            tot+=1
            if case(n,list(J)): packed+=1
            elif n%7==0 and {n//7,2*n//7,3*n//7}<=set(J): seven+=1
            else: other.append(J)
    print(n,'remaining',tot,'packed',packed,'contain {n/7,2n/7,3n/7}',seven,'other',len(other),other[:5],flush=True)
