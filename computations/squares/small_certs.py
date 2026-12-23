"""Certificates for representatives (up to units) of the exceptional sets of degree 8 with n <= 45: the sets with no split into two pairs
that both generate subgroups of order > 16 and no three jumps generating a subgroup of order 7, 9, 11, 13, 15 and index >= 5.
usage: small_certs.py computations/certs/r2_n9_63.jsonl EcdCirculants/Instances"""
from math import gcd,prod
from itertools import combinations
from collections import Counter
import json,sys
def exceptional():
    for n in range(9,64,2):
        for J in combinations(range(1,(n+1)//2),4):
            if gcd(n,*J)>1: continue
            a,b,c,e=J
            if any(n//gcd(n,*p)>16 and n//gcd(n,*q)>16 for p,q in (((a,b),(c,e)),((a,c),(b,e)),((a,e),(b,c)))): continue
            if any(n//gcd(n,*T) in (7,9,11,13,15) and gcd(n,*T)>=5 for T in combinations(J,3)): continue
            yield n,J
orbit=lambda n,J:{tuple(sorted(min(u*j%n,-u*j%n) for j in J)) for u in range(1,n) if gcd(u,n)==1}
R={}
for l in open(sys.argv[1]):
    r=json.loads(l)
    if r['n']<=45: R[r['n'],tuple(sorted(r['J']))]=(r['J'],[int(x) for x in r['cert']])
seen=set(); reps=[]; E=list(exceptional())
for n,J in E:
    if (n,J) in seen: continue
    O=orbit(n,J); seen|={(n,K) for K in O}
    K=next(K for K in sorted(O) if (n,K) in R); reps.append((n,)+R[n,K])
print(len(E),'sets',len(reps),'representatives',sorted(Counter(r[0] for r in reps).items()))
out=[f"  ({n}, [{', '.join(map(str,J))}],\n    ["+",\n     ".join(map(hex,rows))+"])" for n,J,rows in reps]
parts=[out[i:i+30] for i in range(0,len(out),30)]
open(sys.argv[2]+'/SmallCerts.lean','w',encoding='utf8',newline='\n').write('''/-!
# Certificates for the exceptional sets of degree 8 with `n ≤ 45`

Data for `EcdCirculants/Instances/SmallEight.lean`, one entry for each class under multiplication by
units, selected by `computations/squares/small_certs.py` from the certificates of v0.5.0.  The
format is that of `EcdCirculants/Cert.lean`: the order, the jumps, the packed rows of colours.
-/

namespace EcdCirculants

'''+"\n\n".join(f"/-- Certificates, part {i+1}. -/\ndef smallCerts{i+1} : List (Nat × List Nat × List Nat) := [\n"+",\n".join(p)+"\n]" for i,p in enumerate(parts))+"\n\nend EcdCirculants\n")
print('parts',len(parts))
