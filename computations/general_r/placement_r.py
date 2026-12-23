"""Placement of the third classes for r pairs (test of a lemma, not a proof).
Pairs i = 1..r with subgroups of index g_1 <= ... <= g_r and order k_i = n / g_i.  Pair i has one square in each coset of its subgroup.
Pairs 1..r-1: squares at t_i + v, 0 <= v < g_i, with one shift t_i for the pair.  Pair i excludes at most 16 (g_i + g_j - 1) shifts for
each j < i, so t_i exists if k_{r-1} >= 32 (r - 2).  Pair r: each coset contains at most 4 points of every earlier pair, so its squares can
be chosen coset by coset if k_r > 16 (r - 1).  The script draws random pairs with these orders, places them greedily and checks the result.
It prints the largest share of excluded choices, and how many samples are outside the conditions of truth-mines #25 and #235.
usage: placement_r.py R SAMPLES SEED"""
import random,sys
from math import gcd
R,N,seed=map(int,sys.argv[1:]); rng=random.Random(seed); ok=new=0; w1=w2=0.0
NS=[n for n in range(105,2400,2) if sum(n%p==0 for p in (3,5,7,11,13))>=3]
while ok<N:
    n=rng.choice(NS); H=(n-1)//2; o=lambda x:n//gcd(n,x)
    small=[x for x in range(1,H+1) if o(x)<=16*(R-1)]
    if len(small)<2*R: continue
    J=rng.sample(small,2*R-1)+[rng.randrange(1,H+1)]
    if len(set(J))<2*R: continue
    P=sorted(((gcd(gcd(n,J[2*i]),J[2*i+1]),J[2*i],J[2*i+1]) for i in range(R)))
    if n//P[-1][0]<=16*(R-1) or n//P[-2][0]<32*(R-2): continue
    used=set()
    for g,p,q in P[:-1]:
        B=[(v+z)%n for v in range(g) for z in (0,p,q,p+q)]; assert len(set(B))==4*g
        good=[t for t in range(n) if not any((b+t)%n in used for b in B)]; assert good; w1=max(w1,1-len(good)/n)
        t=rng.choice(good); used|={(b+t)%n for b in B}
    g,p,q=P[-1]; last=set()
    for c in range(g):
        good=[v for v in range(c,n,g) if not {(v+z)%n for z in (0,p,q,p+q)}&used]; assert good; w2=max(w2,1-len(good)*g/n); last|={(good[0]+z)%n for z in (0,p,q,p+q)}
    assert len(last)==4*g and not last&used
    ok+=1; big=[o(x) for x in J]
    if not (all(x>16*(R-1) for x in big) or sum(x>32*(R-1) for x in big)>=R) and any(g>1 for g,_,_ in P): new+=1
print('r',R,'samples',ok,'all placed; largest excluded share: shifts',round(w1,2),'last pair',round(w2,2),'; outside #235 for this split:',new)
