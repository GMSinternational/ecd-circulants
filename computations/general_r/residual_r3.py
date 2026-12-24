"""Connected sets of 6 jumps (r = 3) of odd order n that remain after the theorems that place 4-cycles.
A set of jumps generates the subgroup whose order is the lcm of the orders of the jumps, so everything depends on the multiset of orders.
known : truth-mines #235 for pairs (circulant_4r_paired_blocks_ecdIndex): widths d_i = n / k_i, some G with 32 G < n and
        (G | n and all d_i | G) or all 2 d_i <= G
pairs : ecdIndexEq_of_pair_orders, all three pairs of order > 32
block : ecdIndexEq_of_block_and_pair, 4 jumps of order 17..MAXM (assuming that every such 4-set has a colouring with one 4-cycle), pair > 16
quad  : ecdIndexEq_of_small_quadruple, 4 jumps of order m = 9, 11, 13, 15, and the pair generates everything
conn  : ecdIndexEq_of_block_and_connected_pair, the same with 4 jumps of order 17..MAXM (same assumption as in block)
        The rules are tried in the order known, pairs, quad, block, conn; block and conn are not proved, except for the 4-sets with a table.
usage: residual_r3.py MAXM n1 n2 ..."""
import sys
from math import lcm,comb,gcd
from itertools import combinations,combinations_with_replacement as cwr
from collections import Counter
def phi(o): return sum(gcd(i,o)==1 for i in range(1,o+1))
idx=range(6)
PM=[((0,a),tuple(c),tuple(x for x in idx if x not in (0,a)+tuple(c))) for a in range(1,6)
    for c in combinations([x for x in idx if x not in (0,a)],2) if c[0]==min(x for x in idx if x not in (0,a))]
assert len(PM)==15
PAIRS=list(combinations(idx,2))
def main(maxm,n):
    D=[d for d in range(3,n+1,2) if n%d==0]; cap={d:phi(d)//2 for d in D}; tot=Counter(); types=Counter()
    divs=[G for G in range(1,n) if n%G==0 and 32*G<n]; Gm=(n-1)//32
    for O in cwr(D,6):
        if lcm(*O)!=n: continue
        C=Counter(O); w=1
        for d,k in C.items(): w*=comb(cap[d],k)
        if not w: continue
        tot['all']+=w
        L={p:lcm(O[p[0]],O[p[1]]) for p in PAIRS}
        kn=pr=False
        for M in PM:
            k=[L[p] for p in M]
            if min(k)>32: pr=True
            w_=[n//x for x in k]
            if 2*max(w_)<=Gm or any(all(G%x==0 for x in w_) for G in divs): kn=True; break
        if kn: tot['known']+=w; continue
        if pr: tot['pairs']+=w; continue
        def rest(p): return lcm(*(O[i] for i in idx if i not in p))
        if n>15 and any(L[p]==n and 9<=rest(p)<=15 for p in PAIRS): tot['quad']+=w; continue
        if any(L[p]>16 and 17<=lcm(*(O[i] for i in idx if i not in p))<=maxm for p in PAIRS): tot['block']+=w; continue
        if any(L[p]==n and 17<=rest(p)<=min(maxm,n-1) for p in PAIRS): tot['conn']+=w; continue
        tot['left']+=w; types[O]+=w
    print(n,dict(tot),'left types',len(types),types.most_common(4),flush=True)
if __name__=='__main__':
    for n in map(int,sys.argv[2:]): main(int(sys.argv[1]),n)
