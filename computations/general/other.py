"""For n in M: count r = 2 sets left by truth-mines that are not in column form for any choice of three jumps."""
from math import gcd
from itertools import combinations
from tm_cover import tm, connected
import shapes_all as S
def colform(n,J):
    for i in range(4):
        a=J[i]; g=n
        for k in range(4):
            if k!=i: g=gcd(g,J[k])
        if g>1 and gcd(a,g)==1: return True
    return False
def left_sets(n):
    small=[x for x in range(1,(n+1)//2) if n//gcd(n,x)<=32]
    out=set()
    for T in combinations(small,3):
        for a in range(1,(n+1)//2):
            if a in T: continue
            J=tuple(sorted(T+(a,)))
            if J in out: continue
            if connected(n,J) and not tm(n,J): out.add(J)
    return out
if __name__=="__main__":
    import sys
    for n in [m for m in S.ms() if 63<m<=int(sys.argv[1])]:
        L=left_sets(n); O=[J for J in L if not colform(n,J)]
        print(n,len(L),'not column form:',len(O),O[:2],flush=True)
