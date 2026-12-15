"""independent check of K=2 table for C_3 x C_d, then via CRT on C_{3d}(3,d) itself (3 not | d)."""
from math import gcd
T={('L',0):([5,5,1],[4,3,2]),('L',1):([3,1,3],[4,0,2]),('R',0):([3,2,0],[1,3,2]),('R',1):([0,0,1],[1,2,3]),
   ('M',0):([2,3,0],[0,2,1]),('M',1):([3,1,3],[0,2,1])}
K=2
def typ(x,d):
    if x<K: return ('L',x)
    if x>=d-K: return ('R',d-1-x)
    return ('M',x%2)
def colouring(d):
    """edges of C_{3d}(3,d) with colours, via phi(y,t) = vertex with v = 3*y*? : use v ≡ t*d*(d^-1 mod 3)... simply v = (3y + d*t*s) mod 3d"""
    n=3*d; s=pow(d,-1,3)  # d*s ≡ 1 mod 3
    # phi(y,t): v ≡ t (mod 3) and v ≡ 3y (mod d)
    inv3=pow(3,-1,d)
    def phi(y,t):
        return next(v for v in range((3*y)%d, n, d) if v%3==t%3)
    col={}
    for y in range(d):
        for t in range(3):
            a,b=T[typ(y,d)]
            for w,c in ((phi((y+1)%d,t),a[t]),(phi(y,(t+1)%3),b[t])):
                e=frozenset((phi(y,t),w)); assert e not in col; col[e]=c
    return n,col,phi
def check(d):
    n,col,phi=colouring(d)
    J={3,d}
    for e in col:
        u,w=tuple(e); diff=(u-w)%n
        if min(diff,n-diff) not in J: return 'not an edge of C(3,d)'
    if len(col)!=2*n: return 'count'
    adj={v:[] for v in range(n)}
    for e,c in col.items():
        u,w=tuple(e); adj[u].append(c); adj[w].append(c)
    for v in range(n):
        for i in range(3):
            k=[c for c in adj[v] if c//2==i]
            if len(k) not in (0,2) or (len(k)==2 and k[0]==k[1]): return 'local'
    sq={phi(0,0),phi(1,0),phi(1,1),phi(0,1)}
    S2={x for e,c in col.items() if c>=4 for x in e}
    if S2!=sq or sum(1 for c in col.values() if c>=4)!=4: return 'class2'
    return 'ok', sorted(sq)
print([ (d,check(d)) for d in range(5,203,2) if d%3 and check(d)[0]!='ok'])
print('example', 3*7, check(7), 3*25, check(25))
