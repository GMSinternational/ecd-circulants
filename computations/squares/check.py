"""Checks for docs/r2 (Python 3 only).  usage: check.py            all checks below
list    : up to units and signs there are 20 triples generating Z_m for m = 7, 9, 11, 13, 15: those of columns.json and (7, {1,2,3}).
columns : the tables of columns.json satisfy the assumptions of Lemma 4, and give squares as in Lemma 2 in Z_{mq} for q = 5, 7, ..., 15, all a.
seven   : the tables for (7, {1,2,3}): the local condition on C_{7q}(a, q, 2q, 3q) for q = 3, 5, ..., 21, all a with gcd(a, q) = 1.
square  : the table of Lemma 1 for d <= 9, L <= 23 and all even s.
orders  : the case analysis of Section 4, by orders, for odd 65 <= n <= 1501.
counting: Lemma 3 for all jumps with both orders > 16, n = 45, 51, 57, 63, 75, 81 (all pairs of subgroups, random jumps)."""
import json,random
from math import gcd
from itertools import combinations,combinations_with_replacement
def lcm(*a):
    r=1
    for x in a: r=r*x//gcd(r,x)
    return r
def squares_ok(d,groups):
    """groups: (p, q, [v..]).  Each pair simple with subgroup order >= 7, one square in each coset, all squares disjoint"""
    seen=set()
    for p,q,L in groups:
        g=gcd(gcd(d,p),q)
        if d//g<7 or p%d==0 or q%d==0 or (p-q)%d==0 or (p+q)%d==0 or sorted(v%g for v in L)!=list(range(g)): return False
        for v in L:
            for z in (0,p,q,p+q):
                w=(v+z)%d
                if w in seen: return False
                seen.add(w)
    return True
TAB=json.load(open('columns.json'))
def list_():
    n=0
    for m in (7,9,11,13,15):
        norm=lambda X:tuple(sorted(min(x%m,-x%m) for x in X))
        want={X for X in combinations(range(1,(m+1)//2),3) if gcd(gcd(gcd(m,X[0]),X[1]),X[2])==1}; have=set()
        for X in [(r['x1'],r['x2'],r['x3']) for r in TAB if r['m']==m]+[(1,2,3)]*(m==7):
            orb={norm([u*x for x in X]) for u in range(1,m) if gcd(u,m)==1}; assert not orb&have; have|=orb; n+=1
        assert have==want
    print('list: complete,',n,'triples')
def columns():
    k=0
    for r in TAB:
        m,x1,x2,x3=r['m'],r['x1'],r['x2'],r['x3']; e=gcd(m,x1); g=gcd(gcd(m,x2),x3); assert g==1 and len(r['S'])==e
        cells=[]
        for i,(c,y) in enumerate(r['S']): assert c in (0,1) and y%e==i; cells+=[(b,(y+z)%m) for b in (c,c+1) for z in (0,x1)]
        for c,(y,) in enumerate(r['T']): cells+=[(c,(y+z)%m) for z in (0,x2,x3,x2+x3)]
        assert len(set(cells))==4*e+12==len(cells)
        for q in range(5,16,2):
            n=m*q
            for a in range(1,n):
                if gcd(a,q)>1: continue
                h=gcd(gcd(n,a),q*x1)
                S=[next((c*a+q*y)%n for c,y in r['S'] if (c*a+q*y)%h==t) for t in range(h)]
                T=[(c*a+q*(r['T'][c][0] if c<3 else 0))%n for c in range(q)]
                assert squares_ok(n,[(a,q*x1,S),(q*x2,q*x3,T)]); k+=1
    print('columns: correct,',len(TAB),'tables,',k,'graphs')
def seven():
    T={r['q']:r['t'] for r in json.load(open('seven.json'))}; done=0
    for q in range(3,22,2):
        t=T[3 if q==3 else 5]; col=[t[28*c:28*c+28] for c in range(len(t)//28)]
        if q>=5: assert col[1]==col[3]; col=[col[0]]+[col[1],col[2]]*((q-3)//2)+[col[3],col[4]]
        assert len(col)==q and all(col[-1][4*y+3]=='0' for y in range(7)); n=7*q
        for a in range(1,n):
            if gcd(a,q)>1: continue
            at=[[] for _ in range(n)]
            for c in range(q):
                for y in range(7):
                    v=(c*a+q*y)%n
                    for i,j in enumerate((q,2*q,3*q,a)): at[v].append(col[c][4*y+i]); at[(v+j)%n].append(col[c][4*y+i])
            assert all(len(E)==8 and all(E.count(str(2*c))==E.count(str(2*c+1))<=1 for c in range(5)) for E in at); done+=1
    print('seven: correct,',done,'graphs')
def square():
    P=['503441','520033','201312','201033','201112','231300','231012']; Z=['512440','523231','120303','120231']; k=0
    def row(s,y):
        if s==0: return Z[y if y<2 else 2+y%2]
        return P[y] if y<2 else P[2+y%2] if y<s else P[4] if y==s else P[5] if y%2 else P[6]
    for d in (3,5,7,9):
        for L in range(3,24,2):
            for s in range(0,L,2):
                h=lambda x,y:int(row(s,y%L)[x if x<2 else 1 if x%2 else 2]); v=lambda x,y:int(row(s,y%L)[3+min(x,2)])
                for x in range(d):
                    for y in range(L):
                        E=[h(x,y),h(x-1,y) if x else h(d-1,y-s),v(x,y),v(x,y-1)]
                        assert all(E.count(2*c)==E.count(2*c+1)<=1 for c in range(3)) and (4 in E)==(x<2 and y<2)
                k+=1
    print('square: correct for',k,'triples (d, L, s)')
def orders():
    cnt=0
    for n in range(65,1502,2):
        D=[d for d in range(3,n+1,2) if n%d==0]; num={d:sum(gcd(i,d)==1 for i in range(d))//2 for d in D}
        for o in combinations_with_replacement(D,4):
            if lcm(*o)!=n or any(o.count(d)>num[d] for d in o): continue
            if all(min(lcm(o[0],o[i]),lcm(o[j],o[k]))<=16 for i,j,k in ((1,2,3),(2,1,3),(3,1,2))):
                cnt+=1; assert any(lcm(*t) in (7,9,11,13,15) for t in combinations(o,3)),(n,o)
    print('orders: correct for odd n = 65..1501,',cnt,'exceptional quadruples of orders')
def counting():
    rng=random.Random(1); k=0
    for n in (45,51,57,63,75,81):
        H=range(1,(n+1)//2); by={}
        for p,q in combinations(H,2):
            g=gcd(gcd(n,p),q)
            if n//g>16: by.setdefault(g,[]).append((p,q))
        for g in by:
            for h in by:
                if g>h: continue
                for _ in range(300):
                    (p,q),(s,t)=rng.choice(by[g]),rng.choice(by[h]); S=set((v+z)%n for v in range(g) for z in (0,p,q,p+q)); W=[]
                    for j in range(h): W.append(next(w for w in range(j,n,h) if not {(w+z)%n for z in (0,s,t,s+t)}&S))
                    assert squares_ok(n,[(p,q,list(range(g))),(s,t,W)]); k+=1
    print('counting: correct in',k,'examples')
if __name__=="__main__":
    list_(); columns(); seven(); square(); orders(); counting()
