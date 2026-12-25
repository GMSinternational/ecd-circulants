"""Writes EcdCirculants/Instances/Pack{A..H,Easy}.lean: for every odd n from 17 to 465 and n = 945, the classes of orders of six
jumps for which first fit places the 4-cycles (packOK, pack3OK in Lean), such that every multiset of six orders is covered.
A class (o1, o2, o3, o4, m) stands for pairs of orders (o1, o2), (o3, o4) and a last pair that generates the subgroup of order m.
usage: pack_table.py OUTDIR   (about two minutes on 7 processes)"""
import sys,time
from math import gcd,lcm,comb
from itertools import combinations,combinations_with_replacement as cwr,permutations,product
from collections import Counter
from multiprocessing import Pool
# mirrors packOK and classOK in Lean
def pack(n,q,m,a,b,c,d):
    D=(m-1)//4; occ=0; cnt=[0]*q; tries=0
    for x,y in ((a,b),(c,d)):
        h=gcd(gcd(n,x),y); k=n//h; sq=(0,x,x+y,y)
        for v in range(h-1,-1,-1):
            for t in range(k):
                tries+=1; p=[(v+h*t+z)%n for z in sq]
                if any(occ>>u&1 for u in p): continue
                for u in p: cnt[u%q]+=1
                if any(cnt[u%q]>D for u in p):
                    for u in p: cnt[u%q]-=1
                    continue
                for u in p: occ|=1<<u
                break
            else: return 0
    return tries
def jl(n,o): return [k*(n//o) for k in range(1,o//2+1) if gcd(k,o)==1]
def cls(n,K,st=None,lim=1e9):
    o1,o2,o3,o4,m=K; a=n//o1; conf=tr=0
    for b in jl(n,o2):
        if b==a: continue
        for c in jl(n,o3):
            if c in (a,b): continue
            for d in jl(n,o4):
                if d in (a,b,c) or (o3==o4 and d<c): continue
                r=pack(n,n//m,m,a,b,c,d); conf+=1; tr+=r
                if not r: return None
    return conf,tr
def types(n):
    D=[d for d in range(3,n+1,2) if n%d==0]; cap={d:len(jl(n,d)) for d in D}
    for t in cwr(D,6):
        if lcm(*t)!=n or any(k>cap[o] for o,k in Counter(t).items()): continue
        yield t
PM=[((0,a),c,tuple(x for x in range(6) if x not in (0,a)+c)) for a in range(1,6) for c in combinations([x for x in range(1,6) if x!=a],2) if c[0]==min(x for x in range(1,6) if x!=a)]
def easy(n,t):
    if any(all(lcm(t[a],t[b])>32 for a,b in M) for M in PM): return True
    for c in combinations(range(6),2):
        m=lcm(*(t[i] for i in range(6) if i not in c)); k=lcm(t[c[0]],t[c[1]]); h=n//k; q=n//m
        if m<=31 and ((17<=m and k>16) or (9<=m<n and k>=7 and 3*(h-1)<q)): return True
    return False
def run(n,lim):
    st=time.time(); memo={}; T=[t for t in types(n) if not easy(n,t)]
    opt={}
    for t in T:
        S=set()
        for M in PM:
            for i in range(3):
                m=lcm(t[M[i][0]],t[M[i][1]])
                if m<7: continue
                R=[tuple(sorted((t[a],t[b]),reverse=True)) for j,(a,b) in enumerate(M) if j!=i]
                if min(lcm(*p) for p in R)<7: continue
                for x,y in (R,R[::-1]): S.add((*x,*y,m))
        opt[t]=S
    # greedy: classes that serve the most types first
    left=set(T); used=[]; fail=0
    order=Counter(k for t in T for k in opt[t])
    size=lambda K:len(jl(n,K[1]))*len(jl(n,K[2]))*len(jl(n,K[3]))
    while left:
        order=Counter(k for t in left for k in opt[t] if memo.get(k,1) is not None)
        if not order: break
        K=max(order,key=lambda k:(order[k]/size(k),k))
        if K not in memo: memo[K]=cls(n,K)
        if memo[K] is None: continue
        used.append((K,memo[K])); left={t for t in left if K not in opt[t]}
        if time.time()-st>lim: return n,len(T),'timeout',len(left)
    raw=0
    for t in left:
        w=1
        for o,k in Counter(t).items(): w*=comb(len(jl(n,o)),k)
        raw+=w
    return dict(n=n,types=len(T),left=sorted(left),rawleft=raw,classes=[k for k,_ in used],conf=sum(v[0] for _,v in used),tries=sum(v[1] for _,v in used),sec=round(time.time()-st,1))
# mirrors pack3OK in Lean
def pack3(n,P):
    occ=0
    for x,y in P:
        h=gcd(gcd(n,x),y); k=n//h; sq=(0,x,x+y,y)
        for v in range(h-1,-1,-1):
            for t in range(k):
                p=[(v+h*t+z)%n for z in sq]
                if any(occ>>u&1 for u in p): continue
                for u in p: occ|=1<<u
                break
            else: return False
    return True
def ok6(n,o):
    a=n//o[0]; c=0
    if any(lcm(o[i],o[i+1])<7 for i in (0,2,4)): return 0
    for b in jl(n,o[1]):
        for x in product(*(jl(n,q) for q in o[2:])):
            J=(a,b)+x
            if len(set(J))<6 or (o[2]==o[3] and J[3]<J[2]) or (o[4]==o[5] and J[5]<J[4]): continue
            c+=1
            if not pack3(n,[J[:2],J[2:4],J[4:]]): return 0
    return c
def perms_for(n,o):
    """fewest arrangements ps (greedy) so that every normalised J passes with one of them"""
    a=n//o[0]; Js=[]
    for x in product(*(jl(n,q) for q in o[1:])):
        J=(a,)+x
        if len(set(J))==6: Js.append(J)
    cand=[]
    for M in PM:
        for Q in permutations(M):
            p=sum(Q,()); cand.append(p)
    left=Js; ps=[]
    ok={}
    def t(J,p):
        P=[(J[p[0]],J[p[1]]),(J[p[2]],J[p[3]]),(J[p[4]],J[p[5]])]
        return all(n//gcd(gcd(n,x),y)>=7 for x,y in P) and pack3(n,P)
    while left:
        smp=left[::max(1,len(left)//40)]
        best=max(cand,key=lambda p:sum(bool(t(J,p)) for J in smp))
        nl=[J for J in left if not t(J,best)]
        if len(nl)==len(left): return None
        ps.append(best); left=nl
    return ps,len(Js)
def table(n):
    """classes for packOK, and entries (orders, arrangement, arrangements of the jumps) for pack3OK"""
    r=run(n,1e9); H=[]
    for t in r['left']:
        best=None
        for o in sorted(set(permutations(t))):
            c=ok6(n,o)
            if c and (best is None or c<best[0]): best=(c,o)
        if best: o,ps=best[1],[tuple(range(6))]
        else:   # several arrangements are needed
            best=None
            for q in sorted(set(t)):
                rest=list(t); rest.remove(q); o1=[q]+rest; x=perms_for(n,o1)
                if x and (best is None or x[1]<best[1][1]): best=(o1,x)
            o,ps=best[0],best[1][0]
        used=[]
        for v in o: used.append(next(i for i in range(6) if t[i]==v and i not in used))
        H.append((t,used,ps))
    return n,(r['classes'],H,(r['conf'],r['tries']))
l=lambda p:'['+', '.join(map(str,p))+']'
def key(t):
    x=0
    for o in t: x=1000*x+o
    return x
def fmt(L,ind,w=98):
    out=[];cur=' '*ind
    for i,x in enumerate(L):
        s=x+(', ' if i<len(L)-1 else '')
        if len((cur+s).rstrip())>w: out.append(cur.rstrip()); cur=' '*ind
        cur+=s
    out.append(cur.rstrip()); return '['+'\n'.join(out).lstrip()+']'
def entry(n):
    G,H=tab[n][:2] if n in tab else ([],[]); G={tuple(k) for k in G}; Ht={tuple(h[0]) for h in H}; W=[]; used=set()
    for t in types(n):
        if easy(n,t) or t in Ht: continue
        for M in PM:
            for i in range(3):
                R=[(b,a) for j,(a,b) in enumerate(M) if j!=i]
                for x,y in (R,R[::-1]):
                    p=x+y+M[i]; K=(t[p[0]],t[p[1]],t[p[2]],t[p[3]],lcm(t[p[4]],t[p[5]]))
                    if K in G: break
                else: continue
                break
            else: continue
            break
        else: raise Exception((n,t))
        W.append((t,p)); used.add(K)
    G=[tuple(k) for k in (tab[n][0] if n in tab else []) if tuple(k) in used]
    D=[d for d in range(3,n+1) if n%d==0]
    return D,G,W,H
def lemma(n):
    D,G,W,H=entry(n)
    return f'''lemma order{n} : orderCheck {n} {l(D)}
    {fmt(['('+', '.join(map(str,k))+')' for k in G],5)}
    {fmt([f'({key(t)}, {l(p)})' for t,p in W],5)}
    {fmt([f'({l(t)}, {l(q)}, ['+', '.join(l(p) for p in ps)+'])' for t,q,ps in H],5)} = true := by
  decide +kernel
'''
if __name__=='__main__':
    with Pool(7) as p: tab=dict(p.imap_unordered(table,list(range(17,466,2))[::-1]+[945]))
    tab={n:tab[n] for n in sorted(tab) if tab[n][0] or tab[n][1]}
    hard=list(tab)
    # measured cost model (s): types + classes + class3
    def cost(n):
        d=len([x for x in range(3,n+1,2) if n%x==0]); c,t=tab[n][2]
        return {945:75,315:24,75:24,105:22,273:26,225:9,165:14,195:14,231:14,429:55,45:10}.get(n,1+(5 if d>=7 else 1)+c*0.009)
    bins=[[0,[]] for _ in range(8)]
    for n in sorted(hard,key=lambda n:-cost(n)):
        b=min(bins); b[0]+=cost(n); b[1].append(n)
    names='ABCDEFGH'
    print([(round(b[0]),b[1]) for b in bins])
    for nm,b in zip(names,bins):
        ns=sorted(b[1])
        s=f'''import EcdCirculants.TwelveCover

/-! Checks for `ecdIndexEq_of_orderCheck`, generated by `computations/general_r/pack_table.py`. The
files `Pack*.lean` are separate so that they build in parallel. -/

namespace EcdCirculants

'''+'\n'.join(lemma(n) for n in ns)+f'''
lemma pack{nm} : ∀ n ∈ [{', '.join(map(str,ns))}], ∃ D G W H, orderCheck n D G W H = true := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact {'⟨'*(len(ns)>1)}{', '.join(f'⟨_, _, _, _, order{n}⟩' for n in ns)}{'⟩'*(len(ns)>1)}

end EcdCirculants
'''
        out=[]
        for ln in s.split('\n'):
            while len(ln)>100 and ', ' in ln[:98]:
                k=ln[:98].rindex(', ')+1; out.append(ln[:k]); ln='    '+ln[k+1:]
            out.append(ln)
        open(sys.argv[1]+'/'+f'Pack{nm}.lean','w',encoding='utf-8',newline='\n').write('\n'.join(out))
    easy=[n for n in range(17,466,2) if n not in hard]
    rows=[f'({n}, {l([d for d in range(3,n+1) if n%d==0])})' for n in easy]
    s=f'''import EcdCirculants.TwelveCover

/-! The odd orders from 17 to 465 where `orderCheck` succeeds without classes, generated by
`computations/general_r/pack_table.py`. -/

namespace EcdCirculants

/-- The orders with their divisors from 3 on. -/
def easyOrders : List (ℕ × List ℕ) :=
  {fmt(rows,3)}

lemma easyOrders_ok : (easyOrders.all fun x => orderCheck x.1 x.2 [] [] []) = true := by
  decide +kernel

end EcdCirculants
'''
    open(sys.argv[1]+'/'+'PackEasy.lean','w',encoding='utf-8',newline='\n').write(s)
