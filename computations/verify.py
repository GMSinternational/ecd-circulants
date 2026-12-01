import json,math,random,itertools
def check_prop2(n,edges,col,k):
    # edges: list of (u,v) ; col: list of colours in 0..2k-1 ; Prop 2 local conditions
    inc={v:[] for v in range(n)}
    for (u,v),c in zip(edges,col):
        inc[u].append(c); inc[v].append(c)
    for v in range(n):
        cs=inc[v]
        if len(set(cs))!=len(cs): return False  # (i): two edges same class must have distinct colours; same colour twice impossible
        for i in range(k):
            a=cs.count(2*i); b=cs.count(2*i+1)
            if a!=b: return False
    return True
def simple_check(n,edges):
    s=set()
    for u,v in edges:
        if u==v: return False
        e=(min(u,v),max(u,v))
        if e in s: return False
        s.add(e)
    return True
# Theorem 1
def thm1_col(n,J,u):
    r=len(J)//2; k=2*r+1; uinv=pow(u,-1,k)
    edges=[];col=[]
    for i,j in enumerate(J):
        p=i//2; bit=i%2
        eps=(j*uinv)%k
        assert eps in (1,k-1)
        beta=2*p+1 if eps==1 else 2*p
        for v in range(n):
            phi=(v*uinv)%k
            cls=(phi+beta)%k
            edges.append((v,(v+j)%n)); col.append(2*cls+bit)
    return edges,col,k
cnt=0
for r in [1,2,3]:
    k=2*r+1
    for n in range(k,8*k*3,2*k) if k%2 else []:
        if n<=4*r+1: continue
        units=[u for u in range(1,k) if math.gcd(u,k)==1]
        cands=[j for j in range(1,(n+1)//2)]
        for trial in range(60):
            u=random.choice(units)
            good=[j for j in cands if j%k in (u%k,(k-u)%k)]
            if len(good)<2*r: break
            J=random.sample(good,2*r)
            e,c,kk=thm1_col(n,J,u)
            assert simple_check(n,e),(n,J)
            assert check_prop2(n,e,c,kk),(n,J,u)
            cnt+=1
print('Theorem 1 colourings verified:',cnt)
# exhaustive r=1 small
cnt=0
for n in range(9,200,6):
    for a in range(1,(n+1)//2):
        for b in range(a+1,(n+1)//2):
            if a%3 and b%3:
                e,c,k=thm1_col(n,[a,b],1 if a%3==1 else 2)
                assert check_prop2(n,e,c,k); cnt+=1
print('r=1 exhaustive (3|n, n<200):',cnt)
# Theorem 2
base=json.load(open('base7.json'))
def thm2_col(m):
    n=3*m
    def bx(x):
        if x==0: return 0
        if x==m-1: return 6
        if x==m-2: return 5
        return 1 if x%2 else 2
    edges=[];col=[]
    for x in range(m):
        for j in range(3):
            v=x+m*j; bv=bx(x)+7*j
            edges.append((v,(v+1)%n)); col.append(base[f'{bv}L'])
            edges.append((v,(v+m)%n)); col.append(base[f'{bv}F'])
    return n,edges,col
bad=[]
for m in range(3,402,2):
    n,e,c=thm2_col(m)
    if not (simple_check(n,e) and check_prop2(n,e,c,3)): bad.append(m)
print('Theorem 2 failures for odd m in [3,401]:',bad)
