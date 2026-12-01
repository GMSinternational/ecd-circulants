import sys,math,itertools
def covered(n,a,b):
    if math.gcd(a,n)==1 and math.gcd(b,n)==1:
        s=b*pow(a,-1,n)%n; t=a*pow(b,-1,n)%n
        if s%2==t%2: return True
    return False
def Q(x,a,b,n):
    vs=[x%n,(x+a)%n,(x+a+b)%n,(x+b)%n]
    es=[((x)%n,'a'),((x+b)%n,'a'),((x+a)%n,'b'),((x)%n,'b')]  # edge (v,v+step)
    return vs,es
def works(n,a,b,offs):
    Fv=set(); Fe=set()
    for x in offs:
        vs,es=Q(x,a,b,n)
        if len(set(vs))<4 or Fv&set(vs): return False
        Fv|=set(vs); Fe|=set(es)
    # edges: (v,'a') joins v,v+a ; (v,'b') joins v,v+b
    E=[(v,s) for v in range(n) for s in 'ab' if (v,s) not in Fe]
    idx={e:i for i,e in enumerate(E)}
    par=list(range(len(E))); rel=[0]*len(E)
    def find(i):
        if par[i]==i: return i,0
        r,p=find(par[i]); par[i]=r; rel[i]^=p; return r,rel[i]
    def union(i,j,d):  # col_i xor col_j = d
        ri,pi=find(i); rj,pj=find(j)
        if ri==rj: return (pi^pj)==d
        par[ri]=rj; rel[ri]=pi^pj^d; return True
    st={'a':a,'b':b}
    sys.setrecursionlimit(100000)
    for v in range(n):
        ea=[e for e in [(v,'a'),((v-a)%n,'a')] if e in idx]
        eb=[e for e in [(v,'b'),((v-b)%n,'b')] if e in idx]
        if v in Fv:
            assert len(ea)==1 and len(eb)==1
            if not union(idx[ea[0]],idx[eb[0]],0): return False
        else:
            if not union(idx[ea[0]],idx[ea[1]],1): return False
            if not union(idx[eb[0]],idx[eb[1]],1): return False
    return True
N1,N2,T=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3])
fail=[]
stats={}
for n in range(N1,N2+1,2):
    for a in range(1,(n+1)//2):
        for b in range(a+1,(n+1)//2):
            if math.gcd(math.gcd(a,b),n)!=1 or covered(n,a,b): continue
            found=None
            for t in range(1,T+1):
                for offs in itertools.combinations(range(1,n),t-1):
                    if works(n,a,b,(0,)+offs): found=(0,)+offs; break
                if found: break
            if found: stats[len(found)]=stats.get(len(found),0)+1
            else: fail.append((n,a,b))
print('stats (number of 4-cycles used):',stats)
import collections
print(len(fail)); big=[f for f in fail if f[0]>=23]
print("orders of steps (n/gcd) in big fails:",collections.Counter((f[0]//math.gcd(f[1],f[0]),f[0]//math.gcd(f[2],f[0])) for f in big))
print([f for f in big if 3 not in (f[0]//math.gcd(f[1],f[0]),f[0]//math.gcd(f[2],f[0]))])
print("small fails:",[f for f in fail if f[0]<23])
