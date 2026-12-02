import math,itertools,sys
def feasible(n,s,NA):
    a,b=1,s
    Q={0,1,(1+s)%n,s}
    Qe={(0,'a'),(s%n,'a'),(0,'b'),(1,'b')}
    E=[(v,t) for v in range(n) for t in 'ab' if (v,t) not in Qe]
    idx={e:i for i,e in enumerate(E)}
    par=list(range(len(E))); rel=[0]*len(E)
    def find(i):
        path=[]
        while par[i]!=i: path.append(i); i=par[i]
        root=i; acc=0
        for j in reversed(path):
            acc^=rel[j]; rel[j]=acc; par[j]=root
        return root
    def val(i):
        r=find(i); return r,rel[i] if par[i]==r and i!=r else (0 if i==r else rel[i])
    def union(i,j,d):
        ri=find(i); pi=rel[i] if i!=ri else 0
        rj=find(j); pj=rel[j] if j!=rj else 0
        if ri==rj: return (pi^pj)==d
        par[ri]=rj; rel[ri]=pi^pj^d; return True
    st={'a':a,'b':b}
    for v in range(n):
        ea=[e for e in [(v,'a'),((v-a)%n,'a')] if e in idx]
        eb=[e for e in [(v,'b'),((v-b)%n,'b')] if e in idx]
        if v in Q:
            if not union(idx[ea[0]],idx[eb[0]],0): return False
        elif v in NA:
            if not union(idx[ea[0]],idx[ea[1]],0): return False
            if not union(idx[eb[0]],idx[eb[1]],0): return False
            if not union(idx[ea[0]],idx[eb[0]],1): return False
        else:
            if not union(idx[ea[0]],idx[ea[1]],1): return False
            if not union(idx[eb[0]],idx[eb[1]],1): return False
    roots=sorted({find(i) for i in range(len(E))})
    if len(roots)>16: return None
    for bits in itertools.product((0,1),repeat=len(roots)):
        rb=dict(zip(roots,bits))
        cls={e:rb[find(i)]^(rel[i] if find(i)!=i else 0) for e,i in idx.items()}
        # build class cycles and check even number of NA vertices on each
        ok=True
        for c in (0,1):
            adj={}
            for (v,t),k in cls.items():
                if k!=c: continue
                w=(v+st[t])%n
                adj.setdefault(v,[]).append(w); adj.setdefault(w,[]).append(v)
            seen=set()
            for s0 in adj:
                if s0 in seen: continue
                cnt=0; prev=None; cur=s0; L=0
                while True:
                    seen.add(cur); cnt+= cur in NA; L+=1
                    nx=[w for w in adj[cur] if w!=prev] if prev is not None else adj[cur]
                    nxt=nx[0]
                    if nxt==s0 and L>2 or (nxt==s0 and prev is not None): break
                    prev,cur=cur,nxt
                if cnt%2: ok=False;break
            if not ok: break
        if ok: return True
    return False
if __name__=='__main__':
    for n in range(9,72,2):
        for s in range(2,(n+1)//2):
            if math.gcd(s,n)!=1: continue
            t=pow(s,-1,n)
            if (s+t)%2==0: continue
            good=[v for v in range(n) if not ({v,v+1}&{0,1,s,s+1,n-1}) and feasible(n,s,{v,(v+1)%n})]
            print(n,s,t,'good v (pair v,v+1):',good[:12],len(good),flush=True)
