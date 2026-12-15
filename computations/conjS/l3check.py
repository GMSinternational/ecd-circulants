"""independent check of the K=2 table for C_{3d}(1,d): local condition + class 2 = square {0,1,1+d,d} only + cycles even."""
T={('L',0):([5,5,0],[4,1,3]),('L',1):([2,3,1],[4,2,3]),('R',0):([0,2,2],[1,0,3]),('R',1):([2,3,1],[1,2,0]),
   ('M',0):([3,0,3],[1,2,0]),('M',1):([2,3,1],[1,2,0])}
K=2
def typ(x,d):
    if x<K: return ('L',x)
    if x>=d-K: return ('R',d-1-x)
    return ('M',x%2)
def check(d):
    n=3*d; col={}
    for v in range(n):
        x,t=v%d,v//d
        a,b=T[typ(x,d)]
        for w,c in (((v+1)%n,a[t]),((v+d)%n,b[t])):
            e=frozenset((v,w))
            if e in col: return 'dup edge'
            col[e]=c
    if len(col)!=2*n: return 'edge count'
    adj={v:[] for v in range(n)}
    for e,c in col.items():
        u,w=tuple(e); adj[u].append((w,c)); adj[w].append((u,c))
    for v in range(n):
        cs=[c for _,c in adj[v]]
        for i in range(3):
            k=[c for c in cs if c//2==i]
            if len(k) not in (0,2) or (len(k)==2 and k[0]==k[1]): return f'local fail v={v}'
    sq={frozenset(p) for p in ((0,1),(1,1+d),(1+d,d),(d,0))}
    if {e for e,c in col.items() if c>=4}!=sq: return 'class2 not square'
    # cycles: within each class, components are cycles of even length
    for i in range(3):
        E=[e for e,c in col.items() if c//2==i]; seen=set()
        for e in E:
            if e in seen: continue
            # walk
            start=e; L=0; cur=e; prev=None; u=tuple(e)[0]
            while True:
                seen.add(cur); L+=1
                w=[x for x in cur if x!=u][0]
                nxt=[frozenset((w,y)) for y,c in adj[w] if c//2==i and frozenset((w,y))!=cur]
                if not nxt: return 'open path'
                cur=nxt[0]; u=w
                if cur==start: break
            if L%2: return 'odd cycle'
    return 'ok'
bad=[(d,r) for d in range(5,203,2) for r in [check(d)] if r!='ok']
print('d=5..201 odd: failures', bad)
