"""independent check of the two period-6 tables for C_{3d}(3,d) (coordinates x + d t)."""
T1={'L':[([5,5,3],[4,0,2]),([0,2,1],[1,0,2]),([2,1,0],[0,2,1]),([0,1,2],[4,0,1]),([3,3,3],[1,0,2]),([3,3,3],[0,2,1])],
    'R':[([3,3,3],[2,0,1]),([3,3,3],[2,0,1]),([1,1,3],[3,2,0])],
    'M':[([2,2,3],[3,0,1]),([2,0,1],[1,2,0]),([0,1,2],[2,0,1]),([0,1,2],[3,0,1]),([3,3,3],[1,2,0]),([3,3,3],[2,0,1])]}
T5={'L':[([5,5,3],[4,0,2]),([2,3,2],[0,1,3]),([3,3,3],[2,0,1]),([1,0,2],[4,1,0]),([0,2,1],[1,0,3]),([2,0,1],[1,2,0])],
    'R':[([1,2,0],[0,1,2]),([2,0,1],[1,2,3]),([1,1,3],[3,2,0])],
    'M':[([0,3,0],[2,1,3]),([3,3,3],[1,0,2]),([3,2,2],[1,3,0]),([1,0,2],[2,1,3]),([0,2,1],[1,0,2]),([2,0,1],[1,3,0])]}
def entry(T,x,d):
    if x<6: return T['L'][x]
    if x>=d-3: return T['R'][d-1-x]
    return T['M'][x%6]
def check(T,d):
    n=3*d; col={}
    for v in range(n):
        x,t=v%d,v//d; a,b=entry(T,x,d)
        for w,c in (((v+3)%n,a[t]),((v+d)%n,b[t])):
            e=frozenset((v,w))
            if e in col: return 'dup'
            col[e]=c
    if len(col)!=2*n: return 'count'
    adj={v:[] for v in range(n)}
    for e,c in col.items():
        u,w=tuple(e); adj[u].append(c); adj[w].append(c)
    for v in range(n):
        for i in range(3):
            k=[c for c in adj[v] if c//2==i]
            if len(k) not in (0,2) or (len(k)==2 and k[0]==k[1]): return 'local'
    sq={frozenset(p) for p in ((0,3),(3,3+d),(d,3+d),(0,d))}
    if {e for e,c in col.items() if c>=4}!=sq: return 'class2'
    return 'ok'
for name,T,r in (('d=1 mod 6',T1,1),('d=5 mod 6',T5,5)):
    res={d:check(T,d) for d in range(5,400,2) if d%6==r}
    print(name,'fail:',[d for d,x in res.items() if x!='ok'])
