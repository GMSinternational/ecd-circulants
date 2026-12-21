"""Check base_tables.jsonl without the search code: local condition, constant wrap digit, equal columns/layers."""
import json
from itertools import product
ok=bad=0
for l in open('base_tables.jsonl'):
    r=json.loads(l); R,Y,k,q,t=r['R'],r['Y'],r['k'],r['q'],r['t']
    H=[(x,)+tuple(reversed(w)) for w in product(range(5),repeat=k) for x in range(R)]
    pos={(c,)+h:4*(c*len(H)+j) for c in range(q) for j,h in enumerate(H)}
    st=[tuple([0]+[int(a==b) for a in range(k)]) for b in range(k)]+[(y,)+(0,)*k for y in Y]
    add=lambda h,s:((h[0]+s[0])%R,)+tuple((a+b)%5 for a,b in zip(h[1:],s[1:]))
    at={v:[] for v in pos}; good=len(t)==4*len(pos) and len(st)==3
    for v,p in pos.items():
        c,h=v[0],v[1:]
        for i in range(3): at[v].append(t[p+i]); at[(c,)+add(h,st[i])].append(t[p+i])
        at[v].append(t[p+3]); at[((c+1)%q,)+h].append(t[p+3])
        if c==q-1: good&=t[p+3]=='0'
        if q==5 and c==1: good&=t[p:p+4]==t[pos[(3,)+h]:][:4]
        for j in range(k):
            if h[1+j]==1:
                w=list(v); w[2+j]=3; good&=t[p:p+4]==t[pos[tuple(w)]:][:4]
    for L in at.values(): good&=len(L)==8 and all(L.count(str(2*a))==L.count(str(2*a+1))<=1 for a in range(5))
    ok+=good; bad+=not good
print('tables ok',ok,'bad',bad)
