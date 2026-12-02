import json
from verify import check_prop2
base=json.load(open('basesq9.json'))
def colour(m):
    n=3*m
    def bx(x):
        if x<3: return x
        if x==m-2: return 7
        if x==m-1: return 8
        return 3+((x-3)%2)
    edges=[];col=[]
    for x in range(m):
        for j in range(3):
            v=x+m*j; bv=bx(x)+9*j
            edges.append((v,(v+1)%n)); col.append(base[f'{bv}L'])
            edges.append((v,(v+m)%n)); col.append(base[f'{bv}F'])
    return n,edges,col
bad=[]
for m in range(9,402,2):
    n,e,c=colour(m)
    third={v for (u,w),cc in zip(e,c) if cc>=4 for v in (u,w)}
    if not check_prop2(n,e,c,3) or third!={0,1,m,m+1}: bad.append(m)
print('failures:',bad)
