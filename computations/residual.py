import math,sys
exec(open('parity.py').read().split('N1,N2,T=')[0])
from ecd3 import has_kecd
def thm1(n,a,b): return n%3==0 and a%3 and b%3
def thm2(n,a,b):
    if n%3: return False
    m=n//3
    for (x,y) in ((a,b),(b,a)):
        if math.gcd(x,n)==1:
            s=y*pow(x,-1,n)%n
            if s in (m,n-m): return True
    return False
def search_ap(n,a,b,tmax):
    for t in range(1,tmax+1):
        for c in range(1,n):
            if works(n,a,b,tuple(i*c for i in range(t))): return True
    return False
N1,N2=int(sys.argv[1]),int(sys.argv[2])
todo=[];stat={'T19':0,'Thm1':0,'Thm2':0,'squares':0,'sat':0}
for n in range(N1,N2+1,2):
    for a in range(1,(n+1)//2):
        for b in range(a+1,(n+1)//2):
            if math.gcd(math.gcd(a,b),n)!=1: continue
            if covered(n,a,b): stat['T19']+=1; continue
            if thm1(n,a,b): stat['Thm1']+=1; continue
            if thm2(n,a,b): stat['Thm2']+=1; continue
            if search_ap(n,a,b,n//4+2): stat['squares']+=1; continue
            ok,_=has_kecd(n,[a,b],3,timeout=300)
            print('SAT',n,a,b,ok,flush=True)
            if ok: stat['sat']+=1
            else: todo.append((n,a,b,ok))
print(stat); print('unresolved:',todo)
