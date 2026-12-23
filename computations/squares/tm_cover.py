from math import gcd
from itertools import combinations
def ord_(n,x): return n//gcd(n,x)
def paired_conn(n,J):
    a,b,c,d=J
    for P in [((a,b),(c,d)),((a,c),(b,d)),((a,d),(b,c))]:
        if all(gcd(gcd(n,p),q)==1 for p,q in P): return True
    return False
def tm(n,J,r=2):
    o=[ord_(n,x) for x in J]
    return paired_conn(n,J) or all(x>16*(r-1) for x in o) or sum(x>32*(r-1) for x in o)>=r
def connected(n,J):
    g=n
    for x in J: g=gcd(g,x)
    return g==1
ex=[(69,(1,2,4,23)),(75,(1,2,5,25)),(65,(1,5,10,15)),(99,(1,3,6,9)),(69,(1,3,6,9)),(77,(1,7,14,21)),(75,(1,3,6,15)),(105,(1,3,15,30)),(77,(1,11,22,33))]
if __name__=="__main__":
  for n,J in ex: print(n,J,'truth-mines covers' if tm(n,J) else 'NOT covered')
  for n in range(65,107,2):
      if all(n%p for p in range(3,int(n**.5)+1,2)): continue
      S=[J for J in combinations(range(1,(n+1)//2),4) if connected(n,J)]
      left=[J for J in S if not tm(n,J)]
      print(n,len(S),'left after truth-mines',len(left))
