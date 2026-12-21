"""Second reduction.  In a quotient (m, X), let P >= 7 be a prime power with P || m such that exactly one x in X is
nonzero mod P, that x is a unit mod P, and x = 0 mod m/P.  Then the bundle is a product with the cycle C_P in that
direction, and P may be replaced by 5 if the table repeats with layers 1 and 3 of that Z_5 equal ("pumped").
base(m, X) = (m0, X0, D): D = sorted list of [i, 5]-directions given as indices i of X0 (x_i has order 5 in Z_m0)."""
from math import gcd
from quotient_keys import keys, canon
def pps(m):
    r=[];p=3
    while m>1:
        if m%p==0:
            e=1
            while m%p==0: m//=p; e*=p
            r.append((p,e))
        p+=2
    return r
def crt(parts):  # [(residue, modulus)]
    M=1
    for _,e in parts: M*=e
    return M,sum(r*(M//e)*pow(M//e,-1,e) for r,e in parts)%M if parts else 0
def base(m,X):
    F=pps(m); pump={}
    for p,P in F:
        nz=[i for i in range(3) if X[i]%P]
        if P>=7 and len(nz)==1 and X[nz[0]]%p and X[nz[0]]%(m//P)==0 and nz[0] not in pump: pump[nz[0]]=P
    Q=list(pump.values()); rest=[P for _,P in F if P not in Q]
    R=1
    for P in rest: R*=P
    # group Z_R x Z_5^(#pump), kept as a product because the 5's need not be coprime
    dims=[R]+[5]*len(pump); order=sorted(pump)
    Y=[]
    for i in range(3):
        if i in pump: Y.append((0,)+tuple(1 if j==i else 0 for j in order))
        else: Y.append((X[i]%R,)+(0,)*len(order))
    if R>1:
        free=[i for i in range(3) if i not in pump]
        cr=min((tuple(sorted(min(u*X[i]%R,-u*X[i]%R) for i in free))) for u in range(1,R) if gcd(u,R)==1)
    else: cr=()
    return (R,cr,len(pump))
if __name__=="__main__":
    B={}
    for m,X in keys(): B.setdefault(base(m,X),[]).append((m,X))
    size=lambda b:b[0]*5**b[2]
    print(len(B)); 
    for b in sorted(B,key=size): print(b,size(b),len(B[b]),end='; ')
