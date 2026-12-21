"""Reduction of the shapes by covering maps.  If m' | m and no x in X is 0 mod m', a local colouring of the column
bundle over Z_m' (with parallel edges when two residues agree up to sign) pulls back to one over Z_m.
Returns, per shape, its smallest admissible quotient; and the list of distinct quotients."""
import json
from math import gcd
def canon(m,X):
    return min(tuple(sorted(min(u*x%m,-u*x%m) for x in X)) for u in range(1,m) if gcd(u,m)==1)
def quotients(m,X):
    return [d for d in range(3,m+1,2) if m%d==0 and all(x%d for x in X)]
def keys():
    S=json.load(open('shapes_all.json')); K={}
    for m,X in S:
        d=quotients(m,X)[0]; K.setdefault((d,canon(d,[x%d for x in X])),[]).append((m,tuple(X)))
    return K
if __name__=="__main__":
    K=keys(); print(len(K),'quotients;',sum(map(len,K.values())),'shapes')
