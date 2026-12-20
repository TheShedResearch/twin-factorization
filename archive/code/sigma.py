import numpy as np
from math import isqrt
from functools import lru_cache
from sympy import primerange
from nsp import nullspace_p
from rk import rank_p
from nest import A
MAXM=60
def E(m):
    X=np.zeros((MAXM+1,m),dtype=np.int64)
    for j in range(1,m+1):
        for d in range(2,j+1):
            if j%d==0: X[d,j-1]=-1
    return X
@lru_cache(None)
def leak(m,p):
    _,B=nullspace_p(A(m,1),p)
    if not B: return 0,None
    L=np.stack([(E(m)@y)%p for y in B],axis=1)
    return len(B),L
def sigma(n,p):
    r={}
    for q in primerange(isqrt(n)+1,n+1): r[n//q]=r.get(n//q,0)+1
    tot=sum(c*leak(m,p)[0] for m,c in r.items())
    mats=[leak(m,p)[1] for m in r if leak(m,p)[0]]
    rk=rank_p(np.hstack(mats).T.copy(),p) if mats else 0
    return tot-rk
if __name__=='__main__':
    import json
    R={}
    for f in ['../ranks_25_470.json']: R.update({int(k):v for k,v in json.load(open(f)).items()})
    print('P1 check p=7, n in [64,96):',[(n,R[n][3]-sigma(n,7)) for n in sorted(R) if 64<=n<96])
    print('P1 check p=5, n in [512,620]: min delta_5 =',min(R2-sigma(n,5) for n,R2 in [(n,v[2]) for n,v in json.load(open('../ranks_471_620.json')).items() for n in [int(n)] if n>=512]))
