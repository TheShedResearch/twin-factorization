import sys, numpy as np
from math import isqrt, prod
from sympy import primerange, factorint
sys.path.insert(0,'..')
from exp1 import bareiss_det
from exp2 import mat
from nest import A as Am
def Qn(n):
    M=mat(n)  # indices 0..n-2 <-> 2..n
    cls={}
    for q in primerange(isqrt(n)+1,n+1): cls.setdefault(n//q,[]).append(q)
    fib=set(k for qs in cls.values() for q in qs for k in range(q,n+1,q))
    core=[k for k in range(2,n+1) if k not in fib]
    blocks=[(m,qs[0],len(qs)) for m,qs in sorted(cls.items())]
    idx=[k-2 for k in core]; size=len(core)+sum(m for m,_,_ in blocks)
    Q=np.zeros((size,size),dtype=object)
    Q[:len(core),:len(core)]=M[np.ix_(idx,idx)]
    off=len(core)
    for m,q,r in blocks:
        bi=[j*q-2 for j in range(1,m+1)]
        Q[off:off+m,off:off+m]=M[np.ix_(bi,bi)]
        Q[:len(core),off:off+m]=M[np.ix_(idx,bi)]
        Q[off:off+m,:len(core)]=r*M[np.ix_(bi,idx)]
        off+=m
    gprod=prod(int(bareiss_det([list(map(int,r)) for r in Am(m,1)]))**(r-1) for m,_,r in blocks)
    return Q,gprod
bad=0; big=0; tested=0
for n in range(30,201):
    if all(n%t for t in range(2,isqrt(n)+1)): continue
    Q,g=Qn(n)
    dq=bareiss_det([list(map(int,r)) for r in Q])
    tau=bareiss_det([list(map(int,r)) for r in mat(n)])
    if tau!=g*dq: bad+=1; print('MISMATCH',n)
    if n>=100:
        tested+=1
        f=factorint(abs(dq),limit=10**6); co=abs(dq)
        for p,e in f.items():
            if p<10**6: co//=p**e
        big+= co>1
    if n in (60,120,180,200): print(n,'tau = g^ * detQ ;  forced part',factorint(g),' residual detQ =',factorint(abs(dq),limit=10**6))
print('identity mismatches (n<=200):',bad,' | residual with prime factor >1e6:',big,'of',tested)
