import numpy as np, json
from math import isqrt
from collections import Counter, defaultdict
from sympy import primerange, primefactors
from rk import rank_p
from nsp import nullspace_p
from general import lap, rules
def W(p,r):
    c=1.0
    for k in range(40): c*=1-p**-(2*k+1)
    d=1.0
    for i in range(1,r+1): d*=1-p**-i
    return c*p**(-r*(r+1)/2)/d
def rad(k): 
    r=1
    for q in primefactors(k): r*=q
    return r
P=[7,11,13]; out={p:[] for p in P}
for n in range(151,452,6):
    if all(n%t for t in range(2,isqrt(n)+1)): continue
    M=lap(n,rules['coprime'])[1:,1:]; N=M.shape[0]
    cls=defaultdict(list)
    for k in range(2,n+1): cls[rad(k)].append(k-2)
    pcls={}
    for q in primerange(isqrt(n)+1,n+1): pcls.setdefault(n//q,[]).append(q)
    for p in P:
        if n%p==0: continue
        vecs=[]
        for v in cls.values():
            for u in v[1:]:
                x=np.zeros(N,dtype=np.int64); x[v[0]]=1; x[u]=p-1; vecs.append(x)
        for m,qs in pcls.items():
            if len(qs)<2: continue
            F=[[j*q-2 for j in range(1,m+1)] for q in qs]
            B=M[np.ix_(F[0],F[0])]; Wm=M[np.ix_(F[0],F[1])]
            _,Y=nullspace_p((B-Wm)%p,p)
            for y in Y:
                for Fi in F[1:]:
                    x=np.zeros(N,dtype=np.int64); x[F[0]]=y; x[Fi]=(-y)%p; vecs.append(x)
        good=[x for x in vecs if not ((M@x)%p).any()]
        b=rank_p(np.array(good).copy(),p) if good else 0
        cor=N-rank_p(M.copy(),p)
        out[p].append(cor-b)
for p in P:
    C=Counter(out[p]);L=len(out[p])
    print('coprime p',p,'residual',{k:round(v/L,3) for k,v in sorted(C.items())},'pred',{k:round(W(p,k),3) for k in range(3)},'N',L,'min',min(out[p]))
