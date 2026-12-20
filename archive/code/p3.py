import json, numpy as np
from math import isqrt
from collections import Counter, defaultdict
from sympy import primerange, isprime
from exp2 import mat
from rk import rank_p
from nsp import nullspace_p
from nest import A as _A
class Gd:
    G=staticmethod(lambda m:_A(m,1))
p=3
R={}
for f in ['../ranks_25_470.json','../ranks_471_620.json']: R.update({int(k):v for k,v in json.load(open(f)).items()})
def W(r):
    c=1.0
    for k in range(40): c*=1-p**-(2*k+1)
    d=1.0
    for i in range(1,r+1): d*=1-p**-i
    return c*p**(-r*(r+1)/2)/d
res=[]
ns=[n for n in sorted(R) if n>=300][::3]
for n in ns:
    M=mat(n); N=M.shape[0]; vecs=[]
    # symmetry pair modes
    cls=defaultdict(list)
    for q in primerange(isqrt(n)+1,n+1): cls[n//q].append(q)
    for m,qs in cls.items():
        if len(qs)<2: continue
        _,Y=nullspace_p(Gd.G(m),p)
        for y in Y:
            for q in qs[1:]:
                x=np.zeros(N,dtype=np.int64)
                for j in range(1,m+1): x[j*qs[0]-2]=y[j-1]; x[j*q-2]=(-y[j-1])%p
                vecs.append(x)
    # semiprime cycle modes: kernel of incidence restricted to S
    S=[k for k in range(n//2+1,n+1) if any(k%q==0 and isprime(k//q) and q!=k//q for q in primerange(2,isqrt(k)+1))]
    B=np.zeros((N,len(S)),dtype=np.int64)
    for c,k in enumerate(S):
        for d in range(2,k):
            if k%d==0: B[d-2,c]=1
    _,Z=nullspace_p(B%p,p)
    for z in Z:
        x=np.zeros(N,dtype=np.int64)
        for c,k in enumerate(S): x[k-2]=z[c]
        vecs.append(x)
    # P1
    kk=n.bit_length()-1
    if n<3*2**(kk-1) and (kk+1)%p==0:
        x=np.zeros(N,dtype=np.int64); x[2**(kk-1)-2]=1; x[2**kk-2]=p-1; vecs.append(x)
    good=[x for x in vecs if not ((M@x)%p).any()]
    f=rank_p(np.array(good).copy(),p)
    res.append(R[n][1]-f)
C=Counter(res); print('p=3 residual after sym+semiprime+P1:',{k:round(v/len(res),3) for k,v in sorted(C.items())},'pred',{k:round(W(k),3) for k in range(3)},'N',len(res),'min',min(res))
