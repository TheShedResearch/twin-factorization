import json, numpy as np
from math import isqrt
from collections import Counter
from sympy import primerange
from nsp import nullspace_p
import gadget as Gd
def E(m):  # core(2..m) x gadget(1..m): -1 if d|j, d>=2
    A=np.zeros((m+1,m),dtype=np.int64)
    for j in range(1,m+1):
        for d in range(2,j+1):
            if j%d==0: A[d,j-1]=-1
    return A
from rk import rank_p
MAXM=60
def leak(m,p):
    _,B=nullspace_p(Gd.G(m),p)
    if not B: return 0,None
    L=np.zeros((MAXM+1,len(B)),dtype=np.int64)
    for i,y in enumerate(B): L[:m+1,i]=(E(m)@y)%p
    return len(B),L
R={}
for f in ['ranks_25_470.json','ranks_471_620.json']:
    R.update({int(k):v for k,v in json.load(open(f)).items()})
R2={}
for f in ['r1113_100_480.json','r1113_481_620.json']:
    R2.update({int(k):v for k,v in json.load(open(f)).items()})
def pred(p,r):
    c=1.0
    for k in range(40): c*=1-p**-(2*k+1)
    d=1.0
    for i in range(1,r+1): d*=1-p**-i
    return c*p**(-r*(r+1)/2)/d
for p,src,idx in [(3,R,1)]:
    lk={m:leak(m,p) for m in range(1,MAXM)}
    res=[]
    for n in sorted(R2):
        r={}
        for q in primerange(isqrt(n)+1,n+1): r[n//q]=r.get(n//q,0)+1
        tot=sum(c*lk[m][0] for m,c in r.items())
        mats=[lk[m][1] for m in r if lk[m][0]]
        rk=rank_p(np.hstack(mats).T.copy(),p) if mats else 0
        res.append(src[n][idx]-(tot-rk))
    C=Counter(res);N=len(res)
    print(f'p={p} residual',{k:round(v/N,3) for k,v in sorted(C.items())},' pred',{k:round(pred(p,k),3) for k in range(4)})
