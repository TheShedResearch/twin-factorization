import numpy as np, json, sys
from math import isqrt
from collections import defaultdict
from sympy import primerange, divisor_count
from exp2 import mat
from rk import rank_p
from nsp import nullspace_p
from nest import A
val=json.load(open('validation_results.json'))
P=[2,3,5,7,11,13,17,19,23,29,31]
ns=sorted(map(int,val['ranks']))[::7]
for p in map(int,sys.argv[1:]):
  out=[]
  for n in ns:
    N=n-1; vecs=[]
    cls=defaultdict(list)
    for q in primerange(isqrt(n)+1,n+1): cls[n//q].append(q)
    for m,qs in cls.items():
        if len(qs)<2: continue
        _,Y=nullspace_p(A(m,1),p)
        for y in Y:
            for q in qs[1:]:
                x=np.zeros(N,dtype=np.int64)
                for j in range(1,m+1): x[j*qs[0]-2]=y[j-1]; x[j*q-2]=(-y[j-1])%p
                vecs.append(x)
    S=[k for k in range(n//2+1,n+1) if (int(divisor_count(k))-1)%p==0 and divisor_count(k)>2]
    if S:
        B=np.zeros((N,len(S)),dtype=np.int64)
        for c,k in enumerate(S):
            for d in range(2,k):
                if k%d==0: B[d-2,c]=1
        _,Z=nullspace_p(B%p,p)
        for z in Z:
            x=np.zeros(N,dtype=np.int64)
            for c,k in enumerate(S): x[k-2]=z[c]
            vecs.append(x)
    kk=n.bit_length()-1
    if n<3*2**(kk-1) and (kk+1)%p==0:
        x=np.zeros(N,dtype=np.int64); x[2**(kk-1)-2]=1; x[2**kk-2]=p-1; vecs.append(x)
    f=rank_p(np.array(vecs).copy(),p) if vecs else 0
    rank=val['ranks'][str(n)][P.index(p)]; d=val['delta'][str(n)][str(p)]
    out.append((n,rank,d,rank-f))
  print('p',p,'(n, rank, delta_frozen, residual_H4):',out)
