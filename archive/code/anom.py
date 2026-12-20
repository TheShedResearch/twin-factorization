import sys, numpy as np
from math import isqrt
from exp2 import mat
from nsp import nullspace_p
from rk import rank_p
def core_set(n):
    return [k for k in range(2,n+1) if all(not(k%q==0) for q in [qq for qq in range(isqrt(n)+1,k+1) if all(qq%t for t in range(2,isqrt(qq)+1))])]
def run(n,p):
    M=mat(n); free,B=nullspace_p(M,p)
    lp=lambda k: max([q for q in range(2,k+1) if k%q==0 and all(q%t for t in range(2,isqrt(q)+1))])
    core=[k for k in range(2,n+1) if lp(k)<=isqrt(n)]
    ci=[k-2 for k in core]
    P=np.array([b[ci] for b in B],dtype=np.int64) if B else np.zeros((0,len(ci)),dtype=np.int64)
    # RREF of projection
    A=P%p; r=0; rows=[]
    for c in range(A.shape[1]):
        nz=[i for i in range(r,A.shape[0]) if A[i,c]]
        if not nz: continue
        i=nz[0]; A[[r,i]]=A[[i,r]]; A[r]=(A[r]*pow(int(A[r,c]),-1,p))%p
        for j in range(A.shape[0]):
            if j!=r and A[j,c]: A[j]=(A[j]-A[j,c]*A[r])%p
        r+=1
    print(f'n={n} p={p}: kernel dim {len(B)}, core-projection dim {r}')
    for i in range(r):
        sup=[(core[c],int(A[i,c])) for c in np.nonzero(A[i])[0]]
        print('   ', sup[:16], '...' if len(sup)>16 else '')
for n,p in [(600,5),(600,2),(600,3),(600,7),(560,3),(520,5)]:
    run(n,p)
