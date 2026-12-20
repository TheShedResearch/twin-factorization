import sys, numpy as np
from exp2 import mat
def nullspace_p(M, p):
    A = M % p; m, n = A.shape; piv=[]; r=0
    for c in range(n):
        if r==m: break
        nz=np.nonzero(A[r:,c])[0]
        if nz.size==0: continue
        k=r+nz[0]; A[[r,k]]=A[[k,r]]
        A[r]=(A[r]*pow(int(A[r,c]),-1,p))%p
        col=A[:,c].copy(); col[r]=0; z=np.nonzero(col)[0]
        if z.size: A[z]=(A[z]-np.outer(col[z],A[r]))%p
        piv.append(c); r+=1
    free=[c for c in range(n) if c not in piv]; B=[]
    for f in free:
        v=np.zeros(n,dtype=np.int64); v[f]=1
        for i,c in enumerate(piv): v[c]=(-A[i,f])%p
        B.append(v)
    return free, B
