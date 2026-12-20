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
if __name__!="__main__": raise SystemExit
n,p=int(sys.argv[1]),int(sys.argv[2])
free,B=nullspace_p(mat(n),p)
def d(k): return sum(1 for i in range(1,k+1) if k%i==0)
for f,v in zip(free,B):
    sup=[(i+2,int(v[i])) for i in np.nonzero(v)[0]]
    print('free',f+2,'d=',d(f+2),'support size',len(sup), sup[:14])
