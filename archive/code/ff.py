import numpy as np, itertools, sys
from functools import lru_cache
# monic polys over F_q as tuples of coeffs low->high, leading 1
def polys(q,N):
    out=[]
    for d in range(N+1):
        for c in itertools.product(range(q),repeat=d):
            out.append(tuple(c)+(1,))
    return out
def mul(a,b,q):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b): r[i+j]=(r[i+j]+x*y)%q
    return tuple(r)
def divgraph(q,N):
    P=polys(q,N); idx={p:i for i,p in enumerate(P)}; n=len(P)
    A=np.zeros((n,n),dtype=np.int32)
    for a in P:
        for b in P:
            if len(b)>1 and len(a)-1+len(b)-1<=N:
                c=mul(a,b,q); i,j=idx[a],idx[c]; A[i,j]=A[j,i]=1
    return P,A
def is_irred(f,q,P_by_deg):
    d=len(f)-1
    for e in range(1,d//2+1):
        for g in P_by_deg[e]:
            # check g | f by polynomial long division
            r=list(f)
            for k in range(len(r)-len(g),-1,-1):
                c=r[k+len(g)-1]
                if c:
                    for t,gc in enumerate(g): r[k+t]=(r[k+t]-c*gc)%q
            if not any(r[:len(g)-1]): return False
    return d>=1
def Amat(q,R,w):
    P,A=divgraph(q,R); h=np.zeros(len(P),dtype=np.int64)
    # down-set size = number of divisors
    for i in range(len(P)): h[i]=1+sum(1 for j in range(len(P)) if A[i,j] and len(P[j])<len(P[i]))
    L=-A.astype(np.int64); L[np.diag_indices(len(P))]=A.sum(1)
    return L+(w-1)*np.diag(h)
def write(M,fn):
    with open(fn,'wb') as f:
        np.array([M.shape[0]],dtype=np.int32).tofile(f); M.astype(np.int32).tofile(f)
if __name__=='__main__':
    q,N=int(sys.argv[1]),int(sys.argv[2])
    P,A=divgraph(q,N)
    L=-A.astype(np.int64); L[np.diag_indices(len(P))]=A.sum(1)
    M=L[1:,1:]   # P[0] is the constant 1
    write(M,f'ff_{q}_{N}.bin'); print('vertices',len(P))
