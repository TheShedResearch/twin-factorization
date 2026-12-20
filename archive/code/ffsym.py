import numpy as np, sys
from ff import divgraph, polys, mul
from rk import rank_p
q,N=3,6
P,A=divgraph(q,N); idx={p:i for i,p in enumerate(P)}
L=-A.astype(np.int64); L[np.diag_indices(len(P))]=A.sum(1)
def divmod_(f,g):
    r=list(f); Q=[0]*(len(f)-len(g)+1)
    for k in range(len(r)-len(g),-1,-1):
        c=r[k+len(g)-1]
        if c:
            Q[k]=c
            for t,gc in enumerate(g): r[k+t]=(r[k+t]-c*gc)%q
    return tuple(Q), any(r[:len(g)-1])
def val(f,g):
    a=0
    while len(f)>=len(g):
        Q,rem=divmod_(f,g)
        if rem: break
        f=Q; a+=1
    return a,f
irr={d:[f for f in P if len(f)-1==d and all(divmod_(f,g)[1] for g in P if 1<=len(g)-1<=d//2)] for d in range(1,N+1)}
print({d:len(v) for d,v in irr.items()})
def swap_perm(a,b):
    perm=[]
    for f in P:
        x,g=val(f,a); y,g=val(g,b)
        h=g
        for _ in range(y): h=mul(h,a,q)
        for _ in range(x): h=mul(h,b,q)
        perm.append(idx[h])
    return perm
M=L[1:,1:]; n=M.shape[0]
for d in (1,2,3,4):
    a,b=irr[d][0],irr[d][1]; pm=swap_perm(a,b)
    assert all(A[pm[i],pm[j]]==A[i,j] for i in range(len(P)) for j in range(i+1,len(P)) if A[i,j])  # automorphism check
    pairs=[(i,pm[i]) for i in range(1,len(P)) if pm[i]>i]
    Pm=np.zeros((n,len(pairs)),dtype=np.int64)
    for c,(i,j) in enumerate(pairs): Pm[i-1,c]=1; Pm[j-1,c]=-1
    R=Pm.T@M@Pm
    print(f'swap two degree-{d} irreducibles: dim V- = {len(pairs)}; corank of M on V- mod p:',
          {p:R.shape[0]-rank_p(R.copy(),p) for p in (3,5,7,11,13)})
