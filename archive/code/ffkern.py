import numpy as np, sys
from ff import divgraph
from nsp import nullspace_p
q,N,p=map(int,sys.argv[1:4])
P,A=divgraph(q,N)
L=-A.astype(np.int64); L[np.diag_indices(len(P))]=A.sum(1); M=L[1:,1:]
free,B=nullspace_p(M,p)
print('corank',len(B))
deg=np.array([len(P[i+1])-1 for i in range(M.shape[0])])
dg=np.diag(M)
from collections import Counter
for v in B[:6]:
    nz=np.nonzero(v)[0]
    print(' support',len(nz),'degrees',dict(Counter(deg[nz])),'diag values',dict(Counter(dg[nz])))
print('diag values mod p == 0 among vertices:',dict(Counter((d, int(dd)) for d,dd in zip(deg,dg) if dd%p==0)))
