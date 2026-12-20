import numpy as np
from ff import divgraph
from nsp import nullspace_p
q,N,p=3,6,13
P,A=divgraph(q,N)
L=-A.astype(np.int64); L[np.diag_indices(len(P))]=A.sum(1); M=L[1:,1:]
free,B=nullspace_p(M,p)
v=B[0]; nz=np.nonzero(v)[0]
def s(t): return '+'.join(f'{c}x^{i}' for i,c in enumerate(t) if c) 
for i in nz: 
    nb=[s(P[j+1]) for j in np.nonzero(M[i])[0] if j!=i]
    print(s(P[i+1]),'val',v[i],'diag',M[i,i],'nbrs',nb)
