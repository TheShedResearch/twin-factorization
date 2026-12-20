import json, numpy as np
from math import isqrt
from rk import rank_p
from sympy import primerange, factorint, Matrix
def dcount(k): return sum(1 for i in range(1,k+1) if k%i==0)
def G(m):
    A=np.zeros((m,m),dtype=np.int64)
    for i in range(1,m+1):
        for j in range(2*i,m+1,i): A[i-1,j-1]=A[j-1,i-1]=1
    M=-A; M[np.diag_indices(m)]=A.sum(1)+np.array([dcount(j) for j in range(1,m+1)])
    return M
P=[2,3,5,7]
gm={}
for m in range(1,61):
    g=G(m); det=int(Matrix(g.tolist()).det())
    gm[m]=[m - rank_p(g.copy(),p) for p in P]
    if m<=12: print('m',m,'det G_m =',det,factorint(det),'coranks',gm[m])
R={}
for f in ['ranks_4_24.json','ranks_25_470.json','ranks_471_620.json']:
    R.update({int(k):v for k,v in json.load(open(f)).items()})
print('\n n   actual p-rank | symmetry bound | residual  (p=2,3,5,7)')
res={p:[] for p in P}
for n in sorted(R):
    if n<100: continue
    r={}
    for q in primerange(isqrt(n)+1,n+1):
        m=n//q
        if q>m: r[m]=r.get(m,0)+1
    bnd=[sum((c-1)*gm[m][i] for m,c in r.items() if c>=1) for i in range(4)]
    resid=[R[n][i]-bnd[i] for i in range(4)]
    for i,p in enumerate(P): res[p].append(resid[i])
    if n%40==0: print(n, R[n], bnd, resid)
print('\nresidual distribution (n>=100):')
from collections import Counter
for p in P:
    C=Counter(res[p]); N=len(res[p]); print(p, {k:round(v/N,3) for k,v in sorted(C.items())}, 'min',min(res[p]))
