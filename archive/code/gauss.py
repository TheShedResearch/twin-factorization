import numpy as np, sys, subprocess
from math import isqrt
from sympy import primerange
from ff import write
n=int(sys.argv[1])
# prime ideals: (name, norm)
pr=[]
for p in primerange(2,n+1):
    if p==2: pr.append(('2',2))
    elif p%4==1: pr+= [(f'{p}a',p),(f'{p}b',p)]
    elif p*p<=n: pr.append((f'{p}i',p*p))
# ideals of norm<=n as exponent dicts
ideals=[()]
def gen(start,cur,norm):
    for k in range(start,len(pr)):
        nm=pr[k][1]
        if norm*nm>n: 
            if nm>n: break
            continue
        e=1; t=norm*nm
        while t<=n:
            new=cur+((k,e),); ideals.append(new); gen(k+1,new,t); e+=1; t*=nm
gen(0,(),1)
idx={I:i for i,I in enumerate(ideals)}; N=len(ideals)
def divides(a,b):
    db=dict(b); return all(db.get(k,0)>=e for k,e in a)
D=[dict(I) for I in ideals]
A=np.zeros((N,N),dtype=np.int32)
norms=[1]*N
for i,I in enumerate(ideals):
    for k,e in I: norms[i]*=pr[k][1]**e
for i in range(N):
    for j in range(N):
        if i!=j and norms[j]%norms[i]==0 and all(D[j].get(k,0)>=e for k,e in D[i].items()): A[i,j]=A[j,i]=1
L=-A.astype(np.int64); L[np.diag_indices(N)]=A.sum(1)
write(L[1:,1:],f'gauss{n}.bin')
print('ideals',N)
