import numpy as np, sys
from math import isqrt
from sympy import primerange
from rk import rank_p
def poset(n):
    pr=[]
    for p in primerange(2,n+1):
        if p==2: pr.append(2)
        elif p%4==1: pr+=[p,p]
        elif p*p<=n: pr.append(p*p)
    ideals=[()]
    def gen(start,cur,norm):
        for k in range(start,len(pr)):
            nm=pr[k]
            if nm>n: break
            if norm*nm>n: continue
            e=1;t=norm*nm
            while t<=n:
                new=cur+((k,e),); ideals.append(new); gen(k+1,new,t); e+=1; t*=nm
    gen(0,(),1)
    D=[dict(I) for I in ideals]; N=len(ideals)
    A=np.zeros((N,N),dtype=np.int64)
    for i in range(N):
        for j in range(N):
            if i!=j and all(D[j].get(k,0)>=e for k,e in D[i].items()): A[i,j]=1
    return pr,ideals,A   # A[i,j]=1 iff i | j
def Gp(m):
    pr,I,A=poset(m); S=A+A.T
    L=-S; L[np.diag_indices(len(I))]=S.sum(1)
    h=A.sum(0)+1   # number of divisors
    return L+np.diag(h)
n=int(sys.argv[1]); PR=[2,3,5,7,11,13,17,19,23,29,31]
actual=list(map(int,sys.argv[2:]))
pr=[]
for p in primerange(2,n+1):
    if p==2: pr.append(2)
    elif p%4==1: pr+=[p,p]
    elif p*p<=n: pr.append(p*p)
cls={}
for nm in pr:
    if nm*nm>n: cls[n//nm]=cls.get(n//nm,0)+1
b=[]
for p in PR:
    s=0
    for m,r in cls.items():
        if r>=2:
            G=Gp(m); s+=(r-1)*(G.shape[0]-rank_p(G.copy(),p))
    b.append(s)
print('n',n,'\n actual',actual,'\n bound ',b,'\n resid ',[a-x for a,x in zip(actual,b)])
print(' G\'_m coranks mod 3,5,7 for m=1..6:',[[Gp(m).shape[0]-rank_p(Gp(m).copy(),p) for p in (3,5,7)] for m in range(1,7)])
