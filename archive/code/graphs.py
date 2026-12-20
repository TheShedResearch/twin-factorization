import numpy as np, random
from math import gcd, isqrt
def lap_from_rule(n,rule):
    A=np.zeros((n,n),dtype=np.int64)
    for i in range(1,n+1):
        for j in range(i+1,n+1):
            if rule(i,j,n): A[i-1,j-1]=A[j-1,i-1]=1
    L=-A; L[np.diag_indices(n)]=A.sum(1); return L[1:,1:]
def divisor(n):
    A=np.zeros((n,n),dtype=np.int64)
    for i in range(1,n+1):
        for j in range(2*i,n+1,i): A[i-1,j-1]=A[j-1,i-1]=1
    L=-A; L[np.diag_indices(n)]=A.sum(1); return L[1:,1:]
def coprime(n): return lap_from_rule(n,lambda i,j,n: gcd(i,j)==1)
def hyperbola(n): return lap_from_rule(n,lambda i,j,n: i*j<=n)
def er(n,seed=1):
    rng=np.random.default_rng(seed); U=np.triu(rng.random((n,n))<0.5,1); A=(U|U.T).astype(np.int64)
    L=-A; L[np.diag_indices(n)]=A.sum(1); return L[1:,1:]
def sierpinski(k):
    import importlib.util,sys
    src=open('/home/claude/v/sg.py').read().split('PR=list')[0]; ns={}; exec(src,ns); L=ns['SG'](k); return L[1:,1:]
def divisor_families(n):
    from sympy import primerange
    cls={}
    for q in primerange(isqrt(n)+1,n+1): cls.setdefault(n//q,[]).append(q)
    fams=[]
    for m,qs in cls.items():
        if len(qs)>=2: fams.append([[j*q-2 for j in range(1,m+1)] for q in qs])
    return fams
