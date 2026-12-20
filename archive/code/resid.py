import numpy as np, subprocess, json
from math import isqrt
from collections import Counter
from sympy import primerange
from exp2 import mat
from ff import write
def Qn(n):
    M=mat(n); cls={}
    for q in primerange(isqrt(n)+1,n+1): cls.setdefault(n//q,[]).append(q)
    fib=set(k for qs in cls.values() for q in qs for k in range(q,n+1,q))
    core=[k for k in range(2,n+1) if k not in fib]; idx=[k-2 for k in core]
    blocks=[(m,qs[0],len(qs)) for m,qs in sorted(cls.items())]
    size=len(core)+sum(m for m,_,_ in blocks); Q=np.zeros((size,size),dtype=np.int64)
    Q[:len(core),:len(core)]=M[np.ix_(idx,idx)]; off=len(core)
    for m,q,r in blocks:
        bi=[j*q-2 for j in range(1,m+1)]
        Q[off:off+m,off:off+m]=M[np.ix_(bi,bi)]; Q[:len(core),off:off+m]=M[np.ix_(idx,bi)]; Q[off:off+m,:len(core)]=r*M[np.ix_(bi,idx)]; off+=m
    return Q
def W(p,r):
    c=1.0
    for k in range(40): c*=1-p**-(2*k+1)
    d=1.0
    for i in range(1,r+1): d*=1-p**-i
    return c*p**(-r*(r+1)/2)/d
if __name__=="__main__":
    P=[7,11,13,17,19]; res={p:[] for p in P}
    for n in range(300,621):
        if all(n%t for t in range(2,isqrt(n)+1)): continue
        Q=Qn(n); write(Q,'q.bin')
        out=list(map(int,subprocess.run(['./grank','q.bin']+list(map(str,P)),capture_output=True,text=True).stdout.split()))
        for p,x in zip(P,out): res[p].append(x)
    for p in P:
        C=Counter(res[p]); L=len(res[p])
        print(f'p={p} rank_p R_n: {dict((k,round(v/L,3)) for k,v in sorted(C.items()))}  W_p: {W(p,0):.3f}/{W(p,1):.3f}/{W(p,2):.3f}  N={L}')
    