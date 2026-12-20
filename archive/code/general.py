import numpy as np, sys, json
from math import isqrt, gcd
from collections import Counter
from sympy import primerange
from rk import rank_p
def lap(n, rule):
    A=np.zeros((n,n),dtype=np.int64)
    for i in range(1,n+1):
        for j in range(i+1,n+1):
            if rule(i,j,n): A[i-1,j-1]=A[j-1,i-1]=1
    L=-A; L[np.diag_indices(n)]=A.sum(1); return L
rules={'coprime':lambda i,j,n: gcd(i,j)==1, 'hyperbola':lambda i,j,n: i*j<=n, 'divisor':lambda i,j,n: j%i==0}
def analyze(name,n,P):
    L=lap(n,rules[name]); M=L[1:,1:]           # reduced at vertex 1
    cls={}
    for q in primerange(isqrt(n)+1,n+1): cls.setdefault(n//q,[]).append(q)
    out=[]
    for p in P:
        cor=M.shape[0]-rank_p(M.copy(),p)
        b=0
        for m,qs in cls.items():
            if len(qs)<2: continue
            F1=[j*qs[0]-2 for j in range(1,m+1)]; F2=[j*qs[1]-2 for j in range(1,m+1)]
            B=M[np.ix_(F1,F1)]; W=M[np.ix_(F1,F2)]
            b+=(len(qs)-1)*(m-rank_p((B-W).copy(),p))
        out.append((cor,b))
    return out
if __name__=='__main__':
  name=sys.argv[1]; P=[2,3,5,7,11,13]
  res={}
  for n in range(151,452,3):
      if all(n%t for t in range(2,isqrt(n)+1)): continue
      res[n]=analyze(name,n,P)
  json.dump(res,open(f'gen_{name}.json','w'))
  for i,p in enumerate(P):
      ns=[n for n in res if n%p]   # exclude p|n (universal-vertex torsion)
      d=[res[n][i][0]-res[n][i][1] for n in ns]
      print(name,'p',p,'mean rank',round(np.mean([res[n][i][0] for n in ns]),2),'mean bound',round(np.mean([res[n][i][1] for n in ns]),2),
            'residual dist',{k:round(v/len(d),3) for k,v in sorted(Counter(d).items())},'min',min(d))
  