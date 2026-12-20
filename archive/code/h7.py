import numpy as np, subprocess
from math import isqrt
from collections import Counter
from sympy import primerange
from resid import Qn, W
from ff import write
from nest import A
from rk import rank_p
P=[7,11,13]; raw={p:[] for p in P}; cor={p:[] for p in P}
gk={(m,p):m-rank_p(A(m,1),p) for m in range(1,30) for p in P}
for n in range(300,621):
    if all(n%t for t in range(2,isqrt(n)+1)): continue
    Q=Qn(n); write(Q,'q.bin')
    out=list(map(int,subprocess.run(['./grank','q.bin']+list(map(str,P)),capture_output=True,text=True).stdout.split()))
    cls={}
    for q in primerange(isqrt(n)+1,n+1): cls[n//q]=cls.get(n//q,0)+1
    for p,x in zip(P,out):
        raw[p].append(x); cor[p].append(x-sum(gk[(m,p)] for m,r in cls.items() if r%p==0))
for p in P:
    f=lambda L:{k:round(v/len(L),3) for k,v in sorted(Counter(L).items())}
    print(f'p={p} raw {f(raw[p])}  corrected {f(cor[p])}  W {W(p,0):.3f}/{W(p,1):.3f}  min corrected {min(cor[p])}')
