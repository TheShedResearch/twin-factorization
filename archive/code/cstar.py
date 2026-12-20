import subprocess
from math import isqrt
from collections import Counter
from sympy import primerange
from resid import Qn, W
from ff import write
from nest import A
from rk import rank_p
ns=[int(x) for x in open('sample_n.txt').read().split()]
P=[7,13,17,19,23,29,31]; res={p:[] for p in P}
g7={m:m-rank_p(A(m,1),7) for m in range(1,60)}
for n in ns:
    write(Qn(n),'q.bin')
    out=list(map(int,subprocess.run(['./grank','q.bin']+list(map(str,P)),capture_output=True,text=True).stdout.split()))
    cls={}
    for q in primerange(isqrt(n)+1,n+1): cls[n//q]=cls.get(n//q,0)+1
    for p,x in zip(P,out):
        if p==7: x-=sum(g7[m] for m,r in cls.items() if r%7==0)
        res[p].append(x)
for p in P:
    L=res[p]; C=Counter(L); f0=C.get(0,0)/len(L); ge2=sum(1 for x in L if x>=2)
    fail=abs(f0-W(p,0))>0.08 or (p>=13 and ge2>3)
    print(f'p={p}{"*" if p==7 else ""} {dict((k,round(v/len(L),3)) for k,v in sorted(C.items()))}  W {W(p,0):.3f}/{W(p,1):.3f}/{W(p,2):.3f}  min {min(L)}  FAIL={fail}')
