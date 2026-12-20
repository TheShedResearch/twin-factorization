import flint
from math import isqrt
from graphs import divisor
from resid import Qn
from nest import A
from sympy import primerange
def invf(M):
    S=flint.fmpz_mat([list(map(int,r)) for r in M]).snf()
    return sorted(int(S[i,i]) for i in range(S.nrows()) if abs(int(S[i,i]))>1)
def elem(lst):   # elementary divisors (prime powers) multiset
    from sympy import factorint
    out=[]
    for x in lst:
        for p,e in factorint(abs(x)).items(): out.append(p**e)
    return sorted(out)
nonsplit=[]
for n in range(10,71):
    if all(n%t for t in range(2,isqrt(n)+1)): continue
    K=elem(invf(divisor(n).tolist()))
    cls={}
    for q in primerange(isqrt(n)+1,n+1): cls[n//q]=cls.get(n//q,0)+1
    sub=[]
    for m,r in cls.items(): sub+=elem(invf(A(m,1).tolist()))*(r-1)
    quo=elem(invf(Qn(n).tolist()))
    if K!=sorted(sub+quo): nonsplit.append((n,K,sorted(sub),quo))
print('composite n in [10,70] where K != sub (+) quotient (non-split):',len(nonsplit))
for x in nonsplit[:6]: print(' n=%d  K=%s  sub=%s  quo=%s'%x)
