import sys, numpy as np
from ff import Amat
from rk import rank_p
def I(q,d):
    from sympy import mobius, divisors
    return sum(mobius(d//e)*q**e for e in divisors(d))//d
PR=[2,3,5,7,11,13,17,19,23,29,31]
actual={(2,9):[57,97,1,45,7,2,5,0,1,0,0],(2,10):[110,204,0,88,18,10,8,5,2,0,0],(3,5):[26,73,2,0,16,2,1,0,1,0,4],(3,6):[85,229,13,28,43,14,7,9,0,1,0]}
cache={}
def cork(q,R,w,p):
    k=(q,R,w,p)
    if k not in cache:
        M=Amat(q,R,w); cache[k]=M.shape[0]-rank_p(M.copy(),p)
    return cache[k]
for (q,N),act in actual.items():
    b=[sum((I(q,d)-1)*cork(q,N-d,2,p) for d in range(N//2+1,N+1)) for p in PR]
    res=[a-x for a,x in zip(act,b)]
    print(f'q={q} N={N}\n  actual {act}\n  bound  {b}\n  resid  {res}')
print('det A_R^(2) small R, coranks mod p:',{(q,R):[cork(q,R,2,p) for p in PR] for q,R in [(2,1),(2,2),(2,3),(2,4),(3,1),(3,2)]})
