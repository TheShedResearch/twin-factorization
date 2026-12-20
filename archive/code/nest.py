import numpy as np
from math import isqrt
from sympy import primerange
from rk import rank_p
def dcount(k): return sum(1 for i in range(1,isqrt(k)+1) if k%i==0 for _ in ((1,) if i*i==k else (1,1)))
def A(m,c):
    M=np.zeros((m,m),dtype=np.int64)
    for i in range(1,m+1):
        for j in range(2*i,m+1,i): M[i-1,j-1]=M[j-1,i-1]=-1
    deg=-M.sum(1)
    M[np.diag_indices(m)]=deg+c*np.array([dcount(j) for j in range(1,m+1)])
    return M
def classes(m):
    r={}
    for l in primerange(isqrt(m)+1,m+1): r[m//l]=r.get(m//l,0)+1
    return r
# Lemma check: corank_p A_m^(c) >= sum_{m'} (r'-1) corank_p A_{m'}^(2c+1)
viol=0; tests=0
for c in (1,3,7):
  for p in (2,3,5,7,11,13):
    for m in range(2,90,3):
        cor=m-rank_p(A(m,c),p)
        b=sum((r-1)*(mm-rank_p(A(mm,2*c+1),p)) for mm,r in classes(m).items())
        tests+=1; viol+= cor<b
print('lemma tests',tests,'violations',viol)
# block identity check: submatrix of A_m^(c) on {j*l} equals A_{m'}^(2c+1)
m,c=97,1; l=23; mp=m//l
M=A(m,c); idx=[j*l-1 for j in range(1,mp+1)]
print('block identity holds:',np.array_equal(M[np.ix_(idx,idx)],A(mp,2*c+1)))
# p=7 via level-2: find m with class m'=11 having >=2 primes; then 7 | g_m predicted
for m in range(130,1200):
    if classes(m).get(11,0)>=2:
        print('m',m,'r_11=',classes(m)[11],' corank_7(G_m)=',m-rank_p(A(m,1),7)); break
