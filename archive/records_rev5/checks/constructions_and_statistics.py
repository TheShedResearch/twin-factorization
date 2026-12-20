import flint,random,itertools
from math import isqrt,comb,prod
from sympy import primerange,factorint,primepi
def divs(n):
    D=[[] for _ in range(n+1)]
    for d in range(1,n+1):
        for m in range(d,n+1,d): D[m].append(d)
    return D
def Mn(n):
    D=divs(n); M=[[0]*(n-1) for _ in range(n-1)]
    for m in range(2,n+1):
        M[m-2][m-2]=len(D[m])+n//m-2
        for d in D[m]:
            if 1<d<m: M[m-2][d-2]=M[d-2][m-2]=-1
    return M
def cork(M,p): return len(M)-flint.nmod_mat(len(M),len(M[0]),[x%p for r in M for x in r],p).rank()
print("== rank bound  rk_p >= S_k(n)-S_k(n/2)-sum_{j<k}S_j(n)")
for n in (300,1000,2000,3000):
    sf={t:len(f) for t in range(2,n+1) if max((f:=factorint(t)).values())==1}
    S=lambda k,x:sum(1 for t,w in sf.items() if w==k and t<=x)
    M=Mn(n)
    for p,k in((3,2),(7,3),(5,4)):
        b=S(k,n)-S(k,n//2)-sum(S(j,n) for j in range(1,k)); c=cork(M,p)
        T=[t for t in sf if sf[t]==k and t>n//2]
        # sharper: exact number of distinct proper nontrivial divisors
        R={d for t in T for d in range(2,t//2+1) if t%d==0} if n<=1000 else None
        print(n,p,"bound",b,"distinct-row bound",len(T)-len(R) if R is not None else "-","true rank",c,"OK" if c>=b else "FAIL")
print("== core grid modes, explicit sparse multiplication by M_n over Z (mod p)")
def mulcheck(v,n,p,D=None):
    out={}
    for m,c in v.items():
        f=factorint(m); ds=[1]
        for q,e in f.items(): ds=[a*q**i for a in ds for i in range(e+1)]
        out[m]=out.get(m,0)+c*(len(ds)+n//m-2)
        for d in ds:
            if 1<d<m: out[d]=out.get(d,0)-c
        for k in range(2*m,n+1,m): out[k]=out.get(k,0)-c
    return all(x%p==0 for x in out.values())
def grid(n,p,k,c):
    hi=1
    while (hi+1)**k<=n: hi+=1
    P=[q for q in primerange(2,hi+1) if q**k*1.0>c**k*n]
    Ps=[P[i::k] for i in range(k)]; modes=prod(len(x)-1 for x in Ps)
    if modes<=0: return len(P),0,None
    ok=True
    for tr in range(5):
        pr=[random.sample(x,2) for x in Ps]; v={}
        for s in itertools.product((0,1),repeat=k): v[prod(pr[i][s[i]] for i in range(k))]=(-1)**sum(s)
        assert all(n/2<t<=n for t in v); assert all(max(factorint(t))<=isqrt(n) for t in v)
        ok&=mulcheck(v,n,p)
    return len(P),modes,ok
for n,p,k,c in((2600,3,2,.7072),(10**4,3,2,.7072),(10**6,3,2,.7072),(10**6,7,3,.794),(10**8,7,3,.794),(10**8,5,4,.841),(10**10,5,4,.841),(10**12,31,5,.8706),(10**15,31,5,.8706)): print(n,p,"primes,modes,kernel:",grid(n,p,k,c))
print("== p=2 grid")
for n in (10**4,10**5,10**6,9*10**6):
    P=[q for q in primerange(2,isqrt(n)+1) if n/5<q*q<=n/4]; A,B=P[::2],P[1::2]; m=(len(A)-1)*(len(B)-1)
    if m<=0: print(n,m); continue
    ok=True
    for _ in range(5):
        a=random.sample(A,2);b=random.sample(B,2);v={}
        for i in(0,1):
            for j in (0,1):
                for t in (1,3,4): v[a[i]*b[j]*t]=(-1)**(i+j)
        ok&=mulcheck(v,n,2)
    print(n,m,ok)
print("== stats")
def two(k,N,q):
    pm=[comb(N,i)*q**i*(1-q)**(N-i) for i in range(N+1)]; return sum(x for x in pm if x<=pm[k]*(1+1e-9))
W=lambda p:prod(1-p**-(2*i+1) for i in range(30))
print("19: vs Wood",W(19),two(73,84,W(19)))
for p,z in((13,82),(17,73),(19,73),(23,0),(29,0),(31,83)):pass
for p,z in((13,79),(17,82),(19,73),(23,78),(29,82),(31,83)): print(p,z,"vs W",round(two(z,84,W(p)),4),"vs 0.90",round(two(z,84,.9),5))
print("== no-detQ counterexample; signs")
print(flint.fmpz_mat([[1,-1],[-1,1]]).snf())
