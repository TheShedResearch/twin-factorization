import sys; sys.path.insert(0,'/home/claude/rev/mine')
import flint
from sympy import factorint
def S(n):
    s={}
    for t in range(2,n+1):
        f=factorint(t)
        if max(f.values())==1: s[t]=len(f)
    return s
def M(n):
    R=[[0]*(n-1) for _ in range(n-1)]
    for m in range(2,n+1):
        for k in range(2*m,n+1,m): R[m-2][k-2]=R[k-2][m-2]=-1
    for m in range(2,n+1): R[m-2][m-2]=1+sum(1 for x in R[m-2] if x)
    return R
for n in (60,300,1000,2000,3000):
    s=S(n); c=lambda j,x:sum(1 for t,w in s.items() if w==j and t<=x); Mn=M(n)
    for p,k in((3,2),(7,3),(5,4),(3,4)):
        r=n-1-flint.nmod_mat(n-1,n-1,[x%p for q in Mn for x in q],p).rank()
        T=[t for t in s if s[t]==k and 2*t>n]; D=set()
        for t in T:
            ds=[1]
            for q in factorint(t): ds+=[d*q for d in ds]
            D|={d for d in ds if 1<d<t}
        print(n,p,k,"S-bound(n/2)",len(T)-sum(c(j,n//2) for j in range(1,k)),"distinct",len(T)-len(D),"rank",r, r>=len(T)-len(D)>=len(T)-sum(c(j,n//2) for j in range(1,k)))
