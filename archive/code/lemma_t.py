import numpy as np, random, subprocess
from rk import rank_p
from ff import write
def A_of(rel,w):  # rel[i][j]=1 iff i<j in poset (strict)
    R=np.array(rel,dtype=np.int64); S=R+R.T; n=len(R)
    L=-S; L[np.diag_indices(n)]=S.sum(1); h=R.sum(0)+1
    return L+(w-1)*np.diag(h)
def closure(R):
    R=R.copy(); n=len(R)
    for k in range(n):
        R|=np.outer(R[:,k],R[k,:]).astype(bool)
    return R
def times_chain(R,t):
    n=len(R); N=n*t; X=np.zeros((N,N),dtype=bool)
    for a in range(n):
        for s in range(t):
            for b in range(n):
                for u in range(t):
                    if (a,s)!=(b,u) and (a==b or R[a,b]) and s<=u: X[a*t+s,b*t+u]=True
    return X
# Part 1: random posets, check block identity for t=2..4
ok=True
for trial in range(30):
    n=random.randint(3,9); R=np.triu(np.random.rand(n,n)<0.35,1); R=closure(R)
    t=random.randint(2,4); w=random.randint(1,5)
    X=times_chain(R,t); top=[a*t+(t-1) for a in range(n)]
    ok&=np.array_equal(A_of(X,w)[np.ix_(top,top)],A_of(R,t*w))
print('block identity A_{PxC_t}^(w)|top == A_P^(t w) on 30 random posets:',ok)
# Part 2: iterated twin family X_k = Q x [t-1]  +  r copies of Q on top, Q=X_{k-1}
def build(k,t,r):
    R=np.zeros((1,1),dtype=bool)
    for _ in range(k):
        n=len(R); low=times_chain(R,t-1) if t>1 else np.zeros((0,0),bool)
        nl=len(low); N=nl+r*n; X=np.zeros((N,N),dtype=bool); X[:nl,:nl]=low
        for c in range(r):
            off=nl+c*n
            X[off:off+n,off:off+n]=R
            for a in range(n):
                for b in range(n):
                    for s in range(t-1):
                        if a==b or R[b,a]: X[b*(t-1)+s, off+a]=True
        R=X
    return R
from sympy import primerange
PR=list(primerange(2,60))
for k in range(1,6):
    R=build(k,3,2); M=A_of(R,1)[1:,1:]   # Laplacian reduced at a minimal element
    write(M,'tw.bin')
    out=subprocess.run(['./grank','tw.bin']+list(map(str,PR)),capture_output=True,text=True).stdout.split()
    print('t=3,r=2,depth',k,'size',len(R),' nonzero p-ranks:',{p:int(x) for p,x in zip(PR,out) if int(x)>0}, '  3^k-1 =',3**k-1)
