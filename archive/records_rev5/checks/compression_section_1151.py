# independent checks: (a) exact seq / similarity incl. singular Q, (b) section criterion T=XQ+DY, (c) 1151 in swap eigenspace
import random,flint,itertools
from math import prod,gcd
random.seed(7)
def snf(M): 
    A=flint.fmpz_mat(M).snf(); return sorted(abs(int(A[i,i])) for i in range(A.nrows()))
def det(M): return int(flint.fmpz_mat(M).det())
def mk(a,c,r,h=3):
    R=lambda x,y:[[random.randint(-h,h) for _ in range(y)] for _ in range(x)]
    A,E,F,B,W=R(c,c),R(c,a),R(a,c),R(a,a),R(a,a)
    N=c+r*a;S=[[0]*N for _ in range(N)]
    def put(i,j,X):
        for u,row in enumerate(X):
            for v,x in enumerate(row):S[i+u][j+v]=x
    if c: put(0,0,A)
    for i in range(r):
        if c: put(0,c+i*a,E);put(c+i*a,0,F)
        for j in range(r): put(c+i*a,c+j*a,B if i==j else W)
    D=[[B[i][j]-W[i][j] for j in range(a)] for i in range(a)]
    Q=[(A[i]+E[i]) for i in range(c)]+[[r*x for x in F[i]]+[B[i][j]+(r-1)*W[i][j] for j in range(a)] for i in range(a)]
    K=[q+[0]*a for q in Q]+[F[i]+W[i]+D[i] for i in range(a)]
    return S,D,Q,K,[F[i]+W[i] for i in range(a)]
bad=sg=0;sp={}
for t in range(600):
    a,c,r=random.randint(1,2),random.randint(0,2),random.randint(2,4)
    S,D,Q,K,T=mk(a,c,r)
    full=K+[]; n=len(K); m=(r-2)*a
    big=[row+[0]*m for row in K]
    for i in range(r-2):
        for u in range(a): big.append([0]*(n+i*a)+D[u]+[0]*((r-3-i)*a))
    if snf(S)!=snf(big) or det(S)!=det(D)**(r-1)*det(Q): bad+=1
    if det(Q)==0 or det(D)==0: sg+=1; continue
    # splitting: iso test vs solvability of T=XQ+DY over Z (linear system)
    q=len(Q)
    iso=snf(K)==snf([row+[0]*a for row in Q]+[[0]*q+d for d in D])
    nv=a*q+a*q; rows=[];rhs=[]
    for i in range(a):
        for j in range(q):
            co=[0]*nv
            for k in range(q): co[i*q+k]+=Q[k][j]
            for k in range(a): co[a*q+k*q+j]+=D[i][k]
            rows.append(co);rhs.append(T[i][j])
    s1=[x for x in snf2(rows)] if False else None
    A1=flint.fmpz_mat(rows).snf();A2=flint.fmpz_mat([x+[y] for x,y in zip(rows,rhs)]).snf()
    g=lambda A:[abs(int(A[i,i])) for i in range(min(A.nrows(),A.ncols()))]
    solv=g(A1)==g(A2)
    sp[(iso,solv)]=sp.get((iso,solv),0)+1
print("compression+det(sign +) failures",bad,"of 600; singular",sg,"; (iso,criterion solvable):",sp)
def mul(a,b):
    z=0
    while b:
        if b&1:z^=a
        a<<=1;b>>=1
    return z
def poly(N):
    V=range(1,2**(N+1)); M={}; 
    nb={v:set() for v in V}; 
    for a in V:
        for b in V:
            if b>1 and a.bit_length()+b.bit_length()-1<=N+1:
                c=mul(a,b); nb[a].add(c);nb[c].add(a)
    return nb
nb=poly(6);vs=[v for v in nb if v!=1];ix={v:i for i,v in enumerate(vs)}
M=[[0]*len(vs) for _ in vs]
for v in vs:
    M[ix[v]][ix[v]]=len(nb[v])
    for u in nb[v]:
        if u!=1:M[ix[v]][ix[u]]=-1
d=det(M);v=0
while d%1151==0:d//=1151;v+=1
def div(x,p):
    q=0
    while x.bit_length()>=p.bit_length(): s=x.bit_length()-p.bit_length();x^=p<<s;q|=1<<s
    return q,x
def val(x,p):
    e=0
    while True:
        q,r=div(x,p)
        if r or x.bit_length()<p.bit_length():return e,x
        x=q;e+=1
a,b=0b1011,0b1101
def sw(x):
    i,x=val(x,a);j,x=val(x,b)
    for _ in range(i):x=mul(x,b)
    for _ in range(j):x=mul(x,a)
    return x
# swap automorphism?
moved=[v for v in vs if sw(v)!=v]
aut=all((sw(u) in nb[sw(v)])==(u in nb[v]) for v in vs for u in vs)
pairs=[(v,sw(v)) for v in moved if v<sw(v)]
T=[[M[ix[p]][ix[x]]-M[ix[p]][ix[y]] for x,y in pairs] for p,_ in pairs]
from sympy import factorint
print("v1151(tau D_6)",v,"swap aut",aut,"pairs",len(pairs),factorint(abs(det(T))))
