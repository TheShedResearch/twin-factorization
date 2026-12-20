import sys, random
sys.path.insert(0,'/home/claude/research_package/divjac')
from divjac.invariants import invariant_factors
random.seed(3)
R=lambda p,q:[[random.randint(-3,3) for _ in range(q)] for _ in range(p)]
def nt(f): return sorted(x for x in f if abs(x)!=1)
def bd(*Ms):
    n=sum(len(M) for M in Ms); D=[[0]*n for _ in range(n)]; o=0
    for M in Ms:
        for i in range(len(M)):
            for j in range(len(M)): D[o+i][o+j]=M[i][j]
        o+=len(M)
    return D
fails=0; strict=0
for t in range(400):
    c=random.randint(0,3); a=random.randint(1,3); r=random.randint(2,5)
    A=R(c,c);E=R(c,a);F=R(a,c);B=R(a,a);W=R(a,a)
    for i in range(a): B[i][i]+=random.choice([4,6,8,9,12])
    n=c+r*a; S=[[0]*n for _ in range(n)]
    idx=lambda i:list(range(c+i*a,c+(i+1)*a))
    for i in range(c):
        for j in range(c): S[i][j]=A[i][j]
    for q in range(r):
        I=idx(q)
        for x in range(c):
            for y in range(a): S[x][I[y]]=E[x][y]; S[I[y]][x]=F[y][x]
        for q2 in range(r):
            J=idx(q2); M=B if q==q2 else W
            for x in range(a):
                for y in range(a): S[I[x]][J[y]]=M[x][y]
    BW=[[B[i][j]-W[i][j] for j in range(a)] for i in range(a)]
    BrW=[[B[i][j]+(r-1)*W[i][j] for j in range(a)] for i in range(a)]
    # core in coords (x, z, w2): rows core, summed, twin2
    m=c+2*a; K=[[0]*m for _ in range(m)]
    for i in range(c):
        for j in range(c): K[i][j]=A[i][j]
        for j in range(a): K[i][c+j]=E[i][j]
    for i in range(a):
        for j in range(c): K[c+i][j]=r*F[i][j]; K[c+a+i][j]=F[i][j]
        for j in range(a):
            K[c+i][c+j]=BrW[i][j]; K[c+a+i][c+j]=W[i][j]; K[c+a+i][c+a+j]=BW[i][j]
    lhs=nt(invariant_factors(S)); rhs=nt(invariant_factors(bd(*([BW]*(r-2)),K)))
    if lhs!=rhs: fails+=1
    # also: is the r-1 extension strictly non-split while r-2 version holds? compare with naive full split
    Q=[[0]*(c+a) for _ in range(c+a)]
    for i in range(c):
        for j in range(c): Q[i][j]=A[i][j]
        for j in range(a): Q[i][c+j]=E[i][j]
    for i in range(a):
        for j in range(c): Q[c+i][j]=r*F[i][j]
        for j in range(a): Q[c+i][c+j]=BrW[i][j]
    full=nt(invariant_factors(bd(*([BW]*(r-1)),Q)))
    if full!=lhs: strict+=1
print('fails',fails,'cases where full (r-1) split fails',strict,'of 400')
