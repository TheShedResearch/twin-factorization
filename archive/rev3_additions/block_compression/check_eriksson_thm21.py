import sys, random, itertools
sys.path.insert(0,'/home/claude/research_package/divjac')
from divjac.invariants import invariant_factors, det
import numpy as np
random.seed(7)
def nontriv(f): return [x for x in f if abs(x)!=1]
def lap(adj):
    n=len(adj); L=[[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i!=j and adj[i][j]: L[i][j]=-1
        L[i][i]=sum(adj[i][j] for j in range(n) if j!=i)
    return L
fails=0; trials=0
for t in range(300):
    k=random.randint(2,4)
    while True:
        H=[[0]*k for _ in range(k)]
        for i in range(k):
            for j in range(i+1,k):
                if random.random()<0.6: H[i][j]=H[j][i]=1
        # connected?
        seen={0}; st=[0]
        while st:
            u=st.pop()
            for v in range(k):
                if H[u][v] and v not in seen: seen.add(v); st.append(v)
        if len(seen)==k: break
    m=[random.randint(1,4) for _ in range(k)]; eps=[random.randint(0,1) for _ in range(k)]
    verts=[(i,a) for i in range(k) for a in range(m[i])]; N=len(verts)
    adj=[[0]*N for _ in range(N)]
    for x,(i,a) in enumerate(verts):
        for y,(j,b) in enumerate(verts):
            if x==y: continue
            if i==j: adj[x][y]=eps[i]
            else: adj[x][y]=H[i][j]
    L=lap(adj)
    c=[sum(H[i][j]*m[j] for j in range(k)) for i in range(k)]
    beta=[c[i]+eps[i]*m[i] for i in range(k)]
    S=[i for i in range(k) if m[i]>=2]
    # Eriksson core
    Lwt=[[ (c[i] if i==j else 0) - m[i]*H[i][j] for j in range(k)] for i in range(k)]
    Ae=[[H[i][j]+(eps[i] if i==j else 0) for j in range(k)] for i in S]
    core=[Lwt[i]+[0]*len(S) for i in range(k)]+[[-Ae[r][j] for j in range(k)]+[beta[S[r]] if q==r else 0 for q in range(len(S))] for r in range(len(S))]
    lhs=sorted(nontriv(invariant_factors(L)))
    blocks=[beta[i] for i in S for _ in range(m[i]-2)]
    # SNF of direct sum: compute from block-diag matrix
    n2=len(blocks)+len(core)
    D=[[0]*n2 for _ in range(n2)]
    for q,b in enumerate(blocks): D[q][q]=b
    o=len(blocks)
    for a in range(len(core)):
        for b in range(len(core)): D[o+a][o+b]=core[a][b]
    rhs=sorted(nontriv(invariant_factors(D)))
    # tau formula
    red=[row[1:] for row in Lwt[1:]]
    tau_E = (np.prod([beta[i]**(m[i]-1) for i in range(k)],dtype=object)*(det(red) if k>1 else 1))
    Lred=[row[1:] for row in L[1:]]
    tau=det(Lred)
    trials+=1
    ok = (lhs==rhs) and (tau_E == m[0]*tau)
    if not ok:
        fails+=1
        if fails<4: print('FAIL',H,m,eps,lhs,rhs,tau,tau_E)
print('trials',trials,'fails',fails)
