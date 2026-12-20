"""TwinReduce: exact reduction of an integer matrix S (e.g. reduced Laplacian) using twin structure (theorem T-F').
Returns (factors, Q): det S = +-prod det(F)^mult * det Q ; coker S is an extension of coker Q by (+) coker(F)^mult.
Vertex twins detected automatically (open: S[i,j]=0; closed: S[i,j]=w uniform). Block twins may be supplied."""
from collections import defaultdict
def to_sparse(M):
    n=len(M); R=[dict() for _ in range(n)]; C=[dict() for _ in range(n)]
    for i in range(n):
        row=M[i]
        for j in range(n):
            v=int(row[j])
            if v: R[i][j]=v; C[j][i]=v
    return R,C
def vertex_twin_pass(R,C,alive,factors):
    groups=defaultdict(list)
    ws=set()
    for i in alive:
        for j,v in R[i].items():
            if j!=i: ws.add(v)
    for i in alive:
        d=R[i].get(i,0)
        ro=frozenset((k,v) for k,v in R[i].items() if k!=i); co=frozenset((k,v) for k,v in C[i].items() if k!=i)
        groups[('o',d,ro,co)].append(i)
        for w in ws:
            groups[('c',w,d,ro|{(i,w)},co|{(i,w)})].append(i)
    used=set(); changed=False
    for key,mem in groups.items():
        mem=[x for x in mem if x not in used]
        if len(mem)<2: continue
        w=0 if key[0]=='o' else key[1]
        # verify pairwise coupling (closed twins must all be mutually coupled with w)
        rep,others=mem[0],mem[1:]
        if any(R[rep].get(o,0)!=w or R[o].get(rep,0)!=w for o in others): continue
        r=len(mem); d=R[rep].get(rep,0)
        factors.append(([[d-w]],r-1))
        for o in others:   # delete others
            for k in list(R[o]): C[k].pop(o,None)
            for k in list(C[o]): R[k].pop(o,None)
            R[o]={};C[o]={}; alive.discard(o); used.add(o)
        # representative row: r*F (outside) and diag d+(r-1)w
        for k in list(R[rep]):
            if k!=rep: R[rep][k]*=r; C[k][rep]=R[rep][k]
        nd=d+(r-1)*w
        if nd: R[rep][rep]=nd; C[rep][rep]=nd
        else: R[rep].pop(rep,None); C[rep].pop(rep,None)
        used.add(rep); changed=True
    return changed
def block_twin_reduce(R,C,alive,factors,families):
    """families: list of lists of equal-length index lists (twin blocks, consistently ordered); assumes no coupling between blocks (W=0)."""
    for fam in families:
        r=len(fam); F0=fam[0]
        B=[[R[a].get(b,0) for b in F0] for a in F0]
        factors.append((B,r-1))
        for blk in fam[1:]:
            for o in blk:
                for k in list(R[o]): C[k].pop(o,None)
                for k in list(C[o]): R[k].pop(o,None)
                R[o]={};C[o]={}; alive.discard(o)
        s=set(F0)
        for a in F0:
            for k in list(R[a]):
                if k not in s: R[a][k]*=r; C[k][a]=R[a][k]
def reduce(M, families=None, vertex=True, max_pass=50):
    R,C=to_sparse(M); alive=set(range(len(M))); factors=[]
    if families: block_twin_reduce(R,C,alive,factors,families)
    if vertex:
        for _ in range(max_pass):
            if not vertex_twin_pass(R,C,alive,factors): break
    idx=sorted(alive); pos={v:i for i,v in enumerate(idx)}
    Q=[[0]*len(idx) for _ in idx]
    for i in idx:
        for j,v in R[i].items(): Q[pos[i]][pos[j]]=v
    return factors,Q,idx
