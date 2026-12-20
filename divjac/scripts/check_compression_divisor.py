import sys; import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import numpy as np
from divjac import graphs, fibres
from divjac.invariants import invariant_factors
def compress(M, fams):
    M=np.array(M,dtype=object); n=len(M); drop=[]; blocks=[]
    for fam in fams:
        r=len(fam); a=len(fam[0])
        if r<3: continue
        Pinv=np.identity(n,dtype=object); P=np.identity(n,dtype=object)
        b=fam
        for t in range(a):
            # P^{-1}
            Pinv[b[0][t],:]=0
            for i in range(r): Pinv[b[0][t],b[i][t]]=1
            for i in range(2,r): Pinv[b[i][t],b[1][t]]=-1
            # P
            P[:,b[1][t]]=0; P[b[1][t],b[1][t]]=1; P[b[0][t],b[1][t]]=-(r-1)
            for i in range(2,r): P[b[i][t],b[1][t]]=1; P[b[0][t],b[i][t]]=-1
        assert (Pinv.dot(P)==np.identity(n,dtype=object)).all()
        M=Pinv.dot(M).dot(P)
        B=M[np.ix_(b[0],b[0])]  # not used
        for i in range(2,r):
            idx=b[i]; others=[k for k in range(n) if k not in idx]
            assert not M[np.ix_(idx,others)].any() and not M[np.ix_(others,idx)].any(), "not decoupled"
            blocks.append(M[np.ix_(idx,idx)].tolist()); drop+=idx
    keep=[k for k in range(n) if k not in drop]
    return blocks, M[np.ix_(keep,keep)].tolist()
def nt(f): return sorted(x for x in f if abs(x)!=1)
for n in [30,54]:
    M=graphs.divisor(n); fams=fibres.divisor_families(n)
    blocks,core=compress(M,fams)
    lhs=nt(invariant_factors(M))
    rhs=nt(sum((invariant_factors(B) for B in blocks),[])+invariant_factors(core))
    print(n, len(M), len(core), len(blocks), lhs==rhs)
print('--- blockdiag check')
def bd(Ms):
    n=sum(len(m) for m in Ms); D=[[0]*n for _ in range(n)]; o=0
    for m in Ms:
        for i in range(len(m)):
            for j in range(len(m)): D[o+i][o+j]=int(m[i][j])
        o+=len(m)
    return D
for n in [86,100,120,150,200]:
    M=graphs.divisor(n); fams=fibres.divisor_families(n)
    blocks,core=compress(M,fams)
    print(n, nt(invariant_factors(M))==nt(invariant_factors(bd(blocks+[core]))))
