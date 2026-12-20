import numpy as np, subprocess
from sympy import primerange
from ff import write
def SG(k):
    # vertices as integer coordinate pairs on triangular lattice, build recursively
    tri=[((0,0),(1,0),(0,1))]
    for _ in range(k):
        new=[]
        for a,b,c in tri:
            A=(2*a[0],2*a[1]);B=(2*b[0],2*b[1]);C=(2*c[0],2*c[1])
            ab=((A[0]+B[0])//2,(A[1]+B[1])//2); ac=((A[0]+C[0])//2,(A[1]+C[1])//2); bc=((B[0]+C[0])//2,(B[1]+C[1])//2)
            new+= [(A,ab,ac),(ab,B,bc),(ac,bc,C)]
        tri=[tuple((x[0],x[1]) for x in t) for t in new]
    E=set()
    for a,b,c in tri:
        for u,v in ((a,b),(b,c),(a,c)): E.add(tuple(sorted((u,v))))
    V=sorted({x for e in E for x in e}); idx={v:i for i,v in enumerate(V)}
    n=len(V); L=np.zeros((n,n),dtype=np.int64)
    for u,v in E: i,j=idx[u],idx[v]; L[i,j]-=1;L[j,i]-=1;L[i,i]+=1;L[j,j]+=1
    return L
PR=list(primerange(2,200))
for k in range(1,7):
    L=SG(k); write(L[1:,1:],f'sg{k}.bin')
    out=subprocess.run(['./grank',f'sg{k}.bin']+list(map(str,PR)),capture_output=True,text=True).stdout.split()
    nz={p:int(r) for p,r in zip(PR,out) if int(r)>0}
    print('SG',k,'vertices',L.shape[0],' p-ranks (nonzero, p<200):',nz)
