import numpy as np, subprocess, math
from sympy import nextprime, factorint
from sympy.ntheory.modular import crt
from ff import divgraph, write
for N in range(2,9):
    P,A=divgraph(2,N); L=-A.astype(np.int64); L[np.diag_indices(len(P))]=A.sum(1); M=L[1:,1:]
    write(M,'fft.bin')
    logH=sum(0.5*math.log(float((r.astype(float)**2).sum())) for r in M)   # Hadamard bound
    need=int(logH/math.log(2**31))+3
    ps=[];p=2**31
    for _ in range(need): p=nextprime(p); ps.append(p)
    out=subprocess.run(['./gdet','fft.bin'],input='\n'.join(map(str,ps)),capture_output=True,text=True).stdout.split()
    r,mod=crt(ps,list(map(int,out)))
    tau=int(r) if r<=mod//2 else int(r-mod)
    f=factorint(tau,limit=10**6); co=tau
    for q,e in f.items():
        if q<10**6: co//=q**e
    small={q:e for q,e in f.items() if q<10**6}
    print(f'N={N} vertices={len(P)} digits={len(str(tau))} small factors={small} cofactor>1e6: {"none" if co==1 else str(len(str(co)))+" digits"}')
