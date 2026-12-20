import numpy as np, subprocess, math
from sympy import nextprime
from sympy.ntheory.modular import crt
from ff import divgraph, write
def tau(N):
    P,A=divgraph(2,N); L=-A.astype(np.int64); L[np.diag_indices(len(P))]=A.sum(1); M=L[1:,1:]
    write(M,'fft.bin')
    logH=sum(0.5*math.log(float((r.astype(float)**2).sum())) for r in M)
    need=int(logH/math.log(2**31))+3; ps=[];p=2**31
    for _ in range(need): p=nextprime(p); ps.append(p)
    out=subprocess.run(['./gdet','fft.bin'],input='\n'.join(map(str,ps)),capture_output=True,text=True).stdout.split()
    r,mod=crt(ps,list(map(int,out))); return int(r) if r<=mod//2 else int(r-mod)
def v(x,p):
    e=0
    while x%p==0: x//=p; e+=1
    return e
for N in (7,8,9):
    t=tau(N); print('N',N,'v_13716893 =',v(t,13716893),' v_850974644323751 =',v(t,850974644323751),' v_631 =',v(t,631),' v_1151 =',v(t,1151))
