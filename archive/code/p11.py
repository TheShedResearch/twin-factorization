import subprocess
from math import isqrt
from resid import Qn
from ff import write
hit=[]
for n in range(300,621):
    if all(n%t for t in range(2,isqrt(n)+1)): continue
    write(Qn(n),'q.bin')
    x=int(subprocess.run(['./grank','q.bin','11'],capture_output=True,text=True).stdout.split()[0])
    hit.append((n,x))
runs=[];cur=None
for n,x in hit:
    if cur and cur[2]==x: cur[1]=n
    else:
        if cur: runs.append(tuple(cur))
        cur=[n,n,x]
runs.append(tuple(cur))
print([r for r in runs if r[2]>0])
