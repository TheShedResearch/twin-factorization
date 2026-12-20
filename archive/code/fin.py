import json
from math import isqrt
from collections import Counter
from sympy import primerange, isprime
from rk import rank_p
import gadget as Gd
R={}
for f in ['r1113_100_480.json','r1113_481_620.json']:
    R.update({int(k):v for k,v in json.load(open(f)).items()})
P=[11,13]
gm={m:[m-rank_p(Gd.G(m).copy(),p) for p in P] for m in range(1,40)}
def pred(p,r):
    c=1.0
    for k in range(40): c*=1-p**-(2*k+1)
    d=1.0
    for i in range(1,r+1): d*=1-p**-i
    return c*p**(-r*(r+1)/2)/d
res={p:[] for p in P}
for n in sorted(R):
    r={}
    for q in primerange(isqrt(n)+1,n+1):
        m=n//q; r[m]=r.get(m,0)+1
    for i,p in enumerate(P):
        b=sum((c-1)*gm[m][i] for m,c in r.items())
        res[p].append(R[n][i]-b)
for p in P:
    C=Counter(res[p]);N=len(res[p])
    print(p,'residual',{k:round(v/N,3) for k,v in sorted(C.items())},'pred',{k:round(pred(p,k),3) for k in range(3)},'N',N)
# p=3 epsilon over all n
R3={}
for f in ['ranks_25_470.json','ranks_471_620.json']:
    R3.update({int(k):v for k,v in json.load(open(f)).items()})
eps=[]
for n in sorted(R3):
    if n<100: continue
    E=0; V=set(); adj={}
    for k in range(n//2+1,n+1):
        for q in primerange(2,isqrt(k)+1):
            if k%q==0 and isprime(k//q) and q!=k//q:
                E+=1; a,b=q,k//q; V|={a,b}; adj.setdefault(a,[]).append(b); adj.setdefault(b,[]).append(a)
    seen=set(); c=0
    for v in V:
        if v in seen: continue
        c+=1; st=[v]; seen.add(v)
        while st:
            u=st.pop()
            for w in adj[u]:
                if w not in seen: seen.add(w); st.append(w)
    eps.append(R3[n][1]-(E-len(V)+c))
C=Counter(eps); print('p=3: rank_3 - beta1(Gamma_n):',{k:round(v/len(eps),3) for k,v in sorted(C.items())},'N',len(eps))
