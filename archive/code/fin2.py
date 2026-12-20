import json
from math import isqrt
from collections import Counter, defaultdict
from sympy import primerange, isprime
from rk import rank_p
import gadget as Gd
R={}
for f in ['ranks_25_470.json','ranks_471_620.json']:
    R.update({int(k):v for k,v in json.load(open(f)).items()})
R2={}
for f in ['r1113_100_480.json','r1113_481_620.json']:
    R2.update({int(k):v for k,v in json.load(open(f)).items()})
eps=[]
for n in sorted(R):
    if n<100: continue
    E=0; adj=defaultdict(list)
    for k in range(n//2+1,n+1):
        for q in primerange(2,isqrt(k)+1):
            if k%q==0 and isprime(k//q) and q!=k//q:
                E+=1; adj[q].append(k//q); adj[k//q].append(q)
    col={}; cb=0
    for v in adj:
        if v in col: continue
        col[v]=0; st=[v]; bip=True
        while st:
            u=st.pop()
            for w in adj[u]:
                if w not in col: col[w]=1-col[u]; st.append(w)
                elif col[w]==col[u]: bip=False
        cb+=bip
    eps.append(R[n][1]-(E-len(adj)+cb))
print('p=3 rank - (E-V+c_bip):',dict(sorted(Counter(eps).items())),'min',min(eps))
# residual vs r_m mod p
gm={m:{p:m-rank_p(Gd.G(m).copy(),p) for p in (5,7,11,13)} for m in range(1,40)}
def rcount(n):
    r={}
    for q in primerange(isqrt(n)+1,n+1): r[n//q]=r.get(n//q,0)+1
    return r
for p,mm,src,idx in [(5,2,R,2),(7,3,R,3),(11,4,R2,0),(13,22,R2,1)]:
    tab=defaultdict(list)
    for n in sorted(src):
        if n<100 or n not in R2: continue
        r=rcount(n); b=sum((c-1)*gm[m][p] for m,c in r.items() if m<40)
        tab[r.get(mm,0)%p==0].append(src[n][idx]-b)
    print(f'p={p}, m={mm}:', {k:(len(v),round(sum(v)/len(v),3)) for k,v in tab.items()}, '(key: p | r_m ; value: count, mean residual)')
