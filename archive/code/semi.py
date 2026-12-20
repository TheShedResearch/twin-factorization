import json
from sympy import primerange, isprime
R={}
for f in ['ranks_4_24.json','ranks_25_470.json','ranks_471_620.json']:
    R.update({int(k):v for k,v in json.load(open(f)).items()})
for n in [200,300,400,500,600,620]:
    if n not in R: continue
    E=[(q,k//q) for k in range(n//2+1,n+1) for q in primerange(2,int(k**.5)+1) if k%q==0 and isprime(k//q) and q!=k//q]
    V=set(); adj={}
    for a,b in E:
        V|={a,b}; adj.setdefault(a,[]).append(b); adj.setdefault(b,[]).append(a)
    seen=set(); c=0
    for v in V:
        if v in seen: continue
        c+=1; st=[v]; seen.add(v)
        while st:
            u=st.pop()
            for w in adj[u]:
                if w not in seen: seen.add(w); st.append(w)
    print(n,'3-rank',R[n][1],' semiprime cycle rank E-V+c =',len(E)-len(V)+c)
