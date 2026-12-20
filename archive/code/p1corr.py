import json
from collections import Counter
from sigma import sigma
R={}
for f in ['../ranks_25_470.json','../ranks_471_620.json']: R.update({int(k):v for k,v in json.load(open(f)).items()})
def p1(n,p):
    k=n.bit_length()-1   # 2^k <= n
    return int(n<3*2**(k-1) and (k+1)%p==0)
for i,p in enumerate([2,3,5,7]):
    d=[];dc=[]
    for n in sorted(R):
        if n<100: continue
        x=R[n][i]-sigma(n,p); d.append(x); dc.append(x-p1(n,p))
    f=lambda L:{k:round(v/len(L),3) for k,v in sorted(Counter(L).items())}
    print(p,'delta',f(d),'\n   delta - P1',f(dc),'min',min(dc))
