import json, math
from collections import Counter
R = {}
for f in ['ranks_4_24.json','ranks_25_470.json','ranks_471_620.json']:
    R.update({int(k): v for k, v in json.load(open(f)).items()})
ns = sorted(R)
def pred(p, r):
    c = 1.0
    for k in range(60): c *= 1 - p**-(2*k+1)
    d = 1.0
    for i in range(1, r+1): d *= 1 - p**-i
    return c * p**(-r*(r+1)/2) / d
P = [2,3,5,7]
for half, sel in [('all', ns), ('n<=310', [n for n in ns if n<=310]), ('n>310', [n for n in ns if n>310])]:
    print(f'== {half}: {len(sel)} composite n')
    for i, p in enumerate(P):
        C = Counter(R[n][i] for n in sel)
        obs = ' '.join(f'r{r}:{C.get(r,0)/len(sel):.3f}({pred(p,r):.3f})' for r in range(4))
        print(f' p={p} {obs}  mean={sum(R[n][i] for n in sel)/len(sel):.3f}')
# joint independence check p=2,3
sel=ns
a=sum(1 for n in sel if R[n][0]==0)/len(sel); b=sum(1 for n in sel if R[n][1]==0)/len(sel)
ab=sum(1 for n in sel if R[n][0]==0 and R[n][1]==0)/len(sel)
print('P(2∤)P(3∤)=',round(a*b,3),' joint=',round(ab,3))
# dependence on n mod p
for i,p in enumerate(P):
    for res in range(p):
        s=[n for n in ns if n%p==res]
        print(p,res,len(s), round(sum(1 for n in s if R[n][i]==0)/len(s),3), end=' | ')
    print()
