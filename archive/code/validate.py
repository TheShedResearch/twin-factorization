import json
from collections import Counter
from sigma import sigma
P=[2,3,5,7,11,13,17,19,23,29,31]
rows={}
for f in ['outA.txt','outB.txt']:
    for l in open(f):
        a=list(map(int,l.split())); rows[a[0]]=a[1:]
def W(p,r):
    c=1.0
    for k in range(40): c*=1-p**-(2*k+1)
    d=1.0
    for i in range(1,r+1): d*=1-p**-i
    return c*p**(-r*(r+1)/2)/d
def p1(n,p):
    k=n.bit_length()-1; return int(n<3*2**(k-1) and (k+1)%p==0)
D={}
for n in sorted(rows):
    D[n]={p:rows[n][i]-sigma(n,p) for i,p in enumerate(P)}
json.dump({'ranks':rows,'delta':D},open('validation_results.json','w'))
print('N =',len(D),' n range',min(D),max(D))
print('negative deltas:',[(n,p,d) for n in D for p,d in D[n].items() if d<0])
f=lambda L:{k:round(v/len(L),3) for k,v in sorted(Counter(L).items())}
for p in P:
    L=[D[n][p] for n in D]; Lc=[D[n][p]-p1(n,p) for n in D]
    ge2=sum(1 for x in L if x>=2)
    fail = (p>=7) and ((ge2>=3 and ge2/len(L) > 5*(1-W(p,0)-W(p,1))) or abs(L.count(0)/len(L)-W(p,0))>0.10)
    print(f'p={p:2d} delta {f(L)}  | minus P1 {f(Lc)} | W {W(p,0):.3f}/{W(p,1):.3f}/{W(p,2):.3f}  C1-failure-criterion: {fail if p>=7 else "n/a"}')
print('P1 predictions: p=11 on [1024,1536):', [D[n][11] for n in D if 1024<=n<1536])
print('                p=2,3 on [2048,2600]:', [(D[n][2],D[n][3]) for n in D if n>=2048])
