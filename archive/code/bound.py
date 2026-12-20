import json, numpy as np
from rk import rank_p as rank_mod_p
R={}
for f in ['ranks_4_24.json','ranks_25_470.json','ranks_471_620.json']:
    R.update({int(k):v for k,v in json.load(open(f)).items()})
def d(k): return sum(1 for i in range(1,k+1) if k%i==0)
D=[0]+[d(k) for k in range(1,700)]
P=[2,3,5,7]
out=[]
for n in sorted(R):
    if n<40 or n%10: continue
    row=[n]
    for i,p in enumerate(P):
        S=[k for k in range(n//2+1,n+1) if (D[k]-1)%p==0 and D[k]>2]
        # columns: k in S ; rows: proper divisors 2..k-1 ; entries -1
        if S:
            B=np.zeros((n,len(S)),dtype=np.int64)
            for c,k in enumerate(S):
                for e in range(2,k):
                    if k%e==0: B[e,c]=p-1
            lb=len(S)-rank_mod_p(B.T.copy(),p)
        else: lb=0
        row.append(f'{R[n][i]}>={lb}')
    out.append(row); print(*row)
