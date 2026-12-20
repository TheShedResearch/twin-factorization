import sys, json
from exp2 import mat
from rk import rank_p
lo,hi=int(sys.argv[1]),int(sys.argv[2]); P=[11,13]; res={}
for n in range(lo,hi+1):
    if all(n%q for q in range(2,int(n**.5)+1)): continue
    M=mat(n); res[n]=[M.shape[0]-rank_p(M.copy(),p) for p in P]
json.dump(res,open(f'r1113_{lo}_{hi}.json','w')); print('done')
