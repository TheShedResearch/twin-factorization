import numpy as np, sys
exec(open('p3.py').read().split("res=[]")[0])
n=int(sys.argv[1])
M=mat(n); N=M.shape[0]
# rebuild good vectors (copy of loop body)
src=open('p3.py').read(); body=src.split("for n in ns:\n")[1].split("    res.append")[0]
body='\n'.join(l[4:] for l in body.split('\n'))
exec(body)
G=np.array(good)%p
_,K=nullspace_p(M,p)
# find kernel vectors not in span(G): reduce each K vector against G-span and keep new ones; then sparsify
basis=list(G); new=[]
r0=rank_p(np.array(basis).copy(),p)
for v in K:
    r1=rank_p(np.array(basis+[v]).copy(),p)
    if r1>r0: basis.append(v); new.append(v); r0=r1
print('n',n,'residual dim',len(new))
for v in new:
    # sparsify: subtract combos of G to kill coordinates? just print support size and smallest-support entries
    sup=[(i+2,int(v[i])) for i in np.nonzero(v)[0]]
    print(' support',len(sup),sup[:30])
