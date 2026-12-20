import sys, time, resource, json
import flint; sys.set_int_max_str_digits(0)
from graphs import *
from twinreduce import reduce
kind,n,mode,task=sys.argv[1],int(sys.argv[2]),sys.argv[3],sys.argv[4]
P=1000003
gen={'divisor':divisor,'coprime':coprime,'hyperbola':hyperbola,'er':er,'sg':sierpinski}[kind]
M=gen(n); size=len(M); t0=time.time()
out={'kind':kind,'n':n,'size':size,'mode':mode,'task':task}
if mode=='flint':
    if task=='det': d=flint.fmpz_mat(M.tolist()).det(); out['digits']=len(str(abs(int(d))))
    else: out['corank']=size-flint.nmod_mat(M.tolist(),P).rank()
else:
    fam=divisor_families(n) if kind=='divisor' else None
    f,Q,idx=reduce(M.tolist(),families=fam); t1=time.time(); out['reduce_s']=round(t1-t0,3); out['qsize']=len(Q)
    if task=='det':
        d=flint.fmpz_mat(Q).det() if Q else flint.fmpz(1)
        for B,m in f: d*=flint.fmpz_mat(B).det()**m
        out['digits']=len(str(abs(int(d))))
    else:
        bad=any(int(flint.fmpz_mat(B).det())%P==0 for B,m in f)
        out['corank']=(len(Q)-flint.nmod_mat(Q,P).rank()) if not bad else None; out['exact']=not bad
out['time_s']=round(time.time()-t0,3); out['maxrss_MB']=round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1024,1)
print(json.dumps(out))
