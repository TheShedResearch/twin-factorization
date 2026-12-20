import sys
sys.path.insert(0,'..')
from exp1 import bareiss_det
from ff import Amat
from sympy import factorint
for w in (2,4,8):
    print('w',w,{R:factorint(int(bareiss_det([list(map(int,r)) for r in Amat(2,R,w)]))) for R in range(0,5)})
