import numpy as np, sys
sys.setrecursionlimit(10000)
exec(open('sg.py').read().split('PR=list')[0])
from sympy import factorint, Matrix
sys.path.insert(0,'..')
from exp1 import bareiss_det
for k in range(1,5):
    L=SG(k); M=[list(map(int,r)) for r in L[1:,1:]]
    d=bareiss_det(M); print(k, factorint(d))
