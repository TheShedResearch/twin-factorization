import numpy as np
def rank_p(M, p):
    A = M % p; m, ncol = A.shape; r = 0
    for c in range(ncol):
        if r == m: break
        piv = np.nonzero(A[r:, c])[0]
        if piv.size == 0: continue
        k = r + piv[0]
        if k != r: A[[r, k]] = A[[k, r]]
        A[r] = (A[r]*pow(int(A[r, c]), -1, p)) % p
        col = A[:, c].copy(); col[r] = 0
        nz = np.nonzero(col)[0]
        if nz.size: A[nz] = (A[nz] - np.outer(col[nz], A[r])) % p
        r += 1
    return r
