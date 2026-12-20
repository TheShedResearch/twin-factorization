"""p-ranks of sandpile groups K(D_n) of divisor graph D_n on {1..n} (edge i~j iff i|j, i<j).
K(D_n) = coker(L(H_n)+I) where H_n is D_n minus vertex 1 (1 is universal).
p-rank = corank of (L(H_n)+I) mod p. Also coprime-matrix signature check."""
import sys, numpy as np, json
from math import gcd

def mat(n):
    m = n - 1  # vertices 2..n -> idx 0..n-2
    A = np.zeros((m, m), dtype=np.int64)
    for i in range(2, n+1):
        for j in range(2*i, n+1, i):
            A[i-2, j-2] = A[j-2, i-2] = 1
    deg = A.sum(1)
    M = -A
    M[np.diag_indices(m)] = deg + 1   # L(H)+I : degree in H, plus 1 (edge to vertex 1)
    return M

def rank_mod_p(M, p):
    A = M % p; m = A.shape[0]; r = 0
    for c in range(m):
        piv = np.nonzero(A[r:, c])[0]
        if piv.size == 0: continue
        k = r + piv[0]
        if k != r: A[[r, k]] = A[[k, r]]
        inv = pow(int(A[r, c]), -1, p)
        A[r] = (A[r]*inv) % p
        col = A[:, c].copy(); col[r] = 0
        nz = np.nonzero(col)[0]
        if nz.size:
            A[nz] = (A[nz] - np.outer(col[nz], A[r])) % p
        r += 1
        if r == m: break
    return r

if __name__ == '__main__':
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    primes = [2, 3, 5, 7]
    res = {}
    for n in range(lo, hi+1):
        if all(n % q for q in range(2, int(n**.5)+1)):  # n prime -> same group as n-1
            continue
        M = mat(n)
        res[n] = [M.shape[0] - rank_mod_p(M, p) for p in primes]
    json.dump(res, open(f'ranks_{lo}_{hi}.json', 'w'))
    print('done', len(res))
