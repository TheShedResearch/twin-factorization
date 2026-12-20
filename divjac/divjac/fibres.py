"""Prime-fibre (twin) structure of the divisor graph and the weighted family A^(w)."""
import numpy as np
from math import isqrt
from sympy import primerange

def num_divisors(k):
    c = 0
    for i in range(1, isqrt(k) + 1):
        if k % i == 0:
            c += 1 if i * i == k else 2
    return c

def A_weighted(m, c):
    """A_m^(c) = L(D_m) + c*diag(d(1..m)) on {1..m} (full, not reduced). G_m = A_weighted(m, 1).
    In weight notation w = c + 1:  A^(w) = L + (w-1) diag(h), h = down-set size = d(j)."""
    M = np.zeros((m, m), dtype=np.int64)
    for i in range(1, m + 1):
        for j in range(2 * i, m + 1, i):
            M[i - 1, j - 1] = M[j - 1, i - 1] = -1
    deg = -M.sum(1)
    M[np.diag_indices(m)] = deg + c * np.array([num_divisors(j) for j in range(1, m + 1)])
    return M

def G(m):
    return A_weighted(m, 1)

def prime_classes(n):
    """{m: [primes q > sqrt(n) with floor(n/q) = m]}"""
    cls = {}
    for q in primerange(isqrt(n) + 1, n + 1):
        cls.setdefault(n // q, []).append(q)
    return cls

def divisor_families(n):
    """Twin families for the reduced divisor-graph Laplacian (indices k-2): one list of fibres per class with r_m >= 2."""
    fams = []
    for m, qs in prime_classes(n).items():
        if len(qs) >= 2:
            fams.append([[j * q - 2 for j in range(1, m + 1)] for q in qs])
    return fams

def poset_A(rel, w):
    """A_P^(w) for a poset given by strict-order boolean matrix rel[i][j] (i < j)."""
    R = np.array(rel, dtype=np.int64); S = R + R.T; n = len(R)
    L = -S; L[np.diag_indices(n)] = S.sum(1)
    return L + (w - 1) * np.diag(R.sum(0) + 1)
