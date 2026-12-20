"""Reduced Laplacians (row/column of the first vertex deleted). All return numpy int64 arrays."""
import itertools
import numpy as np
from math import gcd

def _reduced(A):
    L = -A.astype(np.int64)
    L[np.diag_indices(len(A))] = A.sum(1)
    return L[1:, 1:]

def divisor(n):
    """Divisor graph D_n on {1..n}: i ~ j iff i | j. Index k-2 <-> integer k (vertex 1 deleted)."""
    A = np.zeros((n, n), dtype=np.int64)
    for i in range(1, n + 1):
        for j in range(2 * i, n + 1, i):
            A[i - 1, j - 1] = A[j - 1, i - 1] = 1
    return _reduced(A)

def _rule(n, rule):
    A = np.zeros((n, n), dtype=np.int64)
    for i in range(1, n + 1):
        for j in range(i + 1, n + 1):
            if rule(i, j):
                A[i - 1, j - 1] = A[j - 1, i - 1] = 1
    return _reduced(A)

def coprime(n):
    return _rule(n, lambda i, j: gcd(i, j) == 1)

def hyperbola(n):
    return _rule(n, lambda i, j: i * j <= n)

def erdos_renyi(n, p=0.5, seed=1):
    rng = np.random.default_rng(seed)
    U = np.triu(rng.random((n, n)) < p, 1)
    return _reduced((U | U.T).astype(np.int64))

def sierpinski(k):
    tri = [((0, 0), (1, 0), (0, 1))]
    for _ in range(k):
        new = []
        for a, b, c in tri:
            A2, B2, C2 = [(2 * x[0], 2 * x[1]) for x in (a, b, c)]
            mid = lambda u, v: ((u[0] + v[0]) // 2, (u[1] + v[1]) // 2)
            ab, ac, bc = mid(A2, B2), mid(A2, C2), mid(B2, C2)
            new += [(A2, ab, ac), (ab, B2, bc), (ac, bc, C2)]
        tri = new
    E = {tuple(sorted(e)) for a, b, c in tri for e in ((a, b), (b, c), (a, c))}
    V = sorted({x for e in E for x in e}); idx = {v: i for i, v in enumerate(V)}
    A = np.zeros((len(V), len(V)), dtype=np.int64)
    for u, v in E:
        A[idx[u], idx[v]] = A[idx[v], idx[u]] = 1
    return _reduced(A)

# ---- polynomial divisor graph over F_q (q prime) ----
def monic_polys(q, N):
    return [tuple(c) + (1,) for d in range(N + 1) for c in itertools.product(range(q), repeat=d)]

def _pmul(a, b, q):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] = (r[i + j] + x * y) % q
    return tuple(r)

def poly_divisor(q, N, weight=None):
    """Divisibility graph on monic polynomials of degree <= N over F_q (q prime).
    Returns (reduced Laplacian, list of polynomials). If weight is given returns the full A^(w) (not reduced)."""
    P = monic_polys(q, N); idx = {p: i for i, p in enumerate(P)}; n = len(P)
    A = np.zeros((n, n), dtype=np.int64)
    for a in P:
        for b in P:
            if len(b) > 1 and len(a) + len(b) - 2 <= N:
                c = _pmul(a, b, q); A[idx[a], idx[c]] = A[idx[c], idx[a]] = 1
    if weight is not None:
        h = np.array([1 + sum(1 for j in range(n) if A[i, j] and len(P[j]) < len(P[i])) for i in range(n)])
        L = -A; L[np.diag_indices(n)] = A.sum(1)
        return L + (weight - 1) * np.diag(h), P
    return _reduced(A), P

def irreducible_count(q, d):
    from sympy import mobius, divisors
    return sum(mobius(d // e) * q ** e for e in divisors(d)) // d

# ---- Gaussian-ideal divisor graph ----
def gaussian_ideals(n):
    """Ideals of Z[i] with norm <= n as exponent tuples over prime ideals; returns (ideals, prime-ideal norms)."""
    from sympy import primerange
    pr = []
    for p in primerange(2, n + 1):
        if p == 2: pr.append(2)
        elif p % 4 == 1: pr += [p, p]
        elif p * p <= n: pr.append(p * p)
    ideals = [()]
    def gen(start, cur, norm):
        for k in range(start, len(pr)):
            if pr[k] > n: break
            if norm * pr[k] > n: continue
            e, t = 1, norm * pr[k]
            while t <= n:
                new = cur + ((k, e),); ideals.append(new); gen(k + 1, new, t); e += 1; t *= pr[k]
    gen(0, (), 1)
    return ideals, pr

def gaussian_divisor(n):
    ideals, pr = gaussian_ideals(n)
    D = [dict(I) for I in ideals]; N = len(ideals)
    A = np.zeros((N, N), dtype=np.int64)
    for i in range(N):
        for j in range(N):
            if i != j and all(D[j].get(k, 0) >= e for k, e in D[i].items()):
                A[i, j] = A[j, i] = 1
    return _reduced(A)
