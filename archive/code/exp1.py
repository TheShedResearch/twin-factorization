import sys, math, numpy as np
from sympy import factorint
from math import gcd

def graphs(n):
    V = list(range(1, n+1))
    div = [(i, j) for i in V for j in V if i < j and j % i == 0]
    cop = [(i, j) for i in V for j in V if i < j and gcd(i, j) == 1]
    return div, cop

def lap(n, E, verts=None):
    verts = verts or list(range(1, n+1))
    idx = {v: k for k, v in enumerate(verts)}
    L = [[0]*len(verts) for _ in verts]
    for a, b in E:
        i, j = idx[a], idx[b]
        L[i][j] -= 1; L[j][i] -= 1; L[i][i] += 1; L[j][j] += 1
    return L

def bareiss_det(M):
    M = [r[:] for r in M]; n = len(M); sign = 1; prev = 1
    for k in range(n-1):
        if M[k][k] == 0:
            for r in range(k+1, n):
                if M[r][k] != 0:
                    M[k], M[r] = M[r], M[k]; sign = -sign; break
            else:
                return 0
        for i in range(k+1, n):
            for j in range(k+1, n):
                M[i][j] = (M[i][j]*M[k][k] - M[i][k]*M[k][j]) // prev
        prev = M[k][k]
    return sign*M[-1][-1]

def snf_invariants(M):
    # invariant factors of integer matrix via repeated elimination
    A = [r[:] for r in M]; m = len(A); n = len(A[0]); inv = []
    t = 0
    while t < min(m, n):
        # find smallest nonzero |entry| in submatrix
        best = None
        for i in range(t, m):
            for j in range(t, n):
                if A[i][j] and (best is None or abs(A[i][j]) < best[0]):
                    best = (abs(A[i][j]), i, j)
        if best is None: break
        _, i, j = best
        A[t], A[i] = A[i], A[t]
        for r in A: r[t], r[j] = r[j], r[t]
        done = False
        while not done:
            done = True
            p = A[t][t]
            for i in range(t+1, m):
                q = A[i][t] // p
                if q:
                    for j in range(t, n): A[i][j] -= q*A[t][j]
                if A[i][t]:
                    done = False
            for j in range(t+1, n):
                q = A[t][j] // p
                if q:
                    for i in range(t, m): A[i][j] -= q*A[i][t]
                if A[t][j]:
                    done = False
            if not done:
                best = None
                for i in range(t, m):
                    for j in range(t, n):
                        if (i == t or j == t) and A[i][j] and (best is None or abs(A[i][j]) < best[0]):
                            best = (abs(A[i][j]), i, j)
                _, i, j = best
                A[t], A[i] = A[i], A[t]
                for r in A: r[t], r[j] = r[j], r[t]
                continue
            # divisibility condition
            bad = None
            for i in range(t+1, m):
                for j in range(t+1, n):
                    if A[i][j] % p:
                        bad = (i, j); break
                if bad: break
            if bad:
                i, j = bad
                for jj in range(t, n): A[t][jj] += A[i][jj]
                done = False
        inv.append(abs(A[t][t])); t += 1
    return [d for d in inv if d != 1]

if __name__ == '__main__':
    N = int(sys.argv[1])
    for n in range(2, N+1):
        div, cop = graphs(n)
        out = []
        for name, E in (('div', div), ('cop', cop)):
            L = lap(n, E)
            Lr = [r[1:] for r in L[1:]]
            t = bareiss_det(Lr)
            ev = np.linalg.eigvalsh(np.array(L, float))
            integral = np.allclose(ev, np.round(ev), atol=1e-7)
            inv = snf_invariants(Lr) if n <= 30 else None
            out.append(f"{name}: tau={t} f={dict(factorint(t)) if t>1 else {}} int={integral} SNF={inv}")
        print(n, ' | '.join(out))
