"""Portable check of the main finite claims. Run from anywhere:  python divjac/scripts/reproduce.py  (about 10 seconds)
Needs numpy, sympy, python-flint. Exits nonzero on any failure. Finite checks do not prove the asymptotic theorems."""
import hashlib, pathlib, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1]))
from math import isqrt
from sympy import factorint
from divjac import graphs, fibres
from divjac.twinreduce import twin_reduce
from divjac.invariants import det, corank_p, reduction_det
from divjac.splitting import split_report
h = lambda x: hashlib.sha256(str(x).encode()).hexdigest()[:16]

print("1. exact spanning-tree counts, direct = reduced (integers compared; digest of the decimal string)")
for name, M, fam in [("divisor 600", graphs.divisor(600), fibres.divisor_families(600)),
                     ("hyperbola 600", graphs.hyperbola(600), None), ("coprime 300", graphs.coprime(300), None)]:
    a, red = det(M), twin_reduce(M, families=fam); b = reduction_det(red)
    assert a == b, name
    print(f"   {name:14s} |Q|={len(red.Q):4d}  digits={len(str(a)):4d}  sha256={h(a)}")

print("2. splitting for composite n in [10,120]")
rows = [(n, split_report(graphs.divisor(n), families=fibres.divisor_families(n)))
        for n in range(10, 121) if any(n % t == 0 for t in range(2, isqrt(n) + 1))]
first = next(n for n, r in rows if not r["split"])
assert first == 54 and all(r["split"] for _, r in rows if r["gcd"] == 1)
assert all(set(r["nonsplit"]) <= set(r["permitted_by_localization"]) for _, r in rows)
print(f"   {len(rows)} values, {sum(not r['split'] for _, r in rows)} non-split, first at n = {first}")

print("3. top-vertex bound against exact p-ranks")
for n in (300, 1000, 2000):
    w = {t: len(f) for t in range(2, n + 1) if max((f := factorint(t)).values()) == 1}
    S = lambda j, x: sum(1 for t, c in w.items() if c == j and t <= x)
    M = graphs.divisor(n)
    for p, k in ((3, 2), (7, 3)):
        b = S(k, n) - S(k, n // 2) - sum(S(j, n // 2) for j in range(1, k)); c = corank_p(M, p)
        assert c >= b; print(f"   n={n:5d} p={p}: bound {b:5d}  exact rank {c}")
print("4. Theorem 4.2 for n = 4..120: determinant formula and prime-swap automorphism (matrices built here from scratch)")
def Mred(n):                                        # reduced Laplacian on 2..n
    M = [[0] * (n - 1) for _ in range(n - 1)]
    for a in range(2, n + 1):
        for b in range(2 * a, n + 1, a): M[a - 2][b - 2] = M[b - 2][a - 2] = -1
    for i, r in enumerate(M): r[i] = 1 - sum(r)
    return M
def Aw(m, w):                                       # A_m^(w) = L(D_m) + (w-1) diag(d)
    M = [[0] * m for _ in range(m)]
    for a in range(1, m + 1):
        for b in range(2 * a, m + 1, a): M[a - 1][b - 1] = M[b - 1][a - 1] = -1
    for i, r in enumerate(M): r[i] = -sum(r) + (w - 1) * sum((i + 1) % x == 0 for x in range(1, i + 2))
    return M
def big_primes(n): return [q for q in range(isqrt(n) + 1, n + 1) if q > 1 and all(q % t for t in range(2, isqrt(q) + 1))]
for n in range(4, 121):
    M, cl = Mred(n), {}
    for q in big_primes(n): cl.setdefault(n // q, []).append(q)
    infib = {j * q for m, qs in cl.items() for q in qs for j in range(1, m + 1)}
    core = [v for v in range(2, n + 1) if v not in infib]; row_r = {v: 1 for v in core}; keep = list(core)
    for m, qs in cl.items():
        for j in range(1, m + 1): keep.append(j * qs[0]); row_r[j * qs[0]] = len(qs)
    cs = set(core)
    Q = [[M[x - 2][y - 2] * (row_r[x] if y in cs else 1) for y in keep] for x in keep]
    rhs = det(Q)
    for m, qs in cl.items(): rhs *= det(Aw(m, 2)) ** (len(qs) - 1)
    assert rhs == det(M) != 0
    for m, qs in cl.items():
        a, b = qs[0], qs[-1]; s = lambda x: x // a * b if x % a == 0 else (x // b * a if x % b == 0 else x)
        assert all(M[s(x) - 2][s(y) - 2] == M[x - 2][y - 2] for x in range(2, n + 1) for y in range(x, n + 1))
print("   117 values of n, exact equality")

print("5. Lemma 4.1 (weight w -> 2w on prime fibres) for m < 80, w = 1, 2, 4, 8; bottom blocks of Theorem 5.3")
for w in (1, 2, 4, 8):
    for m in range(2, 80):
        A = Aw(m, w)
        for l in big_primes(m):
            F = [j * l - 1 for j in range(1, m // l + 1)]
            assert [[A[x][y] for y in F] for x in F] == Aw(m // l, 2 * w)
assert [Aw(1, 2 ** e) for e in (2, 3, 4)] == [[[3]], [[7]], [[15]]]

print("6. Theorem 3.9(c): S T = T diag(Q', B-W, ..., B-W), det T = +-r^a, diag(1,r) Q' = Q diag(1,r)")
import random
import flint
rng = random.Random(5)
mat = lambda a, b: [[rng.randint(-4, 4) for _ in range(b)] for _ in range(a)]
for _ in range(200):
    c, a, r = rng.randint(1, 3), rng.randint(1, 3), rng.randint(2, 5); N = c + r * a
    A, E, F, B, W = mat(c, c), mat(c, a), mat(a, c), mat(a, a), mat(a, a)
    def build(N, blocks):
        X = [[0] * N for _ in range(N)]
        for i, j, f, Y in blocks:
            for u, row in enumerate(Y):
                for v, y in enumerate(row): X[i + u][j + v] += f * y
        return flint.fmpz_mat(X)
    I = lambda k: [[int(i == j) for j in range(k)] for i in range(k)]
    pos = [c + i * a for i in range(r)]
    S = build(N, [(0, 0, 1, A)] + [(0, q, 1, E) for q in pos] + [(q, 0, 1, F) for q in pos]
              + [(q, t, 1, B if q == t else W) for q in pos for t in pos])
    T = build(N, [(0, 0, 1, I(c))] + [(q, c, 1, I(a)) for q in pos] + [(q, q, 1, I(a)) for q in pos[1:]] + [(c, q, -1, I(a)) for q in pos[1:]])
    BW = [(c, c, 1, B), (c, c, r - 1, W)]
    D = build(N, [(0, 0, 1, A), (0, c, r, E), (c, 0, 1, F)] + BW + [z for q in pos[1:] for z in ((q, q, 1, B), (q, q, -1, W))])
    assert S * T == T * D and abs(int(T.det())) == r ** a
    Qp = build(c + a, [(0, 0, 1, A), (0, c, r, E), (c, 0, 1, F)] + BW); Q = build(c + a, [(0, 0, 1, A), (0, c, 1, E), (c, 0, r, F)] + BW)
    R = build(c + a, [(0, 0, 1, I(c)), (c, c, r, I(a))])
    assert R * Qp == Q * R
print("   200 random nonsymmetric instances, exact equality")

print("7. Remark 3.4(ii) and Proposition 6.4")
from divjac.invariants import invariant_factors
L = [[4, 0, 1, 1], [0, 4, 1, 1], [1, 1, 4, 0], [1, 1, 0, 4]]
assert invariant_factors(L) == [8, 24] and [len(x) for x in twin_reduce(L).levels] == [2, 1]
cnt = 0
for k in range(2, 9):
    for n in range(2 ** k, 3 * 2 ** (k - 1), 1 if k < 7 else 16):
        M = Mred(n); i, j = 2 ** (k - 1) - 2, 2 ** k - 2
        assert all(r[i] - r[j] == (k + 1) * ((x == i) - (x == j)) for x, r in enumerate(M)); cnt += 1
print(f"   {cnt} values of n")

print("8. Table 1, columns N = 5, 6, 7 (exact determinants over F_2[x])")
val = lambda x, l: 0 if x % l else 1 + val(x // l, l)
for N, want in ((5, (1, 0, 0, 0)), (6, (2, 0, 0, 1)), (7, (5, 2, 0, 2))):
    P = graphs.poly_divisor(2, N); t = det(P[0] if isinstance(P, tuple) else P); got = tuple(val(t, l) for l in (631, 13716893, 850974644323751, 1151))
    assert got == want, (N, got); print(f"   N={N}: exponents of 631, 13716893, 850974644323751, 1151 = {got}")
print("all checks passed")
