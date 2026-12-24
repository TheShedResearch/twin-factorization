"""Each test checks a proved statement or an exact identity from the paper at small sizes."""
import random
import numpy as np
import pytest
from math import isqrt
from sympy import primerange, factorint
from divjac import graphs, fibres
from divjac.twinreduce import twin_reduce
from divjac.invariants import det, corank_p, reduction_det, elementary_divisors
from divjac.splitting import split_report

def test_tf_determinant_identity_divisor():                      # Theorem T-F, PIII-1
    for n in (30, 54, 96, 120, 150):
        M = graphs.divisor(n)
        red = twin_reduce(M, families=fibres.divisor_families(n), vertex_twins=False)
        assert abs(det(M)) == abs(reduction_det(red))

@pytest.mark.parametrize("name,M", [("coprime", graphs.coprime(80)), ("hyperbola", graphs.hyperbola(120)),
                                    ("er", graphs.erdos_renyi(60)), ("sierpinski", graphs.sierpinski(3)),
                                    ("gaussian", graphs.gaussian_divisor(120))])
def test_tf_prime_vertex_twins(name, M):                           # Theorem T-F'
    red = twin_reduce(M)
    assert abs(det(M)) == abs(reduction_det(red))

def test_rank_exact_when_p_avoids_factors():                       # T-F' rank corollary
    M = graphs.hyperbola(150); red = twin_reduce(M)
    for p in (101, 103, 1000003):
        if all(det(B) % p for B, _ in red.factors):
            assert corank_p(M, p) == corank_p(red.Q, p)

def test_theorem1_rank_bound():                                    # Theorem 1 (crude form)
    for n in (120, 300):
        M = graphs.divisor(n)
        for p in (3, 5, 7):
            bound = sum((len(qs) - 1) * corank_p(fibres.G(m), p) for m, qs in fibres.prime_classes(n).items())
            assert corank_p(M, p) >= bound

def test_lemma_R_random_posets():                                  # Lemma R
    rng = random.Random(0)
    for _ in range(15):
        n = rng.randint(3, 7); R = np.triu(np.array([[rng.random() < .35 for _ in range(n)] for _ in range(n)]), 1)
        for k in range(n): R |= np.outer(R[:, k], R[k, :]).astype(bool)
        t, w = rng.randint(2, 4), rng.randint(1, 4)
        X = np.zeros((n * t, n * t), dtype=bool)
        for a in range(n):
            for s in range(t):
                for b in range(n):
                    for u in range(t):
                        if (a, s) != (b, u) and (a == b or R[a, b]) and s <= u: X[a * t + s, b * t + u] = True
        top = [a * t + t - 1 for a in range(n)]
        assert np.array_equal(fibres.poset_A(X, w)[np.ix_(top, top)], fibres.poset_A(R, t * w))

def test_theorem3_three_divides_gm():                              # Theorem 3 (p = 3)
    for m in range(11, 61):
        assert det(fibres.G(m)) % 3 == 0
    assert det(fibres.G(10)) % 3 != 0

def test_theorem2_g4_even_and_g2_five():
    assert det(fibres.G(2)) == 5 and det(fibres.G(4)) == 176

def test_P1_power_of_two_mode():                                   # Proposition P1
    for n in (64, 70, 95, 520):
        k = n.bit_length() - 1; assert n < 3 * 2 ** (k - 1)
        M = graphs.divisor(n); v = np.zeros(len(M), dtype=np.int64)
        v[2 ** (k - 1) - 2], v[2 ** k - 2] = 1, -1
        assert np.array_equal(M @ v, (k + 1) * v)

def test_twin_exponent_law_F2():                                   # PIII-5 at small size
    L, P = graphs.poly_divisor(2, 7)
    tau = abs(det(L))
    A2, _ = graphs.poly_divisor(2, 2, weight=2)
    g = abs(det(A2)); assert 631 in factorint(g)
    e = 0
    while tau % 631 == 0: tau //= 631; e += 1
    assert e == graphs.irreducible_count(2, 5) - 1                 # = 5

def test_nonsplit_extension_n54():                                 # PIV-1
    rep = split_report(graphs.divisor(54), families=fibres.divisor_families(54))
    assert not rep["split"] and 2 in rep["nonsplit"]

def test_gcd_one_implies_split():                                  # Theorem S
    for n in range(20, 61):
        if all(n % t for t in range(2, isqrt(n) + 1)): continue
        rep = split_report(graphs.divisor(n), families=fibres.divisor_families(n))
        if rep["gcd"] == 1: assert rep["split"]

def test_block_validation_checks_incoming_couplings():            # software fix (Luma)
    # twins {1},{2}: identical rows to the core (S[1,0]=S[2,0]=2) but different columns (S[0,1]=1, S[0,2]=4)
    S = [[5, 1, 4], [2, 3, 0], [2, 0, 3]]
    with pytest.raises(ValueError):
        twin_reduce(S, families=[[[1], [2]]], vertex_twins=False)
    red = twin_reduce(S, families=[[[1], [2]]], vertex_twins=False, check=False)   # unchecked => wrong answer
    assert abs(det(S)) != abs(reduction_det(red))

def test_localization_splitting_criterion():                       # Theorem S(c)
    for n in (54, 76, 86, 111, 120, 150):
        rep = split_report(graphs.divisor(n), families=fibres.divisor_families(n))
        assert set(rep["nonsplit"]) <= set(rep["permitted_by_localization"])


# --- Regression: duplicate / overlapping twin blocks (found by Luma, 2026-12-06) ---
def _six_by_six():
    M = [[0] * 6 for _ in range(6)]
    def s(i, j, v): M[i][j] = M[j][i] = v
    for b in ([0, 1], [2, 3]):
        s(b[0], b[1], -1); s(b[0], 4, -1); s(b[1], 5, -1)
    s(4, 5, -1)
    for i in range(6):
        M[i][i] = sum(-M[i][j] for j in range(6) if j != i) + 1
    return M

def test_valid_block_family_certificate():
    from divjac.twinreduce import twin_reduce
    from divjac.invariants import det
    M = _six_by_six()
    r = twin_reduce(M, families=[[[0, 1], [2, 3]]], vertex_twins=False)
    (B, mult), = r.factors
    assert det(B) ** mult * det(r.Q) == det(M) == 576

import pytest
@pytest.mark.parametrize("fam", [
    [[[0, 1], [0, 1]]],          # same block twice (previously returned 760 instead of 576)
    [[[0, 1], [1, 2]]],          # overlapping blocks
    [[[0, 0], [2, 3]]],          # repeated index within a block
    [[[0, 1], [2, 3]], [[2, 3], [4, 5]]],  # overlap across families
    [[[0, 1], [2, 9]]],          # out of range
    [[[0, 1]]],                  # single block
    [[[0, 1], [2]]],             # unequal lengths
])
def test_invalid_families_rejected(fam):
    from divjac.twinreduce import twin_reduce
    with pytest.raises(ValueError):
        twin_reduce(_six_by_six(), families=fam, vertex_twins=False)

def test_invalid_families_rejected_even_without_check():
    from divjac.twinreduce import twin_reduce
    with pytest.raises(ValueError):
        twin_reduce(_six_by_six(), families=[[[0, 1], [0, 1]]], vertex_twins=False, check=False)


# --- Theorem 3.4 (compression), Revision 3 ---
def _bd(Ms):
    n = sum(len(m) for m in Ms); D = [[0] * n for _ in range(n)]; o = 0
    for m in Ms:
        for i in range(len(m)):
            for j in range(len(m)): D[o + i][o + j] = int(m[i][j])
        o += len(m)
    return D

def _nt(f):
    return sorted(x for x in f if abs(x) != 1)

def test_compression_random_nonsymmetric():
    import random
    from divjac.invariants import invariant_factors
    rng = random.Random(3)
    R = lambda p, q: [[rng.randint(-3, 3) for _ in range(q)] for _ in range(p)]
    for _ in range(60):
        c, a, r = rng.randint(0, 3), rng.randint(1, 3), rng.randint(3, 5)
        A, E, F, B, W = R(c, c), R(c, a), R(a, c), R(a, a), R(a, a)
        for i in range(a): B[i][i] += rng.choice([4, 6, 8, 9, 12])
        n = c + r * a; S = [[0] * n for _ in range(n)]
        idx = lambda i: list(range(c + i * a, c + (i + 1) * a))
        for i in range(c):
            for j in range(c): S[i][j] = A[i][j]
        for q in range(r):
            I = idx(q)
            for x in range(c):
                for y in range(a): S[x][I[y]] = E[x][y]; S[I[y]][x] = F[y][x]
            for q2 in range(r):
                J = idx(q2); Mb = B if q == q2 else W
                for x in range(a):
                    for y in range(a): S[I[x]][J[y]] = Mb[x][y]
        BW = [[B[i][j] - W[i][j] for j in range(a)] for i in range(a)]
        m = c + 2 * a; K = [[0] * m for _ in range(m)]
        for i in range(c):
            for j in range(c): K[i][j] = A[i][j]
            for j in range(a): K[i][c + j] = E[i][j]
        for i in range(a):
            for j in range(c): K[c + i][j] = r * F[i][j]; K[c + a + i][j] = F[i][j]
            for j in range(a):
                K[c + i][c + j] = B[i][j] + (r - 1) * W[i][j]
                K[c + a + i][c + j] = W[i][j]; K[c + a + i][c + a + j] = BW[i][j]
        assert _nt(invariant_factors(S)) == _nt(invariant_factors(_bd([BW] * (r - 2) + [K])))

# --- Regression: nested reductions are not a direct sum (found by Luma, 2026-12-17; fixed in 1.1.0) ---
LUMA_NESTED = [[4, 0, 1, 1], [0, 4, 1, 1], [1, 1, 4, 0], [1, 1, 0, 4]]

def test_nested_reduction_keeps_levels_and_determinant():
    red = twin_reduce(LUMA_NESTED)
    assert red.nested and [len(l) for l in red.levels] == [2, 1]
    assert reduction_det(red) == det(LUMA_NESTED) == 192

def test_split_report_uses_one_simultaneous_level():
    from divjac.invariants import invariant_factors
    assert invariant_factors(LUMA_NESTED) == [8, 24]               # 2-rank two
    rep = split_report(LUMA_NESTED, vertex_twins=True)
    assert not rep["split"] and rep["nonsplit"][2] == {"K": [3, 3], "Sub+R": [1, 1, 2, 2], "Sub": [2, 2], "R": [1, 1]}

def test_split_report_subgroup_can_embed_on_random_graphs():
    import random
    from divjac.invariants import invariant_factors
    rng = random.Random(1); nested = 0
    for _ in range(3000):
        n = rng.randint(4, 7); L = [[0] * n for _ in range(n)]
        for i in range(n):
            for j in range(i):
                if rng.random() < .5: L[i][j] = L[j][i] = -1; L[i][i] += 1; L[j][j] += 1
        M = [r[1:] for r in L[1:]]
        if det(M) == 0: continue
        nested += twin_reduce(M).nested
        K = invariant_factors(M); red = twin_reduce(M, max_passes=1)
        sub = [x for B, m in red.factors for x in invariant_factors(B) * m]
        for p in (2, 3, 5, 7): assert sum(x % p == 0 for x in sub) <= sum(x % p == 0 for x in K)
        split_report(M, vertex_twins=True)
    assert nested > 20                                             # the dangerous case really occurs

def test_split_report_rejects_singular_and_mixed_levels():
    with pytest.raises(ValueError): split_report([[1, -1], [-1, 1]], vertex_twins=True)
    with pytest.raises(ValueError):
        split_report(graphs.divisor(30), families=fibres.divisor_families(30), vertex_twins=True)

def test_exact_sequence_needs_nonsingular_quotient():              # K_2: coker S = Z, Q = [0], B - W = 2
    red = twin_reduce([[1, -1], [-1, 1]])
    assert red.Q == [[0]] and red.factors == [([[2]], 1)] and reduction_det(red) == det([[1, -1], [-1, 1]]) == 0

# --- Revision 5 theorems (Luma), exact finite checks ---
def test_top_vertex_rank_bound():
    from divjac.invariants import corank_p
    for n in (60, 300, 700):
        w = {t: len(f) for t in range(2, n + 1) if max((f := factorint(t)).values()) == 1}
        S = lambda j, x: sum(1 for t, c in w.items() if c == j and t <= x)
        for p, k in ((3, 2), (7, 3), (5, 4), (3, 4)):
            b = S(k, n) - S(k, n // 2) - sum(S(j, n // 2) for j in range(1, k))
            assert corank_p(graphs.divisor(n), p) >= b
            if (n, p, k) == (300, 3, 2): assert b == 7

def test_core_grid_mode_mod_3():
    n = 2600; M = graphs.divisor(n); a, b, c, d = 37, 41, 43, 47   # products of one prime from each pair lie in (n/2, n]
    v = np.zeros(len(M), dtype=np.int64)
    for x, s in ((a, 1), (c, -1)):
        for y, t in ((b, 1), (d, -1)):
            assert n < 2 * x * y <= 2 * n; v[x * y - 2] = s * t
    assert not np.any((M @ v) % 3)


# Revision 6.1 regression (found by Luma, run on GPT 6.3 Astra, in her review of Revision 6).
# The split CLI used to return split=true, gcd=1 for graphs without a twin-family policy, a vacuous comparison.
import subprocess, sys, json, pathlib
_ROOT = pathlib.Path(__file__).resolve().parents[1]

@pytest.mark.parametrize("graph,n", [("coprime", 4), ("hyperbola", 8), ("gaussian", 10), ("er", 12), ("sierpinski", 2)])
def test_split_cli_refuses_graphs_without_family_policy(graph, n):
    r = subprocess.run([sys.executable, "-B", "-m", "divjac", "split", graph, str(n)], cwd=_ROOT, capture_output=True, text=True)
    assert r.returncode != 0 and "not supported" in r.stderr and "Traceback" not in r.stderr and not r.stdout.strip()

def test_split_cli_divisor_54_unchanged():
    r = subprocess.run([sys.executable, "-B", "-m", "divjac", "split", "divisor", "54"], cwd=_ROOT, capture_output=True, text=True)
    d = json.loads(r.stdout)
    assert r.returncode == 0 and d["split"] is False and int(d["gcd"]) == 880 and d["family_count"] > 0

def test_coprime4_nonsplit_by_hand():
    # M = [[2,-1,0],[-1,3,-1],[0,-1,2]]: coker M = Z/8, Sub = Z/2 (open twins 2,4), R = coker [[3,-1],[-2,2]] = Z/4.
    M = graphs.coprime(4)
    assert elementary_divisors(M)[-1] == 8 and abs(det(M)) == 8
    rep = split_report(M, vertex_twins=True)
    assert rep["split"] is False and rep["gcd"] == 2
