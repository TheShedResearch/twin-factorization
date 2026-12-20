"""Splitting of the twin extension 0 -> Sub -> K -> R -> 0 (Sub = (+) coker(B-W)^(r-1), R = coker Q).

Theorem S. (a) [Miyata] The sequence splits iff K = Sub (+) R as abstract groups.
(b) It splits at every prime p not dividing gcd(|Sub|, |R|).
(c) [localization; suggested by Luma] For each twin family with r copies, its contribution splits at every prime p with
    p not dividing r: over Z_(p) the twin coordinates decompose into constant and zero-sum parts, both invariant.
    Hence the extension can fail to split at p only if some family has p | r and p | |coker(B-W)| (and p | |R|).
"""
from math import gcd, prod
from sympy import factorint, isprime
from .twinreduce import twin_reduce
from .invariants import invariant_factors, det

def _normal_form(lst):
    """Invariant factors (> 1, sorted) of the direct sum of the cyclic groups Z/x, x in lst."""
    out = [int(x) for x in lst if x > 1]
    for i in range(len(out)):
        for j in range(i + 1, len(out)):
            h = gcd(out[i], out[j]); out[i], out[j] = h, out[i] // h * out[j]
    return sorted(x for x in out if x > 1)

def _vals(lst, p):
    out = []
    for x in lst:
        e = 0
        while x % p == 0: x //= p; e += 1
        if e: out.append(e)
    return sorted(out)

def localization_bad_primes(factors, primes_to_check):
    """Primes p (among primes_to_check) for which Theorem S(c) permits non-splitting: some family with p | r, p | det(B-W)."""
    bad = set()
    for B, mult in factors:
        r = mult + 1; d = abs(det(B))
        for p in primes_to_check:
            if r % p == 0 and d % p == 0: bad.add(p)
    return bad

def split_report(M, families=None, vertex_twins=False):
    """Exact test: does 0 -> Sub -> coker M -> coker Q -> 0 split?  (Miyata: iff coker M = Sub (+) coker Q.)

    Exactly one SIMULTANEOUS level of twins is used, because only then is Sub the direct sum of the factors:
    the supplied families, or (vertex_twins=True, no families) one pass of vertex twins of M itself.
    Nested passes give a filtration, and flattening them can name a subgroup that does not exist.
    M must be nonsingular; then Q and all factors are nonsingular too.
    """
    if families and vertex_twins:
        raise ValueError("group reports use one simultaneous level: give families or vertex_twins=True, not both")
    if det(M) == 0:
        raise ValueError("singular matrix: the finite-group report needs det M != 0 (use a reduced Laplacian)")
    red = twin_reduce(M, families=families, vertex_twins=vertex_twins, max_passes=1)
    assert not red.nested
    K = invariant_factors(M)
    sub = [x for B, mult in red.factors for x in invariant_factors(B) * mult]
    R = invariant_factors(red.Q)
    g = gcd(prod(sub) if sub else 1, prod(R) if R else 1)
    # exact decision, independent of any factorization
    split = K == _normal_form(sub + R)
    keys = list(factorint(g, limit=10**7)) if g > 1 else []
    primes = [p for p in keys if isprime(p)]
    unfactored = [p for p in keys if not isprime(p)]
    bad = {}
    for p in primes:
        k, s = _vals(K, p), sorted(_vals(sub, p) + _vals(R, p))
        if len(_vals(sub, p)) > len(k):
            raise AssertionError(f"internal error: reported subgroup has larger {p}-rank than the group")
        if k != s: bad[p] = {"K": k, "Sub+R": s, "Sub": _vals(sub, p), "R": _vals(R, p)}
    permitted = localization_bad_primes(red.factors, primes)
    return {"split": split, "gcd": g, "nonsplit": bad, "permitted_by_localization": sorted(permitted),
            "unfactored": unfactored}
