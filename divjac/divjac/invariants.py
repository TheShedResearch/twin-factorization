"""Exact invariants via FLINT."""
import sys
import flint
try: sys.set_int_max_str_digits(0)
except AttributeError: pass

def _rows(M): return [list(map(int, r)) for r in M]

def det(M):
    return int(flint.fmpz_mat(_rows(M)).det()) if len(M) else 1

def corank_p(M, p):
    return (len(M) - flint.nmod_mat(_rows(M), p).rank()) if len(M) else 0

def invariant_factors(M):
    """Nontrivial invariant factors of coker(M) (M nonsingular square)."""
    S = flint.fmpz_mat(_rows(M)).snf()
    return sorted(abs(int(S[i, i])) for i in range(S.nrows()) if abs(int(S[i, i])) > 1)

def elementary_divisors(M):
    from sympy import factorint
    out = []
    for x in invariant_factors(M):
        for p, e in factorint(x).items(): out.append(p ** e)
    return sorted(out)

def reduction_det(red):
    """det S reconstructed from a Reduction (up to sign)."""
    d = det(red.Q)
    for B, mult in red.factors: d *= det(B) ** mult
    return d
