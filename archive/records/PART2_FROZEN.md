# PART II — frozen before any Part II computation (2026-12-06)

## Theory claims (to be proved)
T-A (Fibred-poset renormalization). P finite poset, G_P comparability graph, h(x)=|down-set of x|.
  A_P^(w) := L(G_P) + (w-1) diag(h).  If a poset X contains disjoint fibres F_1..F_r, each isomorphic to Q,
  with no comparabilities between fibres, nothing outside above any fibre element, and an outside down-set
  B(q) independent of i with |B(q)| = (t-1) h_Q(q), then the principal block of A_X^(w) on each F_i equals A_Q^(t w),
  and corank_p A_X^(w) >= (r-1) corank_p A_Q^(t w).
  The divisor graph is the case t = 2; Mersenne numbers are w-1 = 2^k - 1 along nesting depth k (base block [w-1]).
T-B (Orbit criterion). Along a nesting chain with multipliers t_1..t_k, the base point forces p-torsion iff
  p | t_1...t_k - 1. With constant t and p not dividing t: first forced depth = ord_p(t), recurring with period ord_p(t).
  If p | t: never (via point bases).

## Predictions (falsifiable)
PII-1 Function-field divisor graph D_N(F_q) (monic polys of degree <= N, edges = divisibility; reduced at 1).
  a) corank_p >= crude twin bound  sum_{d > N/2} (I_q(d)-1) * corank_p A_{N-d}^(2)   [failure => T-A wrong]
  b) Mersenne signature: with multiplier t = 2 in EVERY F_q (fibre {1, pi}), the point-base forced primes are
     the divisors of 2^k - 1 (NOT q^k - 1), for q = 2 and q = 3 alike.
  c) BOLD: residual (rank - crude bound) <= 3 for every odd p <= 31 at (q,N) = (2,10) and (3,6).
PII-2 Sierpinski gasket graphs SG_k (k <= 6), whose renormalization (spectral decimation) map
  phi(z) = z(5 - z) fixes the singular value 0: the torsion primes of K(SG_k) are contained in {2,3,5} for all k.
  (Contrast: affine-multiplicative renormalization => every prime eventually appears.)
PII-3 Integer divisor graph, mixed multipliers: no new prediction (control).

## Added before computing (after PII-1/PII-2 results were seen):
PII-4 Gaussian-ideal divisor graph D_n(Z[i]): vertices = ideals of Z[i] with norm <= n, edges = divisibility, reduced at (1).
  Prime ideals P with N(P) > sqrt(n) and equal floor(n/N(P)) are twins (conjugate split pairs always share a class).
  a) rank_p >= sum_m (r_m - 1) corank_p G'_m, G'_m = A^(2) on the ideal-divisor poset of norm <= m   [theorem]
  b) Mersenne signature: the primes 3 and 7 carry the largest forced ranks among odd p (depth-2/3 point bases),
     as in Z and F_2[x].
Outcomes PII-1: (a) held; (b) held for q=2, FAILED for q=3 (5,7,13 present with zero twin bound);
  (c) FAILED (residuals up to 67). Origin of extra primes: exact low/mid-degree transposition symmetries (ffsym.py).
Outcome PII-2: held (only 2,3,5 below 200 for k<=6; exact det k<=4 = 2^a 3^b 5^c) — matches known Chang–Chen–Yang formula.
