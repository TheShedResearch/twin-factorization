# FROZEN CONJECTURE — recorded 2026-12-06 before any validation computation
# Data examined prior to freezing: composite n <= 620, primes p in {2,3,5,7} (n<=620), {11,13} (100<=n<=620).

## Definitions
- D_n: simple graph on {1,...,n}, edge i~j iff i<j and i|j.
- K(D_n): sandpile (critical) group = coker of the reduced Laplacian M_n = L(D_n) with row/col of vertex 1 deleted
  (equivalently M_n = L(H_n)+I, H_n = D_n restricted to {2..n}).
- rank_p K = dim_{F_p} K/pK = corank of M_n over F_p.
- d(j) = number of divisors of j.  D_m as above.  G_m = L(D_m) + diag(d(1),...,d(m))  (m x m integer matrix).
- E_m: integer matrix with rows indexed by 2..m, cols by 1..m; E_m[d,j] = -1 if d | j (d>=2), else 0.
- K_m(p) = ker(G_m mod p);  Lambda_m(p) = E_m K_m(p), a subspace of F_p^{2..m}.
- r_m(n) = #{ primes q > sqrt(n) : floor(n/q) = m }.
- sigma_p(n) = sum_m r_m(n) dim K_m(p)  -  dim( sum_{m : r_m(n) > 0} Lambda_m(p) ).
- delta_p(n) = rank_p K(D_n) - sigma_p(n).   (Theorem 1: delta_p(n) >= 0.)
- W_p(r) = prod_{k>=0}(1 - p^{-(2k+1)}) * p^{-r(r+1)/2} / prod_{i=1..r}(1 - p^{-i})   (Clancy–Leake–Payne / Wood law).

## Conjecture C (frozen)
(C1) For every prime p >= 7: as X -> infinity, for each r >= 0,
     #{ n <= X : delta_p(n) = r } / X  ->  W_p(r).
     (Prime n give the same group as n-1; the statement is over all n; tests use composite n.)
(C2) For p in {2,3,5}: delta_p(n) is tight (bounded in probability) but its limiting law differs from W_p.

## Theorem 2 (claimed, to be proved): every prime p divides det G_m for some m; hence rank_p K(D_n) -> infinity
   with rank_p K(D_n) >= (1+o(1)) n / (m_p(m_p+1) log n) for any m_p with p | det G_{m_p}.

## Pre-registered predictions for the validation phase (fresh n, fresh primes)
- For p in {17,19,23,29,31} and p in {7,11,13} on n in [1000, 2600]: empirical frequencies of delta_p near W_p:
  W_7 = .855/.142/.003, W_11 = .908/.091/.001, W_13 = .923/.077/.000, W_17 ~ .941/.059, W_19 ~ .947/.053,
  W_23 ~ .956/.043, W_29 ~ .965/.034, W_31 ~ .968/.032.
- Failure criterion for C1 (declared in advance): for some p >= 7, P(delta_p >= 2) exceeds 5x its W_p value with
  >= 3 occurrences, or P(delta_p = 0) deviates from W_p(0) by more than 0.10.
- delta_p never negative (else Theorem 1 or code is wrong).
