# Post-freeze hypotheses (recorded BEFORE reading validation output files outA.txt/outB.txt)
# 2026-12-06, after theory/anomaly work on pre-freeze data only.

## P1 (proposition, proved): power-of-2 closed twins.
If 2^k <= n < 3*2^(k-1), then v = e_{2^(k-1)} - e_{2^k} satisfies M_n v = (k+1) v. Its core support is nonzero,
so it is independent of all symmetry modes. Hence delta_p(n) >= 1 whenever p | k+1.
Consequence: C1 (natural-density limit W_p) is FALSE for every p >= 7: for X = 1.5*2^k with k = -1 mod p,
#{n <= X : delta_p(n) >= 1}/X >= 1/3 > 1 - W_p(0).  (C1 disproved by proof, not by data.)

## Predictions for the validation sample (n in [1000,2600]) derived from P1:
- p=11 (k=10): every sampled n in [1024,1536) has delta_11 >= 1.
- p=2,3 (k=11, k+1=12): every sampled n in [2048,2600] has delta_2 >= 1 and delta_3 >= 1.
- p in {5,7,13,17,19,23,29,31}: P1 forces nothing in this range.

## H1 (replacement hypothesis, NOT the frozen conjecture):
Let tau_p(n) = number of independent "local core modes" (P1-type and other bounded-support core modes).
Conjecture: delta_p(n) - tau_p(n) follows W_p in logarithmic density, for p >= 7. (tau_p not yet fully characterized.)

## H2 (growth law, partially proved): for odd p with e = ord_p(2),
rank_p K(D_n) >= c_p n (log log n)^(e-1) / log n  (proved for e = 2, i.e. p = 3, with c_3 = 1/2; sketched for e > 2).

## Validation outcome (recorded after reading outA/outB): C1 FAILS declared criterion at p=7 and p=11; passes p=13..31.
## C2 tightness FAILS at p=3 (delta_3 ranges 3..26). Theorem 1: no negative delta. P1 predictions: all confirmed.

## H4 (new, post-validation): "Mersenne top-vertex modes".
S_p(n) = { k in (n/2, n] : p | d(k)-1 }. Top vertices are pairwise non-adjacent, so any x supported on S_p with
sum_k x_k * 1[proper divisors of k, >=2] = 0 is in ker(M_n mod p). For odd p these include squarefree e-almost-primes
(e = ord_p 2, d = 2^e). Claim: span(symmetry modes + S_p modes + P1) accounts for delta growth at p=3 and p=7.
