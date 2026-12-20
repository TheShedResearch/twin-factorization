# PART III — frozen before any Part III computation (2026-12-06)

## Theory claim (to prove)
T-F (twin factorization, group level). For S as in Lemma A (core block A, r twin blocks B, identical coupling E,
no coupling between twins), there is an exact sequence 0 -> coker(B)^(r-1) -> coker(S) -> coker(Q) -> 0 with
Q = [[A, E],[r E^T, B]], and det S = det(B)^(r-1) det(Q).
Consequence for D_n: tau(D_n) = prod_m g_m^(r_m(n)-1) * det(Q_n), and K(D_n) contains
(+)_m coker(G_m)^(r_m - 1) as a SUBGROUP (not only as rank bound).

## Predictions
PIII-1 (identity check) tau(D_n) = prod_m g_m^(r_m-1) * det Q_n exactly, for all n <= 200 tested. [failure => T-F wrong]
PIII-2 (smoothness dichotomy) Let tau_N = tau(D_N(F_2)) (spanning trees of polynomial divisibility graph, deg <= N).
   Prediction: NOT fully forced — for some N <= 8, tau_N has a prime factor > 10^6.
   (Alternative outcome would indicate a Sierpinski-type closed product formula.)
PIII-3 Same for the residual factor: det Q_n for the integer divisor graph has a prime factor > 10^6 for most n in [100,200]
   (>= 80% of composite n tested).
PIII-4 (smoothness of forced part) every prime factor of prod_m g_m^(r_m-1) is < 10^7 for n <= 200 (trivially, g_m small) —
   control, not a real prediction.

## Added after seeing small factors of tau_N (before checking these):
PIII-5 Twin-exponent law, large prime: 13716893 | det A_3^(2)(F_2). Prediction: v(tau_7) = I_2(4)-1 = 2 and
  v(tau_8) = I_2(5)-1 = 5 for p = 13716893; and 850974644323751 (from A_4^(2)) has v(tau_9) = I_2(5)-1 = 5 [if computed].
Outcomes so far: PIII-1 held (0 mismatches, n in [30,200]); PIII-2 held (cofactor >1e6 from N=4); PIII-3 held (80/80).
 631 exponents 1,2,5,8 for N=5..8 match I_2(N-2)-1 exactly. Unexplained: 1151^1 at N=6.
Outcome PIII-5: HELD exactly (13716893: 2,5,8 at N=7,8,9; 850974644323751: 5 at N=9; 631: 17 at N=9).
PIII-6 (registered before computing): residual Jacobian R_n = coker(Q_n). For p in {13,17,19} and composite n in [300,620],
  the frequency of rank_p R_n = 0 is within 0.10 of W_p(0). For p = 7, R_n inherits P1-type core modes, so no prediction.
Outcome PIII-6: HELD (p=13: .922 vs .923; 17: .941 vs .941; 19: .944 vs .947; N=269). p=7,11 deviate (no prediction made).
H7 (post-hoc, exploratory): the p=7,11 excess in R_n comes from classes with p | r_m, where Q_n's coupling row r_m E^T
  vanishes mod p and G_m decouples. Correction: subtract sum_m [p | r_m] * corank_p(G_m).
H7 outcome: explains p=7 (corrected .881/.112 vs W .855/.142); NOT p=11 (11-excess occurs in long contiguous runs of n,
  e.g. 377-402, 492-600: deterministic, unexplained).

## CONJECTURE C* (frozen before any R_n computation on n > 620)
Residual Jacobian R_n = coker(Q_n) (twin factorization quotient). For p >= 13:
  #{n <= X : rank_p R_n = r}/X -> W_p(r) (natural density, composite n).
For p = 7: same after subtracting sum_m [7 | r_m] corank_7(G_m).
Out-of-sample test: the 84 random composite n in [1000,2600] (sample_n.txt), p in {7*,13,17,19,23,29,31}.
Failure criterion: |P(rank=0) - W_p(0)| > 0.08 for any tested p, or P(rank>=2) > 3 occurrences for any p >= 13.
