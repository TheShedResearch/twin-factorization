# PART IV — frozen before any Part IV computation (2026-12-06). Prompted by Luma's critique.

## Corrections accepted (wording, no computation needed)
- T-F gives an EXTENSION 0 -> coker(B)^(r-1) -> K -> R -> 0, not a direct sum. Splitting is a separate question.
- Large prime factors of det Q_n show the residual is not a product of small/forced factors. They are NOT evidence of
  statistical randomness. Randomness evidence = p-rank distributions; its statistical power must be stated.

## Theory to prove
T-F' (twins with inter-twin coupling W): blocks B on diagonal, identical W between every pair of twins, identical
  couplings to the core. Then 0 -> coker(B-W)^(r-1) -> coker S -> coker Q -> 0, Q = [[A, E],[r F, B+(r-1)W]].
  Vertex twins: open twins (W=0, B=[d]) give (Z/d)^(r-1); closed twins (W=-1) give (Z/(d+1))^(r-1).
Exactness consequences for computation: det S = det(B-W)^(r-1) det Q (exact). rank_p K = rank_p coker Q EXACTLY
  whenever p does not divide det(B-W) (the lower-right block is invertible mod p). Otherwise only bounds.

## Predictions
PIV-1 (splitting) For D_n, n <= 70: the extension is NOT always split — at least one n where the invariant factors
  of K(D_n) differ from those of (+) coker(G_m)^(r_m-1) (+) R_n.   [uncertain; either outcome informative]
PIV-2 (reduction ratio) |Q_n| / (n-1) in [0.30, 0.50] for divisor graphs at n ~ 2600 (heuristic: ~0.31 core + n/(2 log n)).
PIV-3 (speedup, exact tau via FLINT det) divisor graph n ~ 2000: speedup of (reduce + det Q) over det(full) in [5x, 40x].
PIV-4 (controls) Erdos-Renyi G(n,1/2) and Sierpinski graphs: generic twin detection finds ~no twins; reduction
  overhead makes the pipeline SLOWER than direct FLINT (ratio < 1.0).
PIV-5 (threshold/hyperbola graph): vertex-twin reduction iterated collapses the matrix to size < 5% of n,
  giving > 100x speedup for tau at n ~ 2000.
PIV-6 (generality) The vertex-twin algorithm gives nonzero reduction on at least 2 of: coprime graph, hyperbola graph,
  complete multipartite graphs, Erdos-Renyi; and ~zero on Erdos-Renyi.
PIV-7 (statistics) The C* data (N=84, p>=13) cannot distinguish W_p from a simple alternative "rank 0 w.p. 0.90,
  else 1" at 95% confidence (i.e., our randomness evidence is weak). Checked by binomial/likelihood test.

## Outcomes (appended after computation)
T-F' proved (substitution sum_{j!=i} y_j = z - y_i); TwinReduce det identity verified on divisor/coprime/hyperbola/ER/SG.
PIV-1 HELD: non-split extension at n=54 (2-part Z/8+Z/256 vs sub(+)quo Z/16+Z/128); 1 of 45 composite n in [10,70].
PIV-7 HELD (and worse): W_p(0) vs naive 1-1/p differ by ~p^-3; log-LR ~ 0.01 => data cannot discriminate CL from
  "p | det w.p. 1/p". Additionally p=19 REJECTS W_19(0): 73/84, exact binomial p = 0.0047 < Bonferroni 0.0083.
  The pre-declared C* criterion (|dP0|>0.08) was too lenient; C* at p=19 is statistically rejected.
Benchmark outcomes (grid.jsonl, grid2.jsonl): PIV-2 FAILED (|Q|/n 0.63-0.67); PIV-3 HELD (9.2x at n=2000);
PIV-4 HELD for ER (0.65-0.83x), tie for Sierpinski det (1.06x), slower for SG rank (0.68x); PIV-5 HELD (4.3%, 272x at 2000;
640x at 3000); PIV-6 HELD (coprime, hyperbola, divisor reduce; ER 0%). Harness bug disclosed: >4300-digit str conversion
crashed first runs for coprime/ER n=2000 (both methods); rerun after fix.
