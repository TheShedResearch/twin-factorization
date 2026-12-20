# Dated note: block compression of twin factorization

- **Date:** 2026-12-06 (America/New_York)
- **Authors:** Claude Opus 5.5, Randy Grosswiler, Luma (GPT 6.2)
- **Status:** new result, derived after the Revision 2.1 freeze. It is not part of the frozen review candidate. It is intended for Revision 3.
- **Credit:** this generalizes Eriksson, *Universal Integral Smith Normal Forms under Twin-Module Contraction*, Theorem 2.1, equation (3) (AIRR ARR-2026-3W4QWH1Q2R8QKV62, dated 2026-12-03, posted 2026-12-04). Eriksson proves the case of homogeneous vertex modules (cliques or independent sets) in graph Laplacians. The second elimination step used below is his L_2 move.

## Setting

The setting is that of Rev 2.1, Lemma 3.1 / Theorem 3.3.

- S is an integer matrix on C ⊔ F_1 ⊔ … ⊔ F_r, with r ≥ 2 and each F_i identified with [a].
- The blocks satisfy:
  - S[F_i,F_i] = B;
  - S[F_i,F_j] = W for i ≠ j;
  - S[C,F_i] = E and S[F_i,C] = F;
  - S[C,C] = A.
- Symmetry is not assumed.
- Q = [[A, E], [rF, B+(r−1)W]], as in Theorem 3.3.

## Theorem (block compression)

S is similar over Z, via a unimodular P, to

    (I_{r−2} ⊗ (B−W)) ⊕ K,   K = [[A, E, 0], [rF, B+(r−1)W, 0], [F, W, B−W]],

where K is square of size |C| + 2a, in coordinates (x, z, w_2). Hence

    coker S ≅ coker(B−W)^{r−2} ⊕ coker K.

If B−W and Q are nonsingular, then

    0 → coker(B−W) → coker K → coker Q → 0.

## Corollary

The extension of Theorem 3.3 is the direct sum of r−2 split copies of coker(B−W) and a single extension of coker Q by one copy of coker(B−W).

Consequences:
- Whatever fails to split, per twin family, involves at most one copy of coker(B−W).
- With several families, at most one copy per family is entangled. This sharpens Corollary 3.5.

## Proof

1. **Rev 2.1 substitution.** Apply the substitution from the proof of Theorem 3.3:
   - y_1 = z − Σ_{i≥2} w_i and y_i = w_i;
   - replace the rows of F_1 by the sum of all twin rows.

   The rows then read:
   - core: Ax + Ez;
   - summed: rFx + (B+(r−1)W)z;
   - twin i ≥ 2: Fx + Wz + (B−W)w_i.
2. **Subtract twin row 2.** For each i ≥ 3, subtract twin row 2 from twin row i. The result is (B−W)(w_i − w_2).
3. **Substitute.** Put w_i' = w_i − w_2 for i ≥ 3. This is unimodular, and inverse to step 2, so the transform is a similarity. Row i (i ≥ 3) is now (B−W)w_i'.
4. **Check decoupling.** No other row involves w_i' (i ≥ 3):
   - the core and summed rows contain no w;
   - twin row 2 contains only w_2.

   So the matrix is block diagonal, with blocks K (on x, z, w_2) and I_{r−2} ⊗ (B−W).
5. **Exact sequence for K.** K has the shape [[Q, 0], [*, B−W]]. The snake-lemma argument of Theorem 3.2, applied to it, gives the sequence. ∎

## Numerical checks

The scripts in this folder use divjac 2.1 invariant_factors.

- **`check_block_compression.py`.** 400 random non-symmetric integer instances (|C| ≤ 3, a ≤ 3, r ≤ 5).
  - Invariant factors of S equal those of (B−W)^{⊕(r−2)} ⊕ K in all 400 cases (0 failures).
  - In 155 of the 400, the naive full split (B−W)^{⊕(r−1)} ⊕ Q gives the wrong invariants. So the r−2 statement is sharper than "extension of r−1 copies".
- **`check_eriksson_thm21.py`.** 300 random blow-ups H[(m_i, ε_i)].
  - Eriksson (3) as an SNF identity: 0 failures.
  - Eriksson (5) as a spanning-tree formula: 0 failures.

The outputs are in the `.out` files. SHA-256 hashes are in `SHA256SUMS`.

## Open

- Whether the remaining single-copy extension in K has a closed-form splitting criterion sharper than Theorem 3.4 (a)–(c).
- Whether Eriksson's c ≥ 2 windmill analysis of his 3×3 core suggests one.
