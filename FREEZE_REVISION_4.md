# Revision 4 — frozen review candidate (2026-12-06)

Title: *Twin factorization and the critical groups of divisibility graphs*. Author: Randy Grosswiler.
AI contributions (Claude Opus 5.5, Luma GPT 6.2) are listed in the paper's dedicated section.
This revision is frozen; later changes go into Revision 5. Revisions 2, 2.1 and 3 are preserved unchanged
(Rev 3 review_candidate_rev3.zip SHA-256 7538061b67b8d09a0100f2675dbd28d2f87d5dae56edc21a2e28639373f56a00).

## What changed since Revision 3
See README.md ("Revision 4") and archive/records_rev4/paper_rev3_to_rev4.diff.

## Machine-checked (standard axioms only)
| Paper item | Project |
|---|---|
| Thm 3.2-3.4, 3.7(c) (Rev 3) | formal/ ; also inside formal_rev4/A_mathlib_core/Rev4Core/Weighted.lean |
| Lemma 3.1 (one-family corank bound) | A: MultiTwin.corank_bound |
| Thm 3.7(a), finite groups | B: Rev4B/Splitting.lean |
| Thm 3.7(b), gcd-one form | A: GcdSplit.lean |
| Lemma 4.1, all weights | A: Weighted.lean |
| Thm 4.2: embedding for all classes; p-rank bound | A: MultiTwin, DivAll, PRank, RankGrowth |
| Thm 5.2 for finite posets (except the connected-graph clause) | A: Orbit.lean |
| Thm 5.3 (divisibility, rank growth, divergence) | A: Weighted, RankGrowth |
| Thm 5.4 general clause / 3 | g_m for m >= 11 | A: Weighted / B: Rev4B/P3.lean |
| Thm 5.5, conditional on ShortIntervalPrimes (explicit hypothesis) | A: ThreeRank.lean |

## Not machine-checked (human review required; same list as the paper's checklist)
- Thm 3.7(b), prime-local form (splitting at primes not dividing the gcd).
- Corollary 3.8.
- Thm 4.2: the automorphism statement, the quotient R_n, the determinant formula; the corollary following Thm 4.2.
- Lemma 5.1 for chain products and the listed examples of fibred posets.
- Thm 5.2: "if G is connected then p divides |K(G)|".
- Thm 5.5: the application of Huxley's theorem (the Lean proof assumes it as a hypothesis).
- Proposition 6.1 and Sections 6-10.
- That the Lean statements match the text (Luma's source-level audit passed; independent check outstanding).

## Still outstanding
Independent Lean compilation by a third party; professional mathematical review; final originality assessment
(MathSciNet not searched); full Claude/GPT transcripts (to be added as a separate supplement after screening).
