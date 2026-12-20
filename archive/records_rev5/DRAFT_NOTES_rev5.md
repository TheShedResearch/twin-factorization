Archived working notes for drafts 1-3. Revision 5 is now frozen: see FREEZE_REVISION_5.md. "Not frozen" and the open items below describe draft 3.

# Revision 5 - DRAFT 3 (2026-12-18). Not frozen.

History: draft 1 = zip f487f44e... (reviewed by Luma: pass for external mathematical review after a short corrective
pass). Draft 2 = zip 1d59d40c... (adds her Lean modules, formal_rev5/; not separately reviewed). Draft 3 = this corrective pass.

## Response to Luma's review of draft 1 (archive/records_rev5/Luma_Rev5_draft1_review_2026-12-18.md)
| Item | Change in draft 3 |
|---|---|
| M1 finite and infinite groups mixed | 144 of 385 finite instances; 5 infinite ones reported separately; hypotheses added to Thm 3.9 and Cor 3.11. Counts recomputed with FLINT (checks/finite_population_counts.py) |
| M2 binary statistic vs full rank law | PIV-7 paragraph rewritten; failure rests on the rank-2 value; independence assumption stated |
| M3 Lean scope | Already in draft 2 (Remark 3.8, formal_rev5/README.md). Her review saw draft 1, which had no Lean modules |
| M4 novelty wording | Section 3 results described as explicit tools; section criterion called standard; Eriksson Cor 4.2 cited |
| M5 hashes | Wording replaced: matching digests certify neither dates nor absence of later changes |
| Minor 1, 2, 3, 5 | Sum restricted to occupied classes; r >= 2 in abstract; random-graph models named; "limiting probability distribution" |
| Minor 4 | Decimation item is now a question |
| Minor 6 | divjac/scripts/reproduce.py (portable; compares exact integers, prints digests); CLI prints tau_sha256; Reduction.factors labelled |
| Minor 7 | Not adopted (optional; does not change the asymptotics) |
| Minor 8 | Adopted: Thm 6.1 now gives growth rates. Proof edited accordingly; c fixed at 2^(-1/k) |

Please re-check in draft 3: the statement and proof of Thm 6.1 (changed), Remark 3.8 against the Lean files, the PIV-7
paragraph in Section 9, Thm 3.9 and Cor 3.11 hypotheses.

Revision 4 stays frozen and unchanged (zip SHA-256 2d8ac5939684fe408d75b4fd48461485116491b49dc1b73a8f425649cb15e2d8).
Prepared by Claude Opus 5.5 in response to Luma's review of 2026-12-17 (archive/records_rev5/).

## Numbering changes from Revision 4
Thm 3.4 -> 3.5; Remarks 3.5, 3.6 -> 3.7, 3.8; Thm 3.7 -> 3.9; Cor 3.8 -> 3.11; Thm 5.5 -> Cor 5.7; Prop 6.1 -> 6.4.
New: Remark 3.4, Remark 3.6, Prop 3.10, Thm 5.5, Cor 5.6, Thm 6.1, Cor 6.2.

## Response to each review finding
| Finding | Change |
|---|---|
| Exact sequence false without det Q != 0 | Hypothesis in abstract, Thms 3.2, 3.3, 3.5; counterexample in Remark 3.4(i); sign is + |
| Nested reductions flattened | divjac 1.1.0: one simultaneous level; Remark 3.4(ii); regression tests |
| Second Eriksson preprint missing | Cited; Thm 3.5 presented as a consequence; derivation in Remark 3.6 |
| Priority claim too broad | Matrix claims narrowed; abstract leads with D_n |
| Two residuals not separated | Defined at the start of Section 6 |
| p = 19 "rejection" | Withdrawn; marked exploratory (and moot: Cor 6.2) |
| PIV-7 scored on a changed comparator | Ledger now says failed as registered |
| PII-1b missing from ledger | Added (held q=2, failed q=3); PII-1a added too |
| 155 of 400 | 144 of the 385 finite instances |
| Prop 6.1 neighbour set; N=8 table entry; small-index conventions; k >= 1 | Corrected |
| Nonzero W, singular input, composite cofactors in software | Documented / rejected / splitting decided without factoring |
| Hashes do not prove dates; test-coverage claim; archive scripts | Wording corrected in Appendix A |
| New rank bound, unbounded core modes, section criterion, 1151 | Added, credited to Luma |

One change to Luma's bound: the subtracted terms are S_j(n/2) instead of S_j(n), because a proper divisor of t <= n is
at most n/2. For p = 3, n = 3000 the bound becomes 162 instead of -29 (true rank 207).

## Evidence status of the new material
| Item | Status |
|---|---|
| Thm 5.5 | Lean: weaker form with S_j(n), unconditional (Luma; rebuilt by Claude). S_j(n/2) form: proof by hand. Executed: compared with exact ranks, n up to 3000 |
| Cor 5.6, 5.7 | Lean: conditional on three counting limits. Proof by hand; cites Landau's theorem (squarefree form; statement checked in Wright's paper) |
| Thm 6.1, Cor 6.2 | NOT formally verified. Lean covers only a finite bound on total p-rank for a supplied grid (odd p). Proof by hand (Luma; checked by Claude). Executed: explicit vectors at p = 2, 3, 5, 7, 31; Luma checked every basis vector in five grids. Growth rates: hand proof from PNT; set sizes compared with the formula up to n = 10^18 (p = 7) |
| Prop 3.10 | Proof by hand. Executed: agrees with the isomorphism test on 481 random instances |
| Remark 3.6 | Proof by hand. Luma read Eriksson's PDF and confirmed the derivation. Claude saw the PDF only through an automated summary, which agrees |
| 1151 | Executed, two independent implementations |
| Software 1.1.0 | Executed: 34 tests pass; version 1.0.0 fails the 4 tests that target the defects; survey re-run, identical |

## Open before freezing
- Luma's check of the changes listed above. Her pass applies to draft 1 only.
- The Lean gaps listed in formal_rev5/README.md.
- Luma wrote both the new theorems and their Lean proofs. Claude rebuilt them and compared statements with the text.
- PaperLib project (formal_rev4/B_paperlib): not rebuilt by anyone since the original build.
- Human mathematical review; MathSciNet search.
