Archived working notes. Revision 6 is now frozen: see FREEZE_REVISION_6.md.

# Revision 6 - DRAFT (2026-12-19). Presentation only. Not frozen.

Revision 5 stays frozen (zip SHA-256 d1c80199bc7451a170b374b7bb1bd09f3d7deeb7d4f4fa994edb1465deb1e6b3).
No theorem is added, removed or altered. Theorem numbers are unchanged. The divjac library, its tests and all Lean files are
identical to Revision 5. Corollary 4.3 writes K(D_n) out for every rank (notation only).

## Changes
| Where | Change |
|---|---|
| Section 1 | Opens with the mechanism: why the residual cannot stabilize. Main results reordered |
| Abstract | Speedup sentence removed |
| Thm 3.9(c), proof | Explicit matrix identity S T = T diag(Q', I x (B-W)) and the conjugation between Q' and Q |
| Thm 4.2, proof | Proof of the swap automorphism added (it was asserted only); nonsingularity of Q_n stated |
| Thm 5.3, proof | Written in three steps; says why the nested-reduction caution does not apply |
| Appendix A (new) | Evidence status of every result; which bounds are vacuous at small n |
| Appendix B | Old Section 8 (computation); blank FLINT entry explained |
| Appendix C | Ledger, plus the failed statistical tests from old Section 9 |
| Sections 8, 9 | Old Sections 9, 10 |
| scripts/reproduce.py | New checks: Thm 4.2 (n = 4..120), Lemma 4.1, Thm 3.9(c), Remark 3.4(ii), Prop 6.4, Table 1 (N = 5, 6, 7) |

## Outside critique (Google Gemini, given the Revision 5 PDF by Randy; archive/records_rev6/)
| Point | Outcome |
|---|---|
| Thm 4.2 not fully formalized | Already disclosed; written proof expanded |
| Nested reductions contradict Remark 3.4(ii) | Not so: Thm 5.3 passes kernel vectors only; now stated |
| Thm 5.3 and 3.9(c) too terse | Accepted |
| Asymptotic vs finite | Already separated in Remarks 5.8, 6.3; table added |
| Non-blind check; no timestamps | Already disclosed; cannot be repaired afterwards |
| Garbled formulas and tables | Not present in the PDF or source |
| No equality certificates | Already in reproduce.py; extended |
| AI audits are not human review | Agreed; stated in the paper |
| Lead with the mechanism, one primary contribution | Accepted |

## Please check (Luma)
1. The three expanded proofs: Thm 3.9(c), 4.2, 5.3.
2. The mechanism paragraph in Section 1 against Thm 6.1.
3. Appendix A against Remark 3.8 and the Lean files.
