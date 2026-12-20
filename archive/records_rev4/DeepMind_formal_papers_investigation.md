# Google DeepMind formal-papers / PaperLib investigation (2026-12-06), record

The full report is the Claude Doc "DeepMind formal-papers / PaperLib: Investigation Report"
(https://claude.ai/artifact/UTPG1zHQUVWKAXfKFQx3ip). Its sections 4 and 7 describe the state BEFORE the
second formalization round; that round (Thm 4.2 all classes, Thm 5.3 rank growth, Thm 5.2, conditional Thm 5.5)
is recorded in formal_rev4/A_mathlib_core/README.md and REV4 notes in FREEZE_REVISION_4.md.

Key findings carried into Revision 4:
- Repository google-deepmind/formal-papers, commit 91adefe6461210c45db016e24d90cbff62062886 (PaperLib; Lean v4.36.0,
  Mathlib fc4f59e5 = v4.36.0, TauCeti v4.36.0). 587 megatheorem declarations (private axioms); none occurs in any
  closure used here.
- Prior art: Newman (1974), J. Res. NBS 78B, Thm 2 = matrix form of Thm 3.7(b), gcd-one case (checked against the
  original PDF); Reiner-Smith arXiv:2402.15453 and Smith arXiv:2602.18621 compute Z/2 summands from leaf twin classes in
  cones over trees (read via summary and Lean module docs; a direct reading of Reiner-Smith Sec. 5 is recommended).
- Negative search of 14,176 formalized-paper metadata files: no critical groups of divisibility graphs, integral twin
  factorization, g_m or Mersenne torsion. PaperLib covers permissively licensed works only; this is weak evidence.
- Correction of a Claude error: the prime number theorem IS in Mathlib (Mathlib/NumberTheory/LSeries/WeakPNT.lean),
  including the pin used by Revision 3.
