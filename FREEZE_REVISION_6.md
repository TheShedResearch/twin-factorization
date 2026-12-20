# Revision 6 - frozen review candidate (2026-12-19)

Title: *Twin factorization and the critical groups of divisibility graphs*. Author: Randy Grosswiler.
AI contributions are listed in the paper's dedicated section. This revision is frozen; later changes go into Revision 7.
Frozen earlier and unchanged: Revisions 2, 2.1, 3, 4, 5
(Rev 5 zip SHA-256 d1c80199bc7451a170b374b7bb1bd09f3d7deeb7d4f4fa994edb1465deb1e6b3).

Revision 6 is a presentation revision of Revision 5: same theorems, same numbers, same library and Lean files.
Change list: archive/records_rev6/DRAFT_NOTES_rev6.md. Exact diff: archive/records_rev6/paper_rev5_to_rev6.diff.

## Review status, exactly
- Luma reviewed the Revision 6 draft (zip SHA-256 d9396c699cfbe66344f399d8e553815994a2a82752bece5191e48df89bc594de) and
  found no issues, as relayed by Randy Grosswiler. No written report is on file.
- After that the paper changed in one place only: the date line (draft -> frozen). Package notes were updated to match.
- Google Gemini critiqued Revision 5 from the PDF (archive/records_rev6/): not ready for publication; no incorrect theorem
  reported. It has not seen Revision 6.
- No human mathematician has reviewed any revision.

## Final checks (Claude, 2026-12-19)
- LaTeX: no errors, undefined references or overfull lines; no uncited bibliography entries.
- Lean: formal_rev5 rebuilt with Lake in a fresh project directory, using the existing compiled Mathlib; success; axiom list
  identical to formal_rev5/AXIOMS.txt. NOT rebuilt this time: formal/, formal_rev4/ (files unchanged).
- scripts/reproduce.py: all checks passed. Package tests: 34 passed.

## Formalization scope
Appendix A and Remark 3.8 of the paper. In particular Theorem 6.1 and Corollary 6.2 are not formally verified, and
Theorem 5.5 is formalized only in the weaker S_j(n) form.

## Still outstanding
Professional mathematical review; MathSciNet search; a second build of formal_rev4/B_paperlib.

## Verify
sha256sum -c MANIFEST_SHA256_rev6.txt ; python divjac/scripts/reproduce.py ; (cd divjac && pytest -q tests)
