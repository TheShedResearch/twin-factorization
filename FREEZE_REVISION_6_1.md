# Revision 6.1 - frozen corrections release (2026-12-23)

Title: *Twin factorization and the critical groups of divisibility graphs*. Author: Randy Grosswiler.
Revision 6.1 corrects frozen Revision 6. No theorem, lemma, corollary, proposition or proof is added, removed or changed;
theorem numbers are unchanged. Revision 6 is preserved unchanged (FREEZE_REVISION_6.md; zip SHA-256
410494b3950f96a08a667447c26b93fb2f56906e0bada10a627d7c2c3683e3f2; Zenodo version 6.0.1, DOI 10.5281/zenodo.25439375).
Later changes go into Revision 7.

## What changed
Errata (x)-(xiii) in the paper; divjac 1.1.1 (the split command refuses graphs other than the divisor graph).
Full list, evidence and exact diffs: archive/records_rev6_1/.

## Review status, exactly
- Source of the findings: Luma's adversarial review of Revision 6, run on GPT 6.3 Astra (archive/records_rev6_1/).
- Corrections prepared and verified by Claude (Opus 5.5); independently verified by Luma, who executed the checks herself
  (relayed by Randy). Details in archive/records_rev6_1/DRAFT_NOTES_rev6_1.md.
- A proposed rank-density theorem from the same review is NOT part of this release; it is disclosed in Section 9(2)
  and held internally pending independent human verification.
- No human mathematician has reviewed any revision.

## Final checks (Claude, 2026-12-23)
- LaTeX: no errors, undefined references or overfull lines. Package tests: 41 passed. scripts/reproduce.py: passed.
  splitting survey to 220: byte-identical. Astra's CLI regression: passes.
- Lean: not rebuilt; all Lean sources byte-identical to Revision 6.

## Verify
sha256sum -c MANIFEST_SHA256_rev6_1.txt ; python divjac/scripts/reproduce.py ; (cd divjac && pytest -q tests)
