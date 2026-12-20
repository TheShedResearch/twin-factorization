# Revision 5 - frozen review candidate (2026-12-18)

Title: *Twin factorization and the critical groups of divisibility graphs*. Author: Randy Grosswiler.
AI contributions (Claude Opus 5.5, Luma GPT 6.2) are listed in the paper's dedicated section.
This revision is frozen; later changes go into Revision 6. Revisions 2, 2.1, 3 and 4 are preserved unchanged
(Rev 4 review_candidate_rev4.zip SHA-256 2d8ac5939684fe408d75b4fd48461485116491b49dc1b73a8f425649cb15e2d8).

Full change list and response to each review finding: archive/records_rev5/DRAFT_NOTES_rev5.md.

## Review status, exactly
- Luma reviewed draft 1 in writing (archive/records_rev5/Luma_Rev5_draft1_review_2026-12-18.md): pass for external
  mathematical review after a short corrective revision. Draft 3 made those corrections.
- Her instruction to freeze, given after draft 3, was relayed by Randy Grosswiler. No written review of draft 3 is on file.
- After that, Claude's final proofread changed wording only: the date line; two attribution sentences; a punctuation error
  and an ambiguous reference in Remark 3.7; one stale section number; one symbol in open problem 2. No theorem, proof,
  number, code or Lean file changed. Exact diff: archive/records_rev5/paper_rev5draft3_to_frozen.diff.
- No human mathematician has reviewed this revision.

## Machine-checked (Lean 4 + Mathlib, standard axioms only)
As in FREEZE_REVISION_4.md, with Revision 5 numbering (map in DRAFT_NOTES_rev5.md), plus Luma's modules in formal_rev5/:
| Paper item | Scope |
|---|---|
| Thm 5.5 | weaker form only: subtracts S_j(n), not S_j(n/2) |
| Cor 5.6 | conditional on three counting limits that follow from Landau's theorem |
| Thm 6.1 | finite bound on total p-rank for a supplied grid, odd p; NOT the theorem itself |

## Not machine-checked
- Thm 5.5 in the stated S_j(n/2) form; Landau's theorem; Thm 6.1; Cor 6.2; Prop 6.4; Prop 3.10; Remark 3.6.
- Everything else listed as not formalized in Remark 3.8 and in the paper's human-review checklist.

## Still outstanding
Professional mathematical review; MathSciNet search; a second build of formal_rev4/B_paperlib (only the original build log
exists); independent check that the Lean statements match the text.

## Verify
sha256sum -c MANIFEST_SHA256_rev5.txt ; python divjac/scripts/reproduce.py ; (cd divjac && pytest -q tests)
