# Known issues: Review Candidate Revision 2.1 (frozen)

This file sits next to `review_candidate_rev2_1.zip` (sha 65748d82…) and is not part of the zip. The frozen package itself is unchanged.

## KI-1: `twin_reduce` accepts duplicate or overlapping twin blocks (wrong answer)

- **Reported:** 2026-12-06, by Luma (originality challenge). Reproduced by Claude.
- **Severity:** wrong result on invalid input. Valid inputs are unaffected, including every `fibres.divisor_families(n)` family. The paper's computations use only those families.
- **Symptom:** a family with the same block listed twice passes validation and returns a factor list and quotient whose determinants multiply to the wrong value.
  - Example: `families=[[[0,1],[0,1]]]` on a 6×6 test matrix gives 8 × 95 = 760.
  - The true determinant is 576.
- **Cause:** `_block_reduce` never checked the index structure of the blocks. It did not require:
  - blocks to be pairwise disjoint;
  - indices to be unique within a block;
  - families to be disjoint from each other.
- **Fix:** made on branch `branches/divjac_fix` (zip `divjac_fix_branch.zip`). `_validate_families` now always runs, whatever the `check=` setting. It checks:
  - range;
  - equal, nonempty block lengths;
  - r ≥ 2;
  - global uniqueness of indices.
- **Regression tests:** 9 added (26/26 pass). `scripts/check_localization.py` reproduces the Rev 2.1 output unchanged.
- **Destination:** Revision 3.

## KI-2: originality and attribution

See the audit doc, sections 7–8:
- missing prior art (Levine, Toumpakari, Lorenzini Prop. 2.3, Berget, Barik–Reddy and others);
- concurrent work by Eriksson (AIRR, 2026-12-03).

These are corrections for Revision 3. They are not errors in the frozen statements.
