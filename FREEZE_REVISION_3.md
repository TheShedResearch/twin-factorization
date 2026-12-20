# Revision 3 — frozen review candidate (2026-12-06)

Title: *Twin factorization and the critical groups of divisibility graphs*.
Author: Randy Grosswiler. The AI contributions (Claude Opus 5.5, Luma GPT 6.2) are listed in the paper's dedicated section.

This revision is frozen. Later changes go into Revision 4, and Revision 3 itself is not edited.

## What changed since Revision 2.1

The changes come from the originality audits (Claude, Luma) and Luma's review of the Revision 3 draft.

- **Byline, title and prior work.**
  - The byline follows COPE.
  - The paper has a new title.
  - The "Relation to prior work" section covers 16 new references, with concurrent work by Eriksson credited.
- **New results.**
  - Theorem 3.4 (compression).
  - A sharpened Corollary 3.8.
- **Theorem 5.2 strengthened.**
  - The forced mode is shown to be independent of the constant kernel of the Laplacian, so the critical group has p-torsion.
  - Forced orbit torsion is now distinguished from torsion in general.
- **Corrected statements.**
  - The Section 6 multiplicities are stated as valuation lower bounds, which were attained in every case computed.
  - Theorem 4.2 is restricted to classes with r_m(n) ≥ 1.
  - Proposition 6.1 is restricted to k ≥ 2.
- **Software.** twin_reduce now rejects duplicate or overlapping families (KI-1); 27 tests.
- **Lean 4 formalization (formal/).**
  - Contents: Theorems 3.2–3.4, Theorem 3.7(c), Lemma 4.1, Theorem 4.2 (single class), and Theorem 5.4 at p = 3 (conditional on Ramanujan).
  - No `sorry`, and only the standard axioms.
  - A clean `lake build` succeeded. The log, `lake-manifest.json` and `AXIOMS.txt` are included.

## Still required before submission (see the paper's AI-contributions section)

A qualified human mathematician must check:
- Theorem 3.7(a),(b);
- the multi-class part of Theorem 4.2;
- Theorem 5.2;
- Theorem 5.3;
- the general case of Theorem 5.4;
- Theorem 5.5;
- that the Lean statements match the text.

MathSciNet was not searched, because we have no access.

## Records

- `archive/records_rev3/` holds:
  - the full originality audit (Claude);
  - the full investigation record;
  - the originality-challenge brief;
  - Luma's reciprocal review and her Revision 3 review.
- The chat transcripts themselves are not exportable from inside the session. The account holder can export them through claude.ai's data export.
- `archive/rev3_additions/` holds the dated note on block compression and KNOWN_ISSUES for Revision 2.1.
