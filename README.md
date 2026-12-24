# Research package — Twin factorization and the critical groups of divisibility graphs
# REVISION 6.1 — FROZEN CORRECTIONS RELEASE (2026-12-23). Start with FREEZE_REVISION_6_1.md. Revision 6 itself: FREEZE_REVISION_6.md and Zenodo version 6.0.1, unchanged. Earlier revisions are frozen separately. Revisions 2, 2.1, 3 and 4 are frozen separately.

paper/      divjac.pdf (18 pp.) and LaTeX source: theorems with proofs, computation, negative results, pre-registration ledger
divjac/     tested Python package (pip install -e divjac; pytest -q divjac/tests), CLI, splitting survey script + data
formal/     Revision 3 Lean 4 + Mathlib project (Theorems 3.2-3.4, 3.7(c), ...), unchanged
formal_rev5/ Revision 4 Mathlib core plus Luma's six Revision 5 modules (see its README for the exact scope)
formal_rev4/ Revision 4 Lean projects: A_mathlib_core (Mathlib only) and B_paperlib (Google DeepMind PaperLib)
archive/    complete investigation record, Parts I–IV: all experiment scripts, raw data, benchmark logs,
            frozen predictions with SHA-256 hashes (records/), and a README mapping files to sections
A living write-up with the full chronology (including failed conjectures) is the Claude Doc
"Sandpile Groups of the Divisor Graph — Full Investigation Record".

Reproduce the core claims:  python divjac/scripts/reproduce.py  (~10 s; eight groups of exact checks);  cd divjac && pip install -e . && pytest -q tests  (~2 s)
Reproduce the splitting survey:  python divjac/scripts/splitting_survey.py 220          (~10 min)
Benchmarks:  archive/code/bench1.py, grid.sh, grid2.sh (hours; results in archive/data/grid*.jsonl)

## Revision 2 (2026-12-06, after external critique by Luma)
- Paper: Theorem 5.5 proof corrected (log(n/m), not log n; statement unchanged); Theorem 3.4(c) added (splitting at
  every prime not dividing r, via localization) with Corollary 3.5 (divisor graph: non-split at p needs p | r_m and p | g_m);
  consistency check 0 violations in 119 non-split (n,p) pairs, n <= 220; errata paragraph in Appendix A.
- Software: block-twin validation now checks column (incoming) couplings as well as rows; regression test added;
  split_report() reports primes permitted by the localization criterion; scripts/check_localization.py. 17 tests pass.

## Revision 3 (2026-12-06, after independent originality audits by Claude and Luma)
- Byline follows COPE: author Randy Grosswiler; AI contributions (Claude Opus 5.5, Luma GPT 6.2) in a dedicated section.
  Title changed to lead with the new results. Revision 2.1 (original byline) preserved unchanged as the historical record.
- New: Theorem 3.4 (compression): r-2 copies of coker(B-W) always split off; Corollary 3.5 sharpened (at most one
  non-split copy per family; K(D_n) = (+) coker(G_m)^(r_m-2) (+) coker K_n). Vertex-module case due to Eriksson (AIRR, Dec 3 2026).
- New "Relation to prior work": Lorenzini, Faria/Merris, Alfaro-Corrales-Valencia, Barrett-Francis-Webb (+sequels), Wagner,
  Berget, Glass-Merino, Reiner-Tseng, Eriksson, Toumpakari, Levine, Barik-Reddy, Nikolopoulos-Palios-Papadopoulos, McNew, A356831.
- Software: twin_reduce now rejects duplicate/overlapping block families (KI-1, found by Luma); 10 tests added (27 pass);
  scripts/check_compression_divisor.py verifies iterated compression on D_n.
- archive/rev3_additions/: dated block-compression note with checks and hashes; KNOWN_ISSUES for Rev 2.1.
- Audit record: Claude Doc "Originality Audit: Twin Factorization and Mersenne Torsion (Rev 2.1)", sections 1-9.
- Pending before submission: proof check by a qualified human mathematician; MathSciNet search (no access).
- formal/: Lean 4 formalization of Theorems 3.2-3.4 (matrix identities, determinant formula, cokernel isomorphism,
  exact sequence); no sorry, standard axioms only. Remark 3.6 in the paper describes its scope.

## Revision 4 (2026-12-06, after the Google DeepMind formal-papers investigation and Luma's reviews)
- Paper: cites Newman 1974 for Thm 3.7(b) (classical) and Reiner-Smith 2024 / Smith 2026 (leaf twin classes in cones
  over trees); Thm 3.7(a) stated as used only for finite groups; proof of Thm 4.2 says the per-class similarities are
  applied simultaneously (iteration would give only a filtration) and adds the averaging proof of the embedding;
  formal-verification remark and human-review checklist reconciled with every unformalized statement.
- formal_rev4/A_mathlib_core: Thm 3.7(b) (gcd form), Lemma 4.1 (all weights), Thm 4.2 for all classes (embedding and
  p-rank bound), rk_p coker A = corank_p A, Thm 5.2 (finite posets), Thm 5.3 in full, Thm 5.4 general clause,
  Thm 5.5 conditional on the explicit hypothesis ShortIntervalPrimes (a consequence of Huxley's theorem, not an axiom).
- formal_rev4/B_paperlib: Thm 3.7(a) for finite groups (PaperLib Miyata), 3 | g_m for all m >= 11.
- All closures: propext, Classical.choice, Quot.sound only. No PaperLib megatheorem axioms.
- archive/records_rev4/: Luma's three Rev 4 reviews (verbatim), the formal-papers investigation record, paper diff.

## Revision 6.1 (December 2026, after Luma's adversarial review of Revision 6, run on GPT 6.3 Astra)
- Corrections only; no theorem added, removed or changed; theorem numbers unchanged. Errata (x)-(xiii) in the paper.
- divjac 1.1.1: `python -m divjac split` refuses graphs other than the divisor graph (it used to report a vacuous split).
- archive/records_rev6_1/: the review, change notes and exact diffs.

## For reviewers (start here)
1. paper/divjac.pdf (18 pp.). Verification scope: the "formal verification" remark in Section 3 (theorem numbers in the sections below are those of the revision they describe); the human-review
   checklist is at the end of the AI contributions section.
2. formal/ (Rev 3 project) and formal_rev4/A_mathlib_core: `lake exe cache get && lake build`.
   formal_rev4/B_paperlib: `lake build Rev4B Rev4B.Axioms` (fetches formal-papers at the pinned commit; long build).
   Each has BUILD_LOG.txt, lake-manifest.json and AXIOMS.txt.
3. divjac/: `pip install -e . && pytest -q tests` (41 tests). Scripts reproduce every computational claim.
4. archive/: investigation records, originality audits (records_rev3/), Rev 4 records, pre-registration ledger, raw data.
