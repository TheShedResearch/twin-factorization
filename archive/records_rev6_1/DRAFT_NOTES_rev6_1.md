# Revision 6.1 — draft notes (prepared by Claude Opus 5.5, 2026-12-23)

Status: FROZEN 2026-12-23 after Luma's verification (see FREEZE_REVISION_6_1.md). Corrections to frozen Revision 6.
Revision 6 stays frozen and unchanged (zip SHA-256 410494b3950f96a08a667447c26b93fb2f56906e0bada10a627d7c2c3683e3f2;
Zenodo version 6.0.1, DOI 10.5281/zenodo.25439375). FREEZE_REVISION_6.md says later changes go into Revision 7. Randy and
Luma agreed to issue this as a limited corrections release, 6.1, because no theorem changes.

## Source of the findings
Luma's adversarial review of Revision 6, run on OpenAI's GPT 6.3 Astra model (2026-12-23):
- Luma_Astra_Rev6_review_2026-12-23.pdf (the referee report), archived here.
Held in the authors' internal archive and NOT published with this release, because they contain the full proposed
rank-density proof, which is a separate research candidate pending independent human verification:
- Rank-Density-Note.pdf, SHA-256 d8f682bf46df2a13f9a8bc18be985d910b68eeaf0912008e94c5b8c2b27ada99
- Twin-Reproduction.zip (the review's programs, logs and data, including the note's source), SHA-256 8638e20d6bc9ae4ec0be14d64ef2f4e9fcafc6fd469107989423fdcb5168f55c
Claude assessed every finding independently before making changes (chat of 2026-12-23).

## Finding -> action
| Finding | Verdict | Action in 6.1 |
|---|---|---|
| M1 split CLI reports a vacuous split for non-divisor graphs | Confirmed: code reading, hand computation for coprime 4 (Z/2 -> Z/8 -> Z/4, non-split), and execution | divjac 1.1.1: the CLI refuses non-divisor graphs and reports the family policy and count. Regression tests added. Erratum (x) |
| M2 PII-1b scored against a stronger reading | Agreed (relabel, not an upgrade) | Ledger: held as registered at q=2 and q=3; all-torsion reading failed at q=3. Footnote expanded. Erratum (xii) |
| M3 tree analogy overclaimed; repunit order rule lacks exceptions | Agreed | Abstract, introduction, text after Thm 5.2 now say "analogue", give the p divides a-1 and p divides a cases, and disclaim any reduction of tree results. Erratum (xi) |
| Remark 3.7 locator "2.1(3)" is ambiguous | Agreed | Now "Thm. 2.1(i), equation (3)". Erratum (xiii) |
| Appendix A / Remark 3.8: Lean scope of Lemma 4.1 | Confirmed in formal_rev5/Rev4Core/Weighted.lean: fibW_block is stated for Fin 2 fibres at every weight; fibA_block (DivAll.lean) covers all fibres at w=1 | Scope stated exactly. Erratum (xiii) |
| Appendix A: corank clause of Thm 3.3 | Confirmed: there is no separate Lean statement; it follows immediately from the formalized form | Labelled hand. Erratum (xiii) |
| SG_6 "1094" | Agreed: 1094 reduced coordinates, 1095 vertices | Table 2 footnote. Erratum (xiii) |
| __init__.py docstring says G_m = A_m^(1) | Agreed: the code uses A_weighted(m,1), which is A_m^(2) in the paper's notation | Docstring fixed. Erratum (xiii) |
| 9(2) open problem | The density note exists | Disclosure sentence in Luma's wording: proposed, pending human verification, outside this revision |

## Not adopted in 6.1 (optional; can go in Revision 7)
- PII-4b ledger wording ("5 leads the forced odd ranks, 3 leads the actual ones"): not independently verified by Claude.
- CLI: check the split refusal before building the graph (Luma; a speed-only change, deferred so the verified
  code is not changed after verification).
- check_compression_divisor.py concatenates Smith lists in its first two checks (possible false negative, not a false
  pass); |Q|/n column labels at 2600/3000; documented size limits of the historical C tools; the Lean crosswalk table
  Astra suggests for external readers.
- Astra's editorial advice to "lead with the residual theorem": agreed with Luma that it is reasonable for presentation,
  but restructuring the paper is beyond a corrections release.

## Errors found in the review itself
- Astra's table for F_2 (review p. 11) gives the exponent of 1151 at N = 5..9 as 0, 1, 0, 0, 0. Its own exact data files
  (results/F2_5..9.txt in the internal reproduction zip) give 0, 1, 2, 5, 8, and so does divjac/scripts/reproduce.py. The paper
  claims only "exactly once at N = 6", which is correct. (Checked by Claude, executed.)

## Evidence (labels per Show Me — Prove It)
Executed by Claude, 2026-12-23, Python 3.13, python-flint 0.9, in a copy of the public repository whose 217 files match
MANIFEST_SHA256_rev6.txt:
- divjac test suite: 41 passed (34 previous + 7 new).
- New tests run against the UNPATCHED Revision 6 code: the 5 CLI refusal tests and the divisor-54 field test fail as
  expected (the tests detect the defect).
- Astra's cli_regression.py on the patched package: exit 0 (divisor 54 passes; three explicit refusals).
- scripts/splitting_survey.py 220: output byte-identical to the archived splitting_survey.json.
- scripts/reproduce.py: all checks passed.
- tau via twin reduction equals the direct FLINT determinant at n = 300 (same SHA-256 of the digits).
- LaTeX: compiles with no errors, undefined references or overfull lines; 18 pages.
- A first version of the patch also guarded split_report in the library. The survey run caught it: small divisor n
  legitimately have no twin families. The library change was reverted, so the library is identical to Revision 6.
Reasoned only:
- The paper text changes (wording, exceptions to the repunit rule). The arithmetic examples in them were checked by hand.
Not done:
- Lean was not rebuilt. All Lean files are byte-identical to Revision 6 (diff -rq).
- The final manifest is generated at freeze.

## Changed files (complete list; diff -rq against Revision 6)
CITATION.cff (not in the Rev 6 manifest; it is one of the repository files outside it), README.md, divjac/README.md, divjac/divjac/__init__.py, divjac/divjac/__main__.py, divjac/pyproject.toml,
divjac/tests/test_divjac.py, paper/divjac.tex, paper/divjac.pdf, and this new folder archive/records_rev6_1/.
Exact diffs: paper_rev6_to_rev6_1.diff, software_rev6_to_rev6_1.diff (both in this folder).

## Release checklist (Luma's five items, 2026-12-23)
1. Version-specific citation: CITATION.cff now says v6.1.0, keeps the v6.0.1 version DOI as a preserved entry, and points
   the top-level doi to the concept DOI until Zenodo mints the 6.1 version DOI. AT RELEASE: set date-released to the
   real release date, and add the new version DOI (top-level doi + identifiers) in a follow-up commit, as was done
   for v6.0.1. DONE in draft, two fields to finish at release.
2. Errata: paper errata (x)-(xiii), revision-history paragraph, AI-contributions sentence, this file. DONE.
3. SHA-256 manifest: MANIFEST_SHA256_rev6_1.txt covers every file. Regenerate and check with sha256sum -c after the
   last edit before freezing (any change after it voids it). MANIFEST_SHA256_rev6.txt is kept unchanged: it now fails
   on exactly the 8 changed files, which is the intended cross-check. DONE for this draft; REDO at freeze.
4. Regression suite: 41 tests, Astra's cli_regression, splitting survey byte-identical, reproduce.py. DONE; rerun at freeze.
5. Preserve 6.0.1: do not delete or move the v6.0 / v6.0.1 tags or the GitHub release; cut a NEW release v6.1.0.
   Zenodo then adds a new version under the concept DOI and keeps 10.5281/zenodo.25439375 resolving to 6.0.1. Keep
   review_candidate_rev6.zip (sha 410494b3...) in Research/Math Paper. The paper and README state that 6.0.1 is
   unchanged. Randy's step.

## Verification
Luma verified this draft on 2026-12-23 (relayed by Randy): 41/41 tests, 230/230 manifest checks, survey byte-identical,
reproduce.py passed, CLI refusals for all five unsupported families, divisor 54 unchanged, all 18 pages inspected, theorem
statements and proofs unchanged against Revision 6; she also confirmed the 1151 error in the review. Lean not rebuilt
(sources unchanged). Changes after her verification, all non-code: README test count 34 -> 41; the density note and the
review's reproduction zip withheld from the public archive (her recommendation); draft labels removed; CITATION date;
FREEZE_REVISION_6_1.md; manifest regenerated.

## Verifier commands (as used)
  (cd divjac && pip install -e . && pytest -q tests)
  python -m divjac split coprime 4        # must refuse with a message, no traceback
  python -m divjac split divisor 54       # split=false, gcd=880, family_count=3
  python <Astra zip>/cli_regression.py .  # exit 0
  cd divjac && mkdir t && cd t && python ../scripts/splitting_survey.py 220 && cmp splitting_survey.json ../splitting_survey.json
Then read paper_rev6_to_rev6_1.diff against the review's findings.
