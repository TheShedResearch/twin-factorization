# Licensing

This repository is dual-licensed: permissive for everything executable,
Creative Commons Attribution for everything written. Credit is required in
both cases; commercial use is permitted in both cases.

## The rule

- **Executable files** — `.py`, `.c`, `.sh`, `.lean`, `lakefile.toml`,
  `pyproject.toml` — anywhere in the repository are under the **Apache
  License 2.0**. See `LICENSE`, with the attribution notice in `NOTICE`.
- **Everything else** — manuscript, data, logs, manifests, records, reviews,
  diffs and documentation — is under **CC BY 4.0**. See `LICENSE-PAPER.md`.

Two exclusions apply to both limbs of that rule:

- **The licence texts themselves** (`LICENSE`, `LICENSE-PAPER.md`, and this
  file's quotations of them) are not relicensed. The Apache License 2.0 text
  is published by the Apache Software Foundation and may be reproduced but not
  modified; the CC BY 4.0 legal code is published by Creative Commons.
- **Third-party material already governed by its own terms** keeps those
  terms. Nothing here purports to relicense it.

**Archived `.zip` files are containers, not documents.** The rule applies to
their contents individually, not to the container's extension. The two
evidence archives under `archive/records_rev5/` hold scripts (Apache-2.0)
alongside logs, checksums and review notes (CC BY 4.0).

The lists below are a guide to where things sit. The rule above governs, so
a file added later is covered without amending this document.

## Apache License 2.0

    divjac/                                   Python package, CLI, tests, scripts
    formal/                                   Lean 4 project (Revision 3 scope)
    formal_rev4/                              Lean 4 projects (A_mathlib_core, B_paperlib)
    formal_rev5/                              Lean 4 project (Revision 5 scope)
    archive/code/                             experiment scripts (.py, .c, .sh)
    archive/records_rev5/checks/              verification scripts
    archive/records_rev5/Luma_Lean_handoff_2026-12-18/verify-review.sh
    archive/rev3_additions/block_compression/ block-compression checks (.py)

## CC BY 4.0

    paper/                      manuscript (LaTeX source and PDF)
    archive/data/               raw computational output
    archive/records/            pre-registration ledger and frozen predictions
    archive/records_rev3/       investigation record, originality audits
    archive/records_rev4/       Revision 4 records, reviews and diffs
    archive/records_rev5/       Revision 5 records, reviews, diffs, Lean handoff
                                logs and evidence (except the scripts listed above)
    archive/records_rev6/       Revision 6 records, Gemini critique, diffs
    archive/manifests_prior/    manifests for earlier revisions
    README.md, FREEZE_*.md, MANIFEST_SHA256_rev6.txt

## Notes

**AI-generated review documents.** The archive reproduces reviews and critiques
produced by AI systems — Luma (GPT 6.2) across revisions, and Google Gemini on
Revision 5 — and releases them under the licences above with the rest of the
record, to the extent of the rights Randy Grosswiler holds in them. Whether
AI-generated text attracts copyright protection at all is an unsettled legal
question in several jurisdictions. Nothing here asserts a position on that, or
on what any provider's terms do or do not convey; the grant extends only as far
as the underlying rights extend, and no further.

**Mathlib and formal-papers.** The Lean projects depend on Mathlib
(Apache-2.0) and, for `formal_rev4/B_paperlib`, on Google DeepMind's
formal-papers library. Neither is vendored here — both are fetched by Lake at
the commits pinned in each project's `lake-manifest.json`, under their own
licences.
