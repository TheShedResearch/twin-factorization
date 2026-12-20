# Rev4B — Revision 4 candidate results that need PaperLib

Not part of frozen Revision 3. Separate, independently reproducible Lake project.

Pins: Lean v4.36.0 (lean-toolchain); google-deepmind/formal-papers commit
91adefe6461210c45db016e24d90cbff62062886 (lakefile.toml), which resolves to Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (v4.36.0) and TauCeti v4.36.0. All resolved package revisions: lake-manifest.json.

Modules
- Rev4B/Splitting.lean — Thm 3.7(a) for finite groups: TwinSplit.splits_iff_nonempty_equiv_prod
  (uses PaperLib Module.exists_section_of_linearEquiv_prod_of_isFiniteLength, Miyata).
- Rev4B/Ramanujan.lean — Rev4.two_primes_half: two distinct primes in (m/2, m] for every m >= 11
  (11 <= m < 250 by norm_num; m >= 250 via PaperLib.NumberTheory.card_dyadicPrimes_gt).
- Rev4B/P3.lean — Rev4.three_dvd_gm_of_ge_eleven: 3 | g_m for every m >= 11 (Thm 5.4, explicit clause).
  Contains a verbatim copy of the Rev 3 core Basic.lean (its old Lean-version header replaced).
- Rev4B/Axioms.lean — #print axioms for every new result and the two PaperLib lemmas used.

Results: BUILD_LOG.txt (lake build, exit 0, no errors), AXIOMS.txt (all: propext, Classical.choice, Quot.sound).

Reproduce: `lake build Rev4B Rev4B.Axioms`. A clean build fetches formal-papers and builds the needed PaperLib
modules from source (the dyadic prime count pulls in a zeta-certificate stack; ~1 h on our machine).
Do not use PaperLib's full prebuilt cache unless you have tens of GB free.
Note: lake-manifest.json was written by us from formal-papers' own manifest (FormalPapers entry added at the
pinned commit, its packages marked inherited); `lake build` accepted it unchanged.
