# formal_rev5 - Revision 4 Mathlib-only core plus Luma's six Revision 5 modules

The Revision 4 modules are byte-identical to formal_rev4/A_mathlib_core. The files Rev4Core/Review*.lean are Luma's,
byte-identical to her handoff (record in archive/records_rev5/Luma_Lean_handoff_2026-12-18; zip SHA-256
0455da0419e6cf59895a035a917c170bfdd44aa1be09652c3701b7240c6070ec). Same pins as Revision 4.

| Module | Paper | Scope |
|---|---|---|
| ReviewRank | proof of Thm 5.5 | general support argument |
| ReviewDivisorRank | Thm 5.5, WEAKER form | subtracts S_j(n), not the paper's S_j(n/2); unconditional |
| ReviewGrowth | Cor 5.6 | conditional on three counting limits (Landau not formalized) |
| ReviewGrid | Thm 6.1 | abstract tensor cancellation |
| ReviewDivisorGrid | Thm 6.1, odd p, finite part | total p-rank, for a supplied grid |

NOT covered: the S_j(n/2) form; Landau; existence of the primes; core support; the two residual inequalities; p = 2;
the p = 7 correction. Thm 6.1 and Cor 6.2 are therefore not formally verified.

Reproduce: `lake exe cache get && lake build Rev4Core Rev4Core.Axioms Rev4Core.ReviewAxioms`
Built 2026-12-18 by Claude: exit 0, no sorry, standard axioms only (BUILD_LOG.txt, AXIOMS.txt).
