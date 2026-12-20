# Rev4Core — Revision 4 candidate results needing only Mathlib

Not part of frozen Revision 3. Separate, independently reproducible Lake project.
Pins: Lean v4.37.0-rc2 (lean-toolchain); Mathlib e47bb54395afdff63598e17ec9949c29f2c26a0d — the same pin as
the Revision 3 formalization. All resolved package revisions: lake-manifest.json.

Modules (paper numbering of Revision 3)
- GcdSplit.lean   — Thm 3.7(b), gcd = 1 form (matrix form is Newman 1974, Thm 2).
- Weighted.lean   — Rev 3 core (Basic.lean, verbatim) + weighted gadget A_m^(w), Lemma 4.1 for all weights,
                    Thm 5.3 divisibility clause, Thm 5.4 general clause (Mathlib weak PNT).
- MultiTwin.lean  — abstract: several twin families at once. Direct sum of coker(B_k)^(|copies|-1) embeds in
                    coker M (det M != 0; averaging proof); corank bound over any field.
- DivAll.lean     — Thm 4.2 for ALL prime classes at once: forced_subgroup_all, corank_all.
- PRank.lean      — rk_p(G) := dim_{F_p}(F_p (x) G); rk_p(coker A) = corank_p(A) for every square integer A.
- RankGrowth.lean — Thm 4.2 rank form (rank_all); Thm 5.3 rank growth: for p | g_m, eventually
                    rk_p K(D_n) >= (1-eps) n/(m(m+1) log n) (rank_growth); rk_p K(D_n) -> infinity.
- ThreeRank.lean  — Thm 5.5 CONDITIONAL: rank3_huxley assumes `ShortIntervalPrimes` (a Prop argument, not an
                    axiom): lower half of PNT in (x-h, x] for x^(2/3) <= h <= x (consequence of Huxley 1972).
                    Unconditional parts: cork3_Gm (cork_3 G_m >= r_1(m)-1), rank3_lower.
- Orbit.lean      — Thm 5.2 for finite posets: Fibred structure, fibred_block, step_singular, Orbit chains,
                    orbit_criterion, laplacian_corank_two (w0 = 1), depth_periodic.
                    Not formalized: "connected => p divides |K|".
- Axioms.lean     — #print axioms for every result listed above.

Results: BUILD_LOG.txt (lake build, exit 0, no errors, no sorry), AXIOMS.txt (every entry:
[propext, Classical.choice, Quot.sound]). Reproduce: `lake exe cache get` then `lake build Rev4Core Rev4Core.Axioms`.
