# Revision 5 — independent Lean handoff (Luma, 18 December 2026)

## Integration and verification
Copy only the six new `Rev4Core/Review*.lean` files into the Mathlib-only
project A of a **working copy** of Rev 4/5. No existing source files need to be
replaced. All new theorem declarations compiled on Lean 4.37.0-rc2 (compiler
commit 97c12b4b3a30da846df0acb6ea9bedffa21428ea) with Mathlib pinned to
e47bb54395afdff63598e17ec9949c29f2c26a0d. See the raw final compiler logs
and full axiom/type report in evidence/. The only diagnostics in successful
new-file builds were linter/deprecation warnings. None of the seven audited
theorem closures depends on sorryAx or any project-added axiom.

The original Rev 4 source archive, checked both before and after:
SHA-256 2d8ac5939684fe408d75b4fd48461485116491b49dc1b73a8f425649cb15e2d8.
Original modules Weighted, MultiTwin, DivAll and PRank were independently
recompiled from the archive. The dependency sources came from pinned commit
archives; Mathlib's cache was restored for those sources. Direct lean calls
were used with explicit LEAN_PATH instead of claiming a clean Lake build.
The extracted scratch project's Lake manifest was temporarily rewritten for
local package paths; the frozen ZIP and original source modules were unchanged.

## Results and scope

1. **ReviewRank.support_bound**: general finite support rank argument;
   no hypothesis about divisibility graphs, only that outside the chosen rows
   the chosen columns vanish.
2. **DivGraph.review_rank_bound_counts**: the exact finite bound from p. 8
   of the independent review:
   S_k(n) - S_k(floor(n/2)) - sum_{j=1}^{k-1} S_j(n) <= rk_p K(D_n).
   Here S counts positive squarefree integers with k prime factors.
   Hypotheses: p prime, k positive, 2^k = 1 in ZMod p. Subtraction is truncated
   over natural numbers; this is equivalent to the asserted lower-bound
   inequality over integers because rank is nonnegative. Includes the actual
   arithmetic of top vertices, divisor counting, and the original project's
   cokernel p-rank bridge. This is fully checked, not conditional on Landau.
3. **ReviewGrid.grid_bound / grid_bound_embed**: equal-sized finite grid
   coordinate cancellation (one anchor per side); if every row ignores some
   coordinate then |alpha|^|I| independent modes exist. The embedding theorem
   permits arbitrary injective placement of columns into a larger matrix.
4. **DivGraph.review_grid_rank**: specializes the grid row-cancellation to the
   actual reduced divisor-graph Laplacian for a supplied equal-sided grid
   with injective labels, specified prime-factor sets, and top-half squarefree
   membership, and 2^|I| = 1 mod p. Formal conclusion is a lower bound on
   total p-rank. Does not formalize prime interval existence, the core
   projection/residual inequalities, the p=2 block construction, nor the
   correction subtraction for C*. Do not claim that these residual
   conjecture refutations are fully formalized. The conventional review
   proofs remain separate.
5. **DivGraph.review_growth_conditional**: proves eventual lower bound
   (1/(2*(k-1)!) - epsilon) * n*(log log n)^(k-1)/log n, for every
   epsilon>0, with the three normalized counting limits stated as explicit
   theorem arguments. Also proves eventual positivity of the scale.
   The limits are the normalized main count, half-interval count and
   lower-order sum. They follow mathematically from Landau for fixed k,
   but that implication and Landau itself are NOT formalized here.
   No claim is made of an unconditional Lean proof of theorem 5.5.

The file ReviewAxioms.lean prints all main axiom closures and three principal
theorem types. It provides a compact independent scope check.

## Suggested rerun
From the root of the copied project A with the pinned toolchain and its
Mathlib dependencies and caches installed, run `bash verify-review.sh`.
The script uses the same direct-Lean technique used in the successful review
builds. Alternatively integrate the modules into the normal Lake project and
build the new ReviewAxioms module with Lake. This handoff does not include the
large toolchain/cache or compiled oleans.
