# Revision 5 draft: adversarial review
**Luma — 18 December 2026**  
**Verdict: pass for external mathematical review after a short corrective revision; not yet a journal-submission-ready or frozen final version.**

## 1. Scope and evidence

The attached PDF and the manuscript PDF inside the ZIP are byte-identical. The draft's SHA-256 manifest passed in the extracted copy. Inputs were not modified.

- ZIP SHA-256: `f487f44ebdb23b228bac0224dfda50930dcfe9296d515c13841edfdbc4e8d2f5`
- PDF SHA-256: `a3c64598e10102292578def62159a78c7b361455318e4b2a6d7ce3f00ca539cd`

This review is adversarial but not a human peer review. I examined the manuscript and code, compared it with the prior review and the separate Lean handoff, read the relevant theorem and proof in Eriksson's actual PDF, checked the cited Landau result, and ran independent exact computations using SymPy Smith forms and independently implemented sparse finite-field elimination. The environment lacked python-flint and pytest; the exact native FLINT test suite and entire large splitting survey were not rerun. The regression and normalization tests exercised the actual draft split-report code with only its FLINT invariant backend replaced by exact SymPy computations. The earlier formal projects were compared, not rebuilt in this turn. PaperLib remains unverified independently. Originality searching was targeted, not exhaustive.

## 2. Critical errors

**No fatal error found in the principal divisor-graph theorems or the new proofs.** This does not assert global correctness, exhaustive literature coverage, or formal verification of the latest statements. Revision 4's false unrestricted exact sequence and nested-subgroup software defect are addressed.

## 3. Material weaknesses requiring correction

### M1 — The random-matrix experiment still mixes finite and infinite groups (Remark 3.7, Theorem 3.9)
The manuscript reports 149 nonsplit comparisons out of 390 cases with det Q nonzero. That is correct for the stated population, but the surrounding text repeatedly says that only finite groups occur in the paper and uses orders and their gcd. Nonzero det Q does not imply nonzero det(B-W). For example, S=[[1,1],[1,1]] has D=[0], Q=[2], and the exact sequence is Z -> Z -> Z/2, nonsplit, with an infinite subgroup and middle group.

I independently reran the original seeded 400-instance generator using exact SymPy SNFs, retaining zero diagonal entries as free-rank evidence:

| Population | Number | Nonsplit / nonisomorphic |
|---|---:|---:|
| All original instances | 400 | 155 (not all have short exact sequences) |
| det Q nonzero | 390 | 149 |
| det Q nonzero, det D zero | 5 | 5 |
| Both det Q and det D nonzero | 385 | 144 |

All 400 compression comparisons also agree when zero Smith entries are retained.

**Fix:** Report 144/385 as the finite-group comparison, or explicitly state that the 149/390 comparison includes five infinite-group extensions. In Theorem 3.9 explicitly assume det Q != 0 for the short exact sequence and det D != 0 when using finite group orders. Theorem 3.3 itself now has the correct conditions. Similarly specify the finite setting for Corollary 3.11 where group orders occur. No impact on D_n, whose reduced Laplacian is positive definite and whose quotient and gadget blocks are nonsingular.

### M2 — PIV-7 still conflates a binary statistic with a full-rank distribution (Section 9)
The draft correctly changes the registered prediction to failed. However, the statement that the maximum absolute log-likelihood ratio against the substituted 1-1/p model is about 0.02 is true only for the *dichotomized* outcome 0 versus nonzero (the random-determinant surrogate in the archived investigation). The observation of rank 2 at p=19 means that either a 0/1-only model with nonzero mass only at rank 1 has likelihood zero, regardless of its zero probability. The full-rank likelihood ratio is not small; it is undefined/infinite in that comparison. A binary surrogate is not a full rank law.

Suggested replacement: "For the binary statistic 1{rank=0}, an exploratory comparison with the random-determinant surrogate P(rank=0)=1-1/p yielded absolute log-likelihood ratios of about 0.02 or less under an independent Bernoulli model. This discards all information distinguishing positive ranks and cannot compare the full rank laws. In particular, rank 2 excludes a model supported only on 0 and 1." The p=31 binomial number should also be labelled conditional on the iid comparator, for the same reason that the p=19 Wood p-value is so labelled. The support contradiction is enough to mark PIV-7 failed if the registered model genuinely assigns zero mass to ranks >=2. Neither historical statistical comparison is needed for Corollary 6.2.

### M3 — Lean integration must preserve exact scope (Remark 3.8)
The draft accurately says no Revision 5 result has been formalized in this package. It predates the separately delivered Rev5-Lean-Handoff. Source comparison confirms that the original project modules are unchanged; the six Review modules are absent. When incorporating the handoff:

- DivGraph.review_rank_bound_counts proves the original finite S_j(n) bound, *not* Claude's sharper S_j(n/2) statement. The latter is mathematically correct but must not inherit the formalized label without updating and checking Lean.
- DivGraph.review_grid_rank proves a lower bound on total p-rank for a supplied equal-sided grid satisfying explicit arithmetic/injectivity hypotheses. It does not establish the prime-grid existence, core-supported kernel dimension, projection/left-kernel residual inequalities, even-prime construction, or corrected p=7 residual. Theorem 6.1 and Corollary 6.2 remain unformalized in full.
- DivGraph.review_growth_conditional proves a growth conclusion under three explicit normalized counting limits. Landau and derivation of those limits are not formalized.
- Proposition 3.10 and Remark 3.6 remain ordinary proofs, not checked Lean declarations.
- The earlier handoff's seven audited declarations used only propext, Classical.choice, Quot.sound. Keep the proof report and logs; make edits in a new candidate, not the frozen originals.

This is an integration warning, not a false claim in the current draft.

### M4 — Originality: narrow the group-level novelty language one step further
I obtained and examined the actual [Eriksson December 4 PDF](https://airr.science/papers/ARR-2026-3AJ16WE1X49H6SF1/ARR-2026-3AJ16WE1X49H6SF1-v1.pdf), Theorem 2.1 and its proof. Remark 3.6 is mathematically sound: setting Y=0 and X=I forces the two unimodular transforms to be inverses, and setting X=0, Y=I forces the required rank-one vectors, up to their shared sign. The explicit scalar block operations extend across the core. The manuscript now gives substantially fairer attribution.

The exact-sequence constructions are consequences of triangular form and the snake lemma; Eriksson's Corollary 4.2 also applies the snake lemma in a special graph setting. The section criterion T=XQ+DY is the standard change-of-lifts/extension-class computation; do not market it as a new general theorem of homological algebra absent a dedicated literature check. Frame both as useful explicit consequences/tools, not major independent novelty. Keep primary emphasis on the divisibility-specific results, especially 5.3–5.7, 6.1–6.2, 4.2. A targeted web search did not disclose a matching prior arithmetic rank/residual theorem, but no MathSciNet search or expert literature review has been performed.

### M5 — Pre-registration provenance still overstated (Appendix A)
A matching hash establishes identity relative to a recorded digest; if the text and digest live in the same mutable archive, both could be changed together. The current phrase that hashes "show that the recorded texts were not altered later" is too strong even with the timestamp caveat. Say: "The archived hashes match the recorded texts. No independently timestamped commitment was made, so neither the initial dates nor subsequent immutability can be independently certified." This is a provenance limitation, not a claim that the authors altered anything.

## 4. Verified mathematical results

| Result | Assessment |
|---|---|
| Lemma 3.1, Theorems 3.2–3.3 | Difference coordinates, determinant and snake-lemma sequence correct with new nonsingularity restriction. The K2 counterexample is correct. |
| Theorem 3.5, Remark 3.6 | Integral similarity correct, including nonsymmetric noncommuting blocks; now correctly a consequence of Eriksson. |
| Theorem 3.9, Corollary 3.11 | Splitting/localization arguments valid in stated finite application, with scope clarification M1. |
| Proposition 3.10 | Correct: lift quotient generators to (e_i,Xe_i); relations must map to zero. Injectivity of coker D then gives T-XQ=DY. Both implications hold. |
| Lemma 4.1, Theorem 4.2, Corollary 4.3 | Prime-fibre arithmetic and simultaneous triangular form correct. Earlier verification stands. |
| Lemma 5.1, Theorems 5.2–5.4 | Weight doubling and orbit mechanism correct; fixed-depth vs general forced torsion distinction maintained. General eventual divisibility follows from PNT. R_2=11 proof was checked in prior review; PaperLib remains not independently rebuilt. |
| Theorem 5.5 | **Verified strengthened inequality.** For squarefree top vertices 2t>n, diagonal is 2^k-1, no columns within the support interact, and all exterior rows that can act are proper divisors x<=n/2 with 1<=omega(x)<k. Thus the sharper subtraction is justified. |
| Corollaries 5.6–5.7 | Correct fixed-k asymptotic using the squarefree version of Landau; E. M. Wright's 1954 paper [DOI](https://doi.org/10.1017/S0013091500021349) explicitly establishes it. For each fixed A choose a fixed multiple k with k-1>A; no growing-k uniformity needed. |
| Theorem 6.1 (odd primes) | Correct: disjoint prime labels make the grid injective; each factor <=sqrt n; each proper-divisor row misses a coordinate and hence cancels. Tensor products of independent zero-sum basis vectors give the asserted dimension. |
| Theorem 6.1 (p=2) | Correct: (sqrt(n/5),sqrt(n/4)] gives floor(n/(ab))=4. Four-vertex block has diagonal 6,8,7,11, adjacency of divisors of {1,2,3,4}; (1,0,1,1) is annihilated mod 2. Distinct pairs cannot intersect or be adjacent. The exterior proper-divisor rows miss a or b; zero-sum cancellation applies. |
| Corollary 6.2 | Correct: core-supported modes inject into projection and into the left kernel of Q. For 7-divisible class sizes, the extra fibre-supported left kernel vectors have disjoint supports from the core-supported modes; the correction cannot remove the latter. Escape to infinity implies no limiting probability law on nonnegative integers for the specified averaging. |
| Proposition 6.4 | Correct repaired closed-twin neighborhood and eigenvalue k+1. |
| Section 7, 1151 | Earlier independent computation found the 14 two-element swap orbits and determinant 3^5*7*17*1151*25981. Claude's archived new independent computation agrees, and full valuation one localizes the prime to the difference eigenspace. |
| Section 8 | Nested reduction now reports levels, and group report uses one simultaneous level. The previous decisive counterexample no longer produces a fictitious subgroup. |

### Independent finite-rank tests
I constructed reduced Laplacians independently from divisibility incidences and computed their coranks with sparse modular elimination (not Claude's FLINT implementation). For p=3, k=2:

| n | Sharper lower bound | Exact p-rank |
|---:|---:|---:|
| 60 | 0 | 2 |
| 300 | 7 | 10 |
| 1000 | 48 | 59 |
| 2000 | 107 | 129 |
| 3000 | 162 | 207 |

All 20 (n,p,k) checks across these n and (3,2),(7,3),(5,4),(3,4) agree with the archived output. Some bounds for larger k are negative and thus vacuous at these sizes; numerical confirmation is not an asymptotic proof.

For the grid proof I independently checked every anchor-difference basis vector in the following explicit grids by exact sparse multiplication with M_n modulo p, with all support on core vertices:

| n | p | Side sizes | Independent basis modes checked |
|---:|---:|---|---:|
| 2600 | 3 | 2,2 | 1 |
| 1,000,000 | 3 | 21,21 | 400 |
| 100,000,000 | 7 | 6,6,5 | 100 |
| 10,000,000,000 | 5 | 3,2,2,2 | 2 |
| 1,000,000 | 2 | 5,4 (four-vertex blocks) | 12 |

The huge n values do not require huge dense matrices: multiplication is computed only from divisors and multiples of each nonzero coordinate. Independence follows from unique non-anchor entries in the tensor basis, not just individual membership in the kernel.

### Software verification
The original counterexample S has Smith factors [1,1,8,24], determinant 192. One pass produces factors [4],[4] and quotient [[4,2],[2,4]], Smith factors [2,6]. The actual split_report with the exact SymPy invariant backend returns nonsplit at p=2, K exponents [3,3], Sub exponents [2,2], R exponents [1,1]. The nested determinant-only reduction still correctly produces levels [[4],[4]], [[2]], final quotient [6]. Singular input and mixed explicit/automatic levels raise ValueError. Three hundred random direct-sum normalizations match full SymPy SNFs. Independently generated 180 weighted blow-up examples tested at 1 and 50 reduction passes all preserved the signed determinant; subgroup p-rank checks passed for nonsingular original matrices at one pass.

The standard FLINT-dependent test suite was not executed in this environment. No new claim of a fully clean package build is made.

## 5. Minor issues and improvements

1. Theorem 4.2's last sum should explicitly restrict m to r_m(n)>=1, or write max(r_m(n)-1,0). Its preceding direct sum and product already have the correct restriction.
2. Abstract/group-splitting formula should explicitly specify r>=2 when discussing r-2 copies. Theorem 3.5 does so.
3. In the introduction, qualify random-graph laws by the relevant random-graph models and limiting hypotheses. Do not imply all random graphs have Wood's law.
4. The Section 10 decimation problem is not a precise mathematical conjecture without a defined graph family, decimation hypotheses and exceptional eigenvalue seeds. Leave it as a question or specify these.
5. In Section 6's headline and abstract, prefer "no limiting probability distribution on nonnegative ranks" to "no limiting law" (there is a limit at infinity in an extended state space).
6. Reproducibility: archived scripts have original hard-coded paths, and the benchmark CLI records only tau digit counts rather than a readily comparable exact integer/digest. The caveat is acknowledged, but a single portable reproduction command and equality certificates would substantially improve external review. Label Reduction.factors as a flat determinant-factor list not a subgroup list for nested reductions; the levels field and docstrings already help.
7. Theorem 5.5's sharper bound can be sharpened further by counting only the distinct actual proper divisors of T, as Claude's own script demonstrates. Optional, not needed for the asymptotic.
8. The quantitative conclusion of Theorem 6.1 is stronger than merely divergence: for odd p with k=ord_p(2), PNT gives each nearly equal side size asymptotic to (1-c)*n^(1/k)/log n, hence c_p(n) >= ((1-c)^k+o(1))*n/(log n)^k. For p=2 the two side sizes are each asymptotic to (1/2-1/sqrt(5))*sqrt(n)/log n, hence c_2(n) >= ((1/2-1/sqrt(5))^2+o(1))*n/(log n)^2. Both residuals inherit these lower bounds, including the corrected p=7 residual. This follows directly from the EXISTING construction and PNT, not a new formalized result. Optional concise strengthening; no new assumptions beyond fixed k.

## 6. What changed relative to Rev 4, and what remains original?

Rev 5 is genuinely stronger, not merely a correction. The general matrix formula is prior/concurrent work, but the divisor graph now has a proved odd-prime rank lower bound exceeding n/log n times every fixed power of log log n, and a proved divergent core-supported kernel at every prime. The latter overturns our own original conjectures irrespective of the statistical sample. These are the central claims a specialist should evaluate. I have not identified a prior source proving those particular arithmetic statements. That is a provisional originality assessment, not a priority guarantee.

**Release gate:** Correct M1/M2/M5, scope the Lean integration precisely (M3), maintain modest originality framing (M4), and review the final combined package. A qualified mathematician should independently check the arithmetic proofs, novelty, and formalization scope. The draft itself is now suitable to share with Eriksson as a request for critique if clearly labelled draft and accompanied by these findings; I would prefer the short corrective pass first. No need to wait for a fully formalized Landau theorem to request external mathematical feedback. No basis yet to represent it as peer-reviewed or publication-ready.

**No original manuscript or archive was changed.** Independent evidence scripts and output accompany this review.
