# Originality Audit: Twin Factorization and Mersenne Torsion (Rev 2.1)

Dec 6, 2026 · @Randy Grosswiler

## 1. Verdict summary

**Scope.** This is an adversarial originality audit of the frozen review candidate, Revision 2.1 (zip sha 65748d82…). The package was not modified. I did not consult the other investigator's audit before writing this report.

**Bottom line.** Most of the structural machinery is not new, and the paper presents it as if it were.

- **Vertex-twin factor (Z\_d)^{r−1} and Proposition P1.** These follow directly from known results:
  - Faria (1985): twin difference vectors are Laplacian eigenvectors.
  - Lorenzini (JCTB 2008), Prop. 2.3: µ independent integral eigenvectors for an integer eigenvalue λ force (Z/λ)^{µ−1} into the critical group.
  - Alfaro–Corrales–Valencia (2017): a full theory of critical ideals under twin duplication.
- **Block-twin exact sequence T-F / T-F'.** A unimodular change of basis that the paper does not cite. It belongs to an established family:
  - Levine 2009: exact sequences for trees with identical branches.
  - Berget 2013: exact sequence under reflective symmetry, with only 2-torsion error.
  - Reiner–Tseng: kernels of covering surjections.
  - Glass–Merino: dihedral quotients.

  I found no prior statement in exactly the paper's form (r identical blocks with arbitrary common coupling). It is a modest variant, not a new tool.
- **Mersenne / orbit criterion (Theorem O).** The core phenomenon is already known for regular trees: nested identical copies produce repunit torsion 1+a+…+a^k, and a prime's first appearance is timed by ord\_p(a) (Levine 2009, Thms 1.2 and 4.1, proving Toumpakari's conjecture). The paper's t^k − 1 with Zsigmondy is the same mechanism in a poset-product setting. This is a genuine extension, not a discovery.
- **What survives.** I found no prior work on the critical group of the divisibility graph on {1..n} itself. The arithmetic results there are the strongest originality candidates:
  - Theorem 5.3: every prime divides some gadget determinant g\_m.
  - Theorem 5.4: eventual divisibility, e.g. 3 | g\_m for m ≥ 11.
  - Theorem 5.5: rank\_3 lower bound of order n log log n / log n.

  Their methods are routine (twin counting plus prime-counting estimates), so the novelty lies in the object, not the technique.
- **Software (TwinReduce).** The vertex-twin part duplicates published “twin reduction” (Barik–Reddy 2023, spectral) and modular-decomposition spanning-tree counting (Nikolopoulos–Palios–Papadopoulos 2014). The name collides with existing terminology. The block-twin part with exact-sequence output is a small but real convenience.

**Biggest gap I could not close.** OEIS search pages, MathSciNet and zbMATH were inaccessible. So “no prior work on the divisor graph's sandpile group” is a negative search result with medium-low confidence, not a proof of novelty.

## 2. Classification table

**Labels.** A = already in the literature in equivalent form. B = immediate consequence or routine application of known results. C = minor variant or new instance of a known result. D = substantive generalization of a known phenomenon. E = no prior work found (originality candidate). U = undetermined.

| # | Contribution (paper) | Class | Closest prior work | Confidence |
| --- | --- | --- | --- | --- |
| 1 | Twin lemma, vertex case: (Z\_d)^{r−1} factor from r twins | **A/B** | Lorenzini 2008 Prop. 2.3; Faria 1985; Alfaro–Corrales–Valencia 2017 | High |
| 2 | T-F / T-F' block-twin exact sequence | **C** | Levine 2009 Thm 2.4; Berget 2013; Reiner–Tseng 2014/2020; Glass–Merino 2013 | Medium |
| 3 | Theorem 3.4 splitting (Miyata, gcd, localization at p ∤ r) | **B** | Standard extension theory; Levine 2009 Prop. 3.3; Berget 2013 (odd parts agree) | High |
| 4 | Corollary 3.5 | **B** | Follows from #2–#3 | High |
| 5 | Lemma R (product with a chain, A^(w) → A^(tw)) | **B** | Routine block computation; no specific source located | Medium |
| 6 | Theorem O orbit criterion t^k − 1; Mersenne torsion; Zsigmondy | **D** | Levine 2009 Thms 1.2, 3.4, 4.1; Toumpakari 2007 Conj. 10.1 | Medium-high |
| 7 | Proposition P1 (power-of-two mode, eigenvalue k+1) | **A/B** | Lorenzini 2008 Prop. 2.3 applied to an explicit eigenvector | High |
| 8 | Prime-swap automorphisms of D\_n | **C** | OEIS A356831 ( | Aut |
| 9 | Theorem 5.3: every prime divides some g\_m | **E** | None found | Low-medium |
| 10 | Theorem 5.4: eventual divisibility (3 \| g\_m, m ≥ 11) | **E** | None found | Low-medium |
| 11 | Theorem 5.5: rank\_3 ≥ (½+o(1)) n log log n / log n | **E** (method B) | None found for this graph | Low-medium |
| 12 | Function-field / Gaussian-integer generalizations | **C** | Same machinery in a new divisibility lattice | Medium |
| 13 | TwinReduce, vertex-twin pass | **A/B** | Barik–Reddy 2023 Thm 4.7; Nikolopoulos–Palios–Papadopoulos 2014; Chen–Tura 2024 | High |
| 14 | TwinReduce, block pass + exact-sequence output | **C** | No software found doing this; mathematics is #2 | Medium |
| 15 | Cohen–Lenstra comparison, pre-registration discipline | **U** (not a mathematical claim) | Wood's sandpile Cohen–Lenstra work for the law itself | — |

## 3. Detailed findings

### 3.1 Vertex twin lemma (#1) and P1 (#7) — A/B

**Prior work.**

- R. Merris, “Laplacian graph eigenvectors”, Linear Algebra Appl. (1998). Credits Faria (1985) with the fact that e\_u − e\_v is a Laplacian eigenvector whenever u, v are twins.
- D. Lorenzini, “Smith normal form and Laplacians”, J. Combin. Theory Ser. B 98 (2008), Prop. 2.3:
  - part (3): µ linearly independent integral eigenvectors for an integer eigenvalue λ give (Z/λ)^{µ−1} inside the group;
  - part (2): the full µ copies at p-parts with p ∤ n.
- C. A. Alfaro, H. H. Corrales, C. E. Valencia, “Critical ideals of signed graphs with twin vertices”, Adv. Appl. Math. 86 (2017) 99–131, arXiv:1504.06257 (Lemmas 2.4–2.5, Thms 2.7, 3.4, 3.8). Treats twin duplication and replication at the level of critical ideals, which is strictly finer information than the critical group.

**Comparison.** r mutual twins with common diagonal entry d give r−1 independent integral eigenvectors (Faria vectors) for eigenvalue d (or d±1 for adjacent twins). Lorenzini (3) then gives exactly the paper's (Z\_d)^{r−1}. P1 is the same argument with one explicit eigenvector, eigenvalue k+1.

**Uncertainty.** Whether the paper's proof extracts the factor as a direct summand rather than a subgroup. Lorenzini gives containment; Alfaro et al. give the finer statement. Either way, this is not new.

### 3.2 T-F / T-F' block exact sequence (#2) — C

**Prior work.**

- L. Levine, “The sandpile group of a tree”, Eur. J. Combin. 30 (2009) 1026–1035, arXiv:math/0703868. Thm 2.4 relates the sandpile group of a tree to groups of principal subtrees through what the abstract calls “a pair of short exact sequences”.
- A. Berget, “Critical groups of graphs with reflective symmetry”, J. Algebraic Combin., DOI 10.1007/s10801-013-0445-x, arXiv:1208.0632. Main Theorem: for an involutive symmetry, the map K(G₊) ⊕ K(G₋) → K(G) has kernel and cokernel that are both 2-torsion (Prop. 3.4), with an exact sequence and the tree-count factorization (Cor. 1.3).
- V. Reiner, D. Tseng, “Critical groups of covering, voltage and signed graphs”, arXiv:1301.2977. Coverings induce surjections of critical groups, and the kernel is a voltage-graph critical group.
- D. Glass, C. Merino, “Critical groups of graphs with dihedral actions”, arXiv:1304.6011, Thms 1.3, 4.3–4.4, 5.4.
- Uniformly cleft graphs, arXiv:1608.06274: critical-group exact sequence via a compressed Laplacian.

**Comparison.** The paper's sequence 0 → coker(B−W)^{r−1} → coker S → coker Q → 0 decomposes a symmetric configuration into a “difference” part with r−1 copies and a “quotient” part Q. This is the same architecture as Berget (r = 2, kernel/cokernel controlled by the symmetry) and Reiner–Tseng (quotient by an S\_r-type action, with the kernel computed from the difference data). Its specific features:

- r identical blocks permuted by S\_r;
- arbitrary common coupling W between blocks;
- an exact sub-object rather than a subgroup up to 2-torsion.

These make it cleaner than Berget's, but it is proved by an elementary unimodular block elimination.

**Confidence.** Medium. I did not read Reiner–Tseng's full text closely enough to rule out that their regular-cover theorem specializes to T-F when the voltage group is S\_r acting on r sheets. That is the single most likely place for an A-level hit. **U-risk.**

### 3.3 Splitting, Theorem 3.4 (#3) and Corollary 3.5 (#4) — B

- Miyata's criterion is a standard tool and is cited.
- The gcd criterion and localization at p ∤ r follow formally: localizing at p ∤ r makes the averaging idempotent available.
- Berget's result gives the r = 2 analogue implicitly: since the error terms are 2-torsion, odd-order parts agree. That is my inference from his statements, not a theorem he states.
- Levine 2009 Prop. 3.3 proves splitting for regular trees using automorphisms that permute identical branches, which is the same device.
- Levine's Figure 4 also gives a non-split, non-regular example, paralleling the paper's non-split cases.

### 3.4 Theorem O / Mersenne torsion (#6) — D

**Prior work.**

- Levine 2009, Thm 1.2/3.4: for the regular tree with a = d−1, the sandpile group is a direct sum of repunit groups Z\_{1+a+…+a^k}, with multiplicities a^{n−k−2}(a−1), plus one extra cyclic factor.
- Levine 2009, Thm 4.1, proving E. Toumpakari's Conj. 10.1 (“On the sandpile group of regular trees”, Eur. J. Combin. 28 (2007) 822–842, arXiv:math/0403219): Sylow p-ranks are governed by t\_p = ord\_p(a).

**Comparison.** The paper's phenomenon has the same structure:

- recursive product with a 2-chain doubles weights (Lemma R);
- iterating k times yields torsion dividing 2^k − 1, and in general t^k − 1;
- a prime p first appears at k = ord\_p(t), and Zsigmondy supplies primitive prime divisors.

That is precisely the repunit/multiplicative-order timing of Levine and Toumpakari. Their repunit (a^{k+1}−1)/(a−1) is the paper's (t^k−1) up to the factor t−1, which is 1 for t = 2. So the Mersenne numbers in the paper are the a = 2 repunits, i.e. 2^{k+1} − 1, already present in Levine's formula for the binary-branching case (d = 3).

**What is new.** The setting:

- fibred posets and divisibility lattices instead of trees;
- a sufficient-condition criterion for when the phenomenon occurs.

**Confidence.** Medium-high on D. It could drop to C if a referee views poset products with chains as a mild variant of identical-branch trees.

### 3.5 Prime-swap automorphisms (#8) — C

- OEIS A356831 (N. G. Voll, 2022) tabulates |Aut| of exactly this divisibility graph on {1..n}, computed with BLISS, with no structural description.
- That primes q > √n with equal ⌊n/q⌋ are interchangeable is a near-immediate observation. Anyone computing that sequence would likely have seen it.
- Novelty is minimal, but I found no written statement of it.

### 3.6 Divisor-graph arithmetic, Theorems 5.3–5.5 (#9–#11) — E candidates

**Searches.** No paper found on the sandpile or critical group of the divisibility graph on \[n\]. Nearest hits:

- spanning trees of the divisor graph of a single integer n (vertices = divisors of n, e.g. arXiv:1705.04914 on power graphs) — a different object;
- Laplacian spectra of zero-divisor graphs of Z\_n — different.

A web search for the gadget-determinant prefix 1, 5, 21, 176, 642 returned only unrelated OEIS sequences (A218299, A210575, A395023). That is weak negative evidence, since OEIS's own search was not accessible.

**Methods.** Standard:

- 5.3 uses a construction plus a congruence argument;
- 5.4 uses periodicity mod p;
- 5.5 combines the twin lemma (itself A/B) with Mertens/PNT-type counting of the classes r\_m(n).

The object is new as far as I can find; the technique is not. A referee could reasonably call 5.5 a corollary of #1 plus prime counting.

### 3.7 Generalizations (#12) — C

The function-field and Gaussian-integer versions apply the same twin/fibre machinery to other divisibility lattices. No prior found, but they are instances, not new phenomena.

### 3.8 TwinReduce (#13–#14)

**Vertex pass.**

- S. Barik, R. Reddy, “Laplacian spectra of cographs: a twin reduction perspective”, Linear Algebra Appl. 675 (2023) 203–224, Thm 4.7: iterated twin reduction peels off eigenvalues with multiplicity t\_i − 1 and merges classes. This is the spectral version of the same procedure, under the same name.
- S. D. Nikolopoulos, L. Palios, C. Papadopoulos, “Counting spanning trees using modular decomposition”, Theoret. Comput. Sci. (2014), DOI 10.1016/j.tcs.2014.01.012: reduction via modules, linear time for cographs.
- Twin classes are the simplest modules.

**Block pass.** Caller-supplied block fibres are not modules, so the 2014 algorithm does not cover them. I found no software that reduces block twins and returns an exact-sequence certificate. **C**, since the mathematics is #2.

## 4. Correctness issues and misleading claims

This audit did not re-verify proofs line by line. Its job was originality. The issues below concern how the paper presents its claims. Per the challenge, none has been repaired in the frozen package.

1. **Missing citations (serious).** Revision 2.1 cites none of the following:
   - Levine 2009 and Toumpakari 2007;
   - Lorenzini 2008 Prop. 2.3;
   - Faria / Merris;
   - Berget 2013, Reiner–Tseng, Glass–Merino;
   - Alfaro–Corrales–Valencia 2017;
   - Barik–Reddy 2023 and Nikolopoulos–Palios–Papadopoulos 2014.

   A referee who knows the sandpile literature would find the Levine omission most damaging, because Theorem O's headline phenomenon is visible in Levine's main theorem.
2. **Overstated novelty of T-F.** The paper frames T-F as the central new structural tool. It is better described as a clean S\_r-symmetric instance of the known quotient/difference exact-sequence pattern (Berget; Reiner–Tseng; Levine).
3. **“Mersenne” framing.** Presenting Mersenne numbers as an emergent surprise of the divisor graph is misleading. They are the a = 2 case of known repunit torsion, and the multiplicative-order timing is Toumpakari–Levine.
4. **Name collision.** “TwinReduce” / “twin reduction” is already the term Barik–Reddy (2023) use for the vertex procedure. The paper should either rename the tool or acknowledge them.
5. **P1 presented as a proposition with its own proof.** It is a one-line application of Lorenzini Prop. 2.3 and should be stated as such.
6. **Previously recorded, still valid.** The pre-declared C\* criterion was too lenient at p = 19. This is already disclosed in the package, so it is not a new finding.
7. **No mathematical error found** in the statements I compared against prior work: Lorenzini, Levine and Berget are all consistent with the paper's results where they overlap. This is a consistency check, not a proof audit.

## 5. Final verdict

**Strongest evidence against originality.** Levine, “The sandpile group of a tree” (2009). In one paper it contains:

- exact sequences from identical sub-branches;
- splitting via automorphisms permuting identical branches;
- non-split counterexamples;
- repunit torsion 1+a+…+a^k with first appearance timed by ord\_p(a).

That covers the architecture of T-F, Theorem 3.4 and Theorem O at once. Second strongest: Lorenzini Prop. 2.3 together with Faria vectors, which dispose of the twin lemma and P1.

**Weakest contribution.** The vertex twin lemma (#1) and P1 (#7), both class A/B.

**Strongest surviving candidates.**

- Theorems 5.3–5.5 on gadget determinants g\_m and 3-rank growth for the divisibility graph on \[n\]. Class E, but resting on a negative search with key databases inaccessible.
- T-F in its exact S\_r / common-coupling form (C), pending a close read of Reiner–Tseng.

**Academic value after removals.** A short, honest note: “Critical groups of divisibility graphs”. It would:

- apply known twin and symmetry machinery, properly credited, to a natural number-theoretic graph;
- contribute the divisibility and growth theorems for g\_m and rank\_3;
- include the poset-product extension of the Levine–Toumpakari repunit phenomenon as a section, framed as a generalization.

That is publishable-level content in scope, not a new tool. Its value depends on a MathSciNet/zbMATH check confirming that the divisor-graph sandpile group is unstudied.

**Software value.** divjac is useful as a reproducible research artifact:

- FLINT-backed invariants;
- tested twin and block reduction;
- splitting reports.

The vertex-reduction idea is not new. The block-twin pass with exact-sequence certificate is the only part I could not find elsewhere. Modest standalone value; real value as the paper's verification layer.

**Remove.**

- Any claim or implication that T-F, the twin lemma, P1, or Mersenne/ord\_p timing is new.
- “TwinReduce” as a novel algorithm name.

**Revise.**

- Restate #1 and P1 as consequences of Lorenzini Prop. 2.3.
- Present T-F as an S\_r instance of the Berget / Reiner–Tseng / Levine pattern.
- Recast Theorem O as extending Levine–Toumpakari repunit torsion to fibred posets.
- Add all missing citations (§4.1).

**Retain.**

- Theorems 5.3–5.5.
- The divisor-graph computations and pre-registered validation record.
- The block-twin software pass.
- The splitting analysis, as worked examples.

**Before any submission.**

- Read Reiner–Tseng Thm 1.1 and its regular-cover section against T-F.
- Run an OEIS lookup for τ(D\_n) and g\_m from a browser that can reach the OEIS search page.
- Check MathSciNet for “divisor graph” / “divisibility graph” together with “critical group” or “sandpile”.

## 6. Search ledger

The queries before this session's context reset are recorded by topic. Exact query strings from that portion were not retained. All sources listed were actually opened (abstract or full text, as noted), unless marked otherwise.

| Topic / query | Source examined | Access | Outcome |
| --- | --- | --- | --- |
| Twin vertices, critical group / critical ideals | Alfaro–Corrales–Valencia, arXiv:1504.06257 | Full text | Prior art for #1 (finer, ideal-level) |
| Smith normal form, Laplacian eigenvalue multiplicity | Lorenzini, JCTB 2008 | Full text | Prop. 2.3 covers #1, #7 |
| Faria vectors, Laplacian eigenvectors of twins | Merris, LAA 1998 | Secondary description | Classical spectral twin fact |
| “twin reduction” Laplacian | Barik–Reddy, LAA 675 (2023) | Abstract + theorem statement | Prior art for #13; name collision |
| Spanning trees, modular decomposition | Nikolopoulos–Palios–Papadopoulos, TCS 2014 | Abstract | Prior art for #13 |
| Cograph Laplacian algorithm | Chen–Tura, arXiv:2306.10570 | Abstract | Related algorithmic work |
| Sandpile group of tree, exact sequence | Levine, arXiv:math/0703868 | Full text | Strongest prior art (#2, #3, #6) |
| Sandpile group regular trees | Toumpakari, arXiv:math/0403219 | Abstract + Conj. 10.1 | ord\_p timing conjecture (#6) |
| Critical group reflective symmetry | Berget, arXiv:1208.0632v3 | Abstract + PDF summary | Exact sequence, 2-torsion error (#2, #3) |
| Critical groups covering / voltage graphs | Reiner–Tseng, arXiv:1301.2977 | Abstract + intro only | Possible A-level overlap with #2; **not fully read** |
| Critical groups dihedral actions | Glass–Merino, arXiv:1304.6011 | PDF summary | Quotient exact sequences (#2) |
| Critical group compressed Laplacian, cleft graphs | arXiv:1608.06274 | Abstract | Related exact sequence (#2) |
| Critical groups via S\_n representation theory | Ducey–Sin-type work, arXiv:1707.09115 | Abstract | Background only |
| Symmetry methods spanning trees | Brown–Mallion–Pollak–Roth, DAM 67 (1996) | Citation only | Background |
| Spanning trees, involution / rotational symmetry | Ciucu–Yan–Zhang JCTA 2005; Yan–Zhang JCTA 2009, 2011 | Citations via Glass–Merino | Not opened |
| Automorphism group of divisibility graph on \[n\] | OEIS A356831 | Entry page | Prior art for #8 (count only) |
| “divisor graph” / “divisibility graph” sandpile, critical group, spanning trees | Web search; arXiv:1705.04914 (different object) | Search results | Nothing on D\_n critical group |
| “1, 5, 21, 176, 642” | Web search → OEIS A218299, A210575, A395023 etc. | List pages | No match for g\_m |
| Comparability graph Laplacian, product poset | Web search; arXiv:1502.04207 | Search results | Nothing relevant to Lemma R |

**Inaccessible or not attempted.**

- OEIS search interface (robots-disallowed), so τ(D\_n) and g\_m were not looked up directly.
- MathSciNet and zbMATH (no access).
- Full text of Reiner–Tseng and of Ciucu–Yan–Zhang / Yan–Zhang.
- MathOverflow was not searched.

No reference above was cited without being opened, except those explicitly marked as citations only.

## 7. Addendum after reciprocal review (Luma's findings, 2026-12-06)

Sections 1–6 are left as originally written so the record shows what I got wrong. Corrections go here.

**Conceded errors in my audit.**

1. **Lorenzini multiplicity (§3.1, #1).** Luma is right.
   - The r−1 Faria vectors give µ = r−1, so Prop. 2.3(3) guarantees only (Z/λ)^{r−2}, not r−1.
   - Prop. 2.3(2) gives all r−1 copies only at primes p ∤ |V|.
   - The paper's full (r−1) bound needs an extra step: elementary (row/column elimination), but not supplied by Lorenzini.
   - K\_{2,n} shows the extra copy sits inside Z\_{mn}, so it is a rank statement, not a direct-summand statement.
   - \#1 moves from A/B to **B** (known technique, statement slightly stronger than the cited result). Whether Alfaro–Corrales–Valencia already give r−1 is unverified.
2. **P1 (#7).** Also conceded.
   - With a single eigenvector, Lorenzini (3) gives nothing; P1's content is the arithmetic identification of the eigenvector and eigenvalue k+1 in D\_n.
   - Moves from A/B to **C** (known method, new specific fact).
3. **Reiner–Tseng is cited.** It is \\bibitem{ReinerTseng} in Rev 2.1 (Discrete Math. 318, 2014). My §4.1 listing it as missing was wrong; the other omissions stand.
   - Note: Rev 2.1 also cites Merzel–Mináč–Nguyen–Tân, “On divisibility relation graphs” (arXiv:2507.06873), which my audit did not examine.
4. **Label inconsistency.** My scale mixed “prior art exists” with “how significant”.
   - By my own definitions, Lemma R (#5) has no located source and should read **E (low significance)**, not B.
   - Prime-swap (#8) likewise: **E (near-immediate)**, with A356831 as context.
   - Luma's point stands: elementary proof is not evidence of prior existence.
5. **Software defect (missed).** Verified reproduction, not modifying the package:
   - `twin_reduce` with `families=[[[0,1],[0,1]]]` (the same block listed twice) passes all checks and returns a wrong certificate. On a 6×6 test matrix with true det 576, the output gives 8 × 95 = 760; the valid family \[\[0,1\],\[2,3\]\] gives 8 × 72 = 576.
   - Cause: `_block_reduce` never checks that blocks are pairwise disjoint.
   - My §4.7 “no mathematical error found” was about stated theorems; it was silent on software, and should have said so.

**Held positions.**

- T-F stays **C** pending the Reiner–Tseng read. The paper cites RT, so the question is whether RT already contains T-F, not whether RT was ignored.
- Theorem O stays **D**: Levine's d = 3 formula contains the 2^{k+1}−1 torsion.
- Theorems 5.3–5.5 stay **E**, now with independent convergence from Luma.

**Luma's new leads, status.**

- **McNew** (Eur. J. Combin. 92 (2021); arXiv:1808.04923). Real. A local-statistics theorem for components of D\[a,n\] up to linear scaling. Relevant as a tool for counting fibre classes behind Thm 5.5; not prior art on critical groups.
- **Barrett–Francis–Webb equitable decompositions (2017) and sequels (2019, 2024).** Not yet opened by me. These are spectral, so the likely class for T-F's spectral shadow is like Barik–Reddy, not the integer cokernel.
- **Wagner, critical group of a directed graph (2000).** Not yet opened; relevant to the non-symmetric T-F' form.
- **Eriksson, “Integral Twin-Module Contraction” (Dec 3 2026, AIRR.SCIENCE).** Two searches found no trace. Status **unverified**: neither accepted nor dismissed. If it exists, it predates the Rev 2 freeze (2026-12-06), so it counts as prior or concurrent art and must be read before submission.

## 8. Eriksson (AIRR ARR-2026-3W4QWH1Q2R8QKV62) vs. Theorems 3.2–3.4

**Source.** L. Eriksson, “Universal Integral Smith Normal Forms under Twin-Module Contraction…”. Dated 2026-12-03, AIRR v1 posted 2026-12-04. AI-screened, not peer reviewed. HTML and PDF read; Theorem 2.1, eqs. (3)–(5) and the proof matrices examined.

**Setting.** G = H\[(m\_i, ε\_i)\]: each vertex of a quotient graph H is replaced by a homogeneous module of m\_i vertices, either a clique (ε\_i = 1) or an independent set (ε\_i = 0). Theorem 2.1 makes three claims:

- **(3)** An integral similarity P⁻¹L(G)P = ⊕ β\_i I\_{m\_i−2} ⊕ C\_{k+s}, with β\_i = c\_i + ε\_i m\_i.
- **(4)** Over Z\_(p), p ∤ ∏β\_i: L(G) \~ units ⊕ L^wt(H; m).
- **(5)** A spanning-tree formula.

**Independent numerical check.** I built random blow-ups: H on 2–4 vertices, m\_i ≤ 4, mixed ε. Over 300 cases, (3) as an SNF identity and (5) as τ = (1/m\_1)∏β\_i^{m\_i−1} det L^wt\_red held with **0 failures**. The m\_i−2 vs m\_i−1 exponents in (3)/(4) are consistent: the extra copy is the D\_β block of the core.

### 8.1 Same unimodular move

Eriksson's first matrix B₁^(i) has top row (1, −1ᵀ) over (0, I), and inverse rows that sum the module. That is exactly our substitution y₁ = z − Σw\_i, y\_i = w\_i, together with replacing the F₁ rows by the sum of all twin rows. Both are similarities P⁻¹SP. Eriksson then applies a second matrix L₂^(i), subtracting twin row 2 from rows 3..m\_i. Our proof stops before that step.

### 8.2 Dictionary

A vertex module is our case a = 1, with:

- B = c\_i + ε\_i(m\_i−1);
- W = −ε\_i;
- B − W = β\_i;
- B + (r−1)W = c\_i.

Iterating Thm 3.3 over all modules produces Q = diag(c) − D\_m A(H) = L^wt(H; m), up to the choice of sink. So our sequence specializes to 0 → ⊕(Z/β\_i)^{m\_i−1} → K(G) → coker(L^wt)\_red → 0.

### 8.3 Where our theorems are more general

- Arbitrary blocks (a > 1), not just single-vertex twins.
- Arbitrary inter-twin coupling W, not just 0 / −1.
- Arbitrary integer A, E, F, B; symmetry not used; not tied to Laplacians.
- An explicit exact sequence identifying sub and quotient. Eriksson states no extension over Z.
- Splitting theory (Thm 3.4): the Miyata criterion, the gcd criterion, and localization at p ∤ r. Eriksson's localization is at p ∤ ∏β\_i, a different and complementary condition.

### 8.4 Mathematically equivalent claims (for vertex modules)

- Eriksson (4) ⇔ our Thm 3.3 at p ∤ det(B−W) = β\_i. When Sub has trivial p-part, the exact sequence gives coker S\_(p) ≅ coker Q\_(p).
- Eriksson (5) ⇔ our det S = ±det(B−W)^{r−1} det Q, iterated. The 1/m₁ factor is the sink normalization.

### 8.5 What Eriksson's compression adds that ours does not

Eq. (3) is an **unconditional integral splitting** of m\_i−2 of the m\_i−1 copies of Z/β\_i. Only one copy per module remains entangled with the quotient. Our Thm 3.3 asserts only an extension of all r−1 copies, and Thm 3.4 does not say that at most one copy fails to split.

**The compression generalizes to our block setting** (my derivation plus numerical check, not in either paper):

- Subtracting twin row 2 from twin rows i ≥ 3 gives rows (B−W)(w\_i − w\_2).
- Substituting w\_i' = w\_i − w\_2 decouples them.
- Hence coker S ≅ coker(B−W)^{r−2} ⊕ coker K, where K is the (|C|+2a)-square core \[\[A, E, 0\], \[rF, B+(r−1)W, 0\], \[F, W, B−W\]\].
- K itself sits in 0 → coker(B−W) → coker K → coker Q → 0.

**Check.** 400 random non-symmetric integer instances (|C| ≤ 3, a ≤ 3, r ≤ 5): **0 failures**. In 155 of the 400, the naive full split coker(B−W)^{r−1} ⊕ coker Q is wrong. So the r−2 compression is genuinely sharper than “extension of r−1 copies”.

**Consequence for the paper.** Non-splitting for each family is confined to a single copy of coker(B−W). This bears on Corollary 3.5 and on the empirical claim that non-splitting is common.

### 8.6 Verdict

- **Generalization.** Yes. Theorems 3.2–3.3 generalize Theorem 2.1's coarse content (exact-sequence data, determinant formula (5), p-local statement (4)) from homogeneous vertex modules to arbitrary block twins with coupling, and add splitting theory.
- **Equivalence.** (4) and (5) are equivalent to our statements restricted to vertex modules.
- **Strictly more information in Eriksson.** (3), the integral r−2 compression, and its closed-form SNF applications (tree blow-ups, split graphs, windmills). These are outside our scope.
- **Status.** This is concurrent work. It was posted two days before the Rev 2 freeze. The package carries no earlier timestamp for T-F (the archive dates are all 2026-12-06), so I cannot establish priority either way.
- **Effect on classification.** T-F stays **C** for originality. The block/coupled generalization and splitting analysis are not in Eriksson, but the vertex case and the shared basis change now have a dated parallel.
- **Recommended revision** (recorded, not applied to the frozen package):
  - cite Eriksson;
  - add the block r−2 compression as a new result, credited as generalizing Eriksson (3);
  - restate Cor. 3.5 as “at most one non-split copy per family”.
- **Bibliographic note.** Eriksson cites Alfaro–Corrales–Valencia and Lorenzini 2008 but not Levine, Berget or Reiner–Tseng. He shares Christianson–Reiner and Merris 1994 with our reference list.

## 9. Follow-up investigation (2026-12-06, evening)

### 9.1 Reiner–Tseng, read in full (about 82% of the text; the rest is examples and references)

Their Thm 1.1 covers *regular coverings* G̃ → G with group H. It gives 0 → K(G\_β) → K(G̃) → K(G) → 0, which splits on p-parts for p ∤ |H|. The kernel is a voltage-graph critical group over Z̄H = ZH/Zc.

This does **not** contain T-F:

- A twin blow-up copies the blocks F\_i but not the core C, so the fibres have different sizes. It is not a covering.
- Their surjection and kernel results need constant fibre size.
- Their Remark 3.5 only anticipates extensions to Berman bundles and harmonic morphisms.

The relationship is analogy, not containment: their p ∤ |H| splitting is the covering counterpart of our Thm 3.4(c), p ∤ r. **T-F remains C on this front.**

### 9.2 Equitable decompositions: spectral prior art for T-F's determinant

Barrett–Francis–Webb, *Equitable decompositions of graphs with symmetries*, LAA 513 (2017) 409–434 (arXiv:1510.04366), Thm 4.4, basic automorphism of order k with fixed set T\_f:

- σ(M) = σ(\[\[F, kH\], \[L, B₀\]\]) ∪ σ(B₁) ∪ … ∪ σ(B\_{k−1}), where B\_j = Σ\_m ω^{jm} M\_m.
- The similarity matrix is complex (built from roots of unity), not integral.
- Specializing to a cyclic shift of our r twin blocks:
  - B\_j = B − W for j ≠ 0;
  - the top block is \[\[A, rE\], \[F, B+(r−1)W\]\], the matrix in our proof of Thm 3.4(c). It is similar to our Q over Q (rescaling by r), so it has the same determinant and spectrum, but it is not integrally equivalent to Q in general.

So **our identity det S = ±det(B−W)^{r−1} det Q, and the spectral splitting, follow from BFW 2017.** Sequels: Francis–Smith–Sorensen–Webb (arXiv:1702.00796); *General equitable decompositions* (arXiv:1809.07186); Drapeau–Henderson–Seely–Smith–Webb, *Complete equitable decompositions*, LAA 701 (2024) 112–137, DOI 10.1016/j.laa.2024.08.008. None treats integer equivalence, Smith normal form or critical groups. Luma's flag was correct.

### 9.3 Wagner 2000: the quotient half of T-F, in dual form

D. G. Wagner, *The critical group of a directed graph* (arXiv:math/0010241), Thm 6.1:

- **Setting:** G strongly connected, π an equitable partition.
- **Claim:** ρ(x) = Px induces an injection K\*(G/π) ↪ K\*(G).
- **Cokernel:** not described.
- **Example 6.3:** the image need not be a direct summand (C₉ over C₃).

A twin family gives an equitable partition: core singletons, plus one class per block position. Its quotient Laplacian is our Q, up to transpose. Dualizing our sequence (finite groups) gives 0 → coker Q^∨ → coker S^∨ → coker(B−W)^{(r−1)∨} → 0.

So the *existence* of the quotient piece (and its possible non-splitting) is Wagner's, for directed graph Laplacians. **What T-F adds:**

- identification of the complementary piece as coker(B−W)^{r−1};
- validity for arbitrary integer matrices (no strong connectivity, no Laplacian structure);
- the splitting criteria of Thm 3.4;
- now, the r−2 compression (§8.5).

### 9.4 Merzel–Mináč–Nguyen–Tân (arXiv:2507.06873)

Their D\_n is the divisor graph *on the divisors of n*, not on {1..n}. They study clique and independence numbers, planarity, and spectra (numerically). No overlap with our critical-group results. Note that Rev 2.1 cites it, but it is a different object from our D\_n, which the paper should make explicit.

### 9.5 Revised status of T-F (Thms 3.2–3.3)

T-F is now covered piece by piece:

- determinant and spectral content: **A** (BFW 2017);
- quotient embedding: **A in dual form for graphs** (Wagner 2000);
- vertex case with compression: concurrent (Eriksson 2026).

The remaining original core is the **integral identification of the kernel for block twins with common coupling, in arbitrary integer matrices, with splitting theory and the r−2 compression.** Overall class stays **C**, but narrower than in §2. Revision 3 should present T-F as *"the integral (cokernel) refinement of the Barrett–Francis–Webb equitable decomposition for twin symmetries, completing Wagner's quotient embedding"*.

### 9.6 Still open; needs human access

- **OEIS search** (blocked for our tools). Query the spanning-tree counts τ(D\_n), n = 2..17: 1, 1, 3, 3, 21, 21, 104, 272, 1672, 1672, 21609, 21609, 125190, 642250, 4269125, 4269125. Also query g\_m: 1, 5, 21, 176, 642, 8615, 29613, 330537.
- **MathSciNet / zbMATH.** Search "divisor graph" or "divisibility graph" together with "critical group", "sandpile", "spanning trees" or "Smith normal form".
- **Eriksson contact** (optional, the user's call).

### 9.7 OEIS result (run by Randy Grosswiler, 2026-12-06 17:08 ET; screenshots on file)

- **Spanning-tree counts.** Query seq:1,1,3,3,21,21,104,272,1672,1672,21609,21609,125190,642250 → *"Sorry, but the terms do not match anything in the table."*
- **Gadget determinants.** Query seq:1,5,21,176,642,8615,29613,330537 → same no-match message.

Neither τ(D\_n) nor g\_m is in the OEIS. This strengthens the E rating of Theorems 5.3–5.5. It is still not proof of novelty, since studies of a graph's critical group often never deposit their sequences.

**zbMATH Open.** It is free, but my tools get client errors from both the site and the API, so this check falls to a human browser. MathSciNet is unavailable.

### 9.8 zbMATH Open result and closure (Randy Grosswiler with Luma, 2026-12-06 \~17:15 ET)

- **Target searches.** All the combined “divisor graph” / “divisibility graph” × sandpile / critical group / Smith normal form / Laplacian / spanning trees queries returned **no results**.
- **Positive controls.** “The sandpile group of a tree” returned 34 results, and “divisor graph” returned 1994 results. So the search syntax works, and the empty target results are genuine negatives.
- **MathSciNet.** Subscription only; not checked. This is recorded as a known limitation.

**Investigation closed.** OEIS, zbMATH Open and the web literature give no prior work on the critical group of the divisibility graph on {1..n}, on τ(D\_n), or on g\_m. Theorems 5.3–5.5 keep class **E**, with confidence raised from low-medium to medium. The residual risks are:

- MathSciNet-only items;
- unpublished or non-indexed work;
- results stated for a more general class that contains D\_n without naming it.

Next step: Revision 3, followed by human mathematical review.

### 9.9 Revision 3 draft (2026-12-06)

File: `review_candidate_rev3_draft.zip`, sha256 04e5c683…, 10 pp. It implements §5's remove/revise/retain list as amended by §§7–9:

- COPE byline, with a separate AI-contributions section;
- prior-work section;
- Theorem 3.4 (compression), credited to Eriksson for the vertex case;
- sharpened Corollary 3.5;
- P1 recast as the r = 2 case of Thm 3.3;
- Theorem O framed as an extension of Levine–Toumpakari;
- the TwinReduce naming credited to Barik–Reddy;
- KI-1 fixed, 27 tests;
- orphan references cited or removed.

Revision 2.1 was verified unchanged against its manifest. **Remaining gate:** human proof check.

### 9.10 Lean 4 formalization (2026-12-06)

`TwinFactorization_lean.zip` was checked against Mathlib commit e47bb543… (Lean v4.37.0-rc2). It contains no `sorry`, and its axioms are propext, Classical.choice and Quot.sound only.

**Verified** for arbitrary integer A, E, F, B, W and r = n+2 twin blocks:

- the unimodular change of basis;
- the reduced form (the proof of Thms 3.2–3.3);
- compression (Thm 3.4), K ⊕ (I\_{r−2} ⊗ (B−W));
- the determinant formula, det S = det(B−W)^{r−1} det Q.

**Not yet formalized:**

- the cokernel and exact-sequence layer;
- Thm 3.6;
- Sections 4–6.

### 9.11 Lean, group level (2026-12-06, evening)

The cokernel layer is now formalized. With coker M := ℤ^m / Mℤ^m:

- similar or reindexed matrices have isomorphic cokernels;
- block-diagonal matrices have product cokernels;
- coker(I ⊗ D) ≅ coker(D)^k;
- lower-triangular block matrices give 0 → coker Y → coker L → coker Q → 0.

Combined with §9.10, these give machine-checked group statements of Rev 3 Theorems 3.2–3.4:

- coker S ≅ coker K × coker(B−W)^{r−2};
- exactness of 0 → coker(B−W)^{r−1} → coker S → coker Q → 0 whenever det Q ≠ 0.

The file has 515 lines and no `sorry`; its axioms are the standard three. The Rev 3 draft gains Remark 3.6 (formal verification), which renumbers splitting to Theorem 3.7. The human-review list now asks for proof checks of Thms 3.7, 4.2 and 5.2–5.5, plus a statement match for the Lean file. Package sha256 18aaa737…

### 9.12 Lean, divisor graph (2026-12-06, evening)

The divisor graph is now formalized (808 lines, no `sorry`, standard axioms):

- the degree formula deg(k)+2 = d(k)+⌊n/k⌋;
- the reduced Laplacian M\_n and its nonsingularity, via Gershgorin;
- Lemma 4.1: the fibre blocks equal G\_m and distinct fibres are uncoupled;
- the outside-coupling rule (x adjacent to jq iff x | j);
- an abstract twin-detection theorem;
- `forced_subgroup`: coker(G\_m)^{r−1} ↪ K(D\_n) for any class of r ≥ 2 primes q > √n with equal ⌊n/q⌋.

This is the first machine-checked statement among the results classed E.

**Not yet formalized:** the simultaneous decomposition over all classes, the automorphism claim, Thm 3.7, and Sections 5–6.

The Rev 3 draft remark and review list are updated. Package sha256 bbce89c1…

### 9.13 Lean, final round for Rev 3 (2026-12-06, evening)

**Added** (1242 lines across two files, no `sorry`, standard axioms):

- **Thm 3.7(c).** Over any commutative ring where r is a unit, coker S ≅ coker Q × coker(B−W)^{r−1}. A separate lemma shows that r is a unit in ℤ\_(p) for every p ∤ r.
- **twin\_det\_dvd.** The twin hypotheses force det(B)^{r−1} | det M.
- **three\_dvd\_gm.** Two distinct primes in (m/2, m\] force 3 | g\_m. This is Thm 5.4 at p = 3, conditional on Ramanujan's R₂ = 11, which is cited.

**Deliberately left to the human reviewer:**

- Thm 3.7(a),(b);
- the multi-class direct sum in Thm 4.2;
- Thm 5.3 (needs the PNT);
- general-p Thm 5.4;
- Thm 5.5 (needs Huxley);
- Ramanujan's theorem.

**Check method.** Each file was checked with `lake env lean` against the pinned Mathlib. A fresh `lake build` of the packaged project was not run here, and is a good independent check for Luma. The paper's remark and review list were updated. Package sha256 f81f796b… Rev 2.1 was re-verified unchanged.
