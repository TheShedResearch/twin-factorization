# Sandpile Groups of the Divisor Graph — Full Investigation Record

Dec 6, 2026 · @Randy Grosswiler

The conjecture selected in phase 4 is **false as frozen**. The investigation produced four proved theorems and one proposition about the sandpile group of the divisor graph, plus evidence that 'remove the forced part, the rest is random' holds only once the forced part is understood far more completely than the frozen conjecture assumed.

| Claim | Status | Section |
| --- | --- | --- |
| Theorem 1: prime-swap automorphisms force rank\_p K(D\_n) ≥ σ\_p(n) | **Proved**; 0 violations in 924 fresh checks | 3 |
| Theorem 2: every prime divides some g\_m, so every p-rank → ∞ | **Proved** (nested twin hierarchy, weights 2^k − 1) | 4 |
| Theorem 3: for every p, p | g\_m for *all* large m (3 | g\_m for all m ≥ 11) |
| Theorem 4: rank\_3 K(D\_n) ≥ (1/2 + o(1))·n log log n / log n | **Proved** (uses PNT in short intervals) | 4 |
| Proposition P1: power-of-2 closed twins force δ\_p ≥ 1 when p divides k + 1 | **Proved**; every pre-registered prediction confirmed | 4, 5 |
| Conjecture C1: δ\_p follows the Wood law for p ≥ 7 (natural density) | **False**: disproved by P1, and fails its pre-declared criterion at p = 7 and 11 | 5 |
| Conjecture C2: δ\_p tight for p = 2, 3, 5 | **False at p = 3** (δ\_3 reaches 26) | 5 |
| H1: Wood law in log-density after all local modes are removed | Open; consistent at p = 2 (after P1) and p ≥ 13 | 5, 6 |
| H2: forced p-rank ≳ n (log log n)^{e−1} / log n, e = ord\_p(2) | Proved for e = 2; open otherwise | 4, 8 |
| H3: the principle transfers to other prime-relabeling-invariant graphs | Supported (coprime graph); fails for threshold-type graphs | 7 |
| H4: top-vertex Mersenne modes | Explains p = 7; does not explain p = 3 | 5, 8 |

The main surprise is arithmetic: the forced part of the divisor graph's Jacobian is organized by Mersenne numbers 2^k − 1. A nesting level k twin carries weight 2^k − 1, so prime p first appears at depth ord\_p(2). The idea of removing an explicit part before randomizing has a classical precedent in Gerth's correction to Cohen–Lenstra via genus theory, so the novelty lies in the setting and the Mersenne structure, not in the principle.

**Part II (sections 11–15)** shows the Mersenne structure is general. One identity, Lemma R, says a chain factor of length t multiplies a diagonal weight by t, so forced torsion follows the orbit t^k − 1 (Theorem O). The bound held in ℤ, F\_2\[x\], F\_3\[x\], ℤ\[i\] and constructed t = 3 posets. Two bold Part II predictions failed: surplus primes in F\_3\[x\] come from exact low- and mid-degree symmetry, which points to broken symmetry as the explanation of Part I's p = 3 residual (H6). The tool is a modest bridge between critical groups and Zsigmondy-type arithmetic dynamics, not a new theory.

**Part III (sections 16–18)** upgrades the rank bound to a theorem about groups (T-F): K(D\_n) contains ⊕ coker(G\_m)^{r\_m−1} as a subgroup, and τ(D\_n) = ∏ g\_m^{r\_m−1} × det Q\_n exactly. T-F predicted the exact multiplicities of 8- and 15-digit primes in polynomial divisor graphs. The residual Jacobian R\_n = coker Q\_n has huge prime factors and follows the Wood law for 13 ≤ p ≤ 31 out of sample; the refined conjecture C\* fails at p = 7.

**Part IV (sections 19–21)**, prompted by Luma's critique:

- T-F is an extension that can fail to split (n = 54).
- The 'randomness' evidence cannot distinguish Cohen–Lenstra from a trivial 1/p model, and C\* is rejected at p = 19.
- TwinReduce gives 9–12× (arithmetic graphs) to 640× (threshold-type graphs) speedups for exact spanning-tree counts over FLINT, but is slower on twin-free graphs.

Verdict: pursue the structural theory; stop the randomness claim in its current form; the tool is niche.

## 1. Frozen conjecture and definitions

Conjecture C was frozen on 2026-12-06 at 17:12 UTC, before any validation computation. SHA-256 of the frozen file `FROZEN_CONJECTURE.md`: `eb076e5f0d23993d4df69db3d2e6c4c044ef42e7ef51ed791cee7224169ded84`. Data seen before freezing: composite n ≤ 620 for p ∈ {2, 3, 5, 7}; 100 ≤ n ≤ 620 for p ∈ {11, 13}.

### Definitions

- **D\_n**: simple graph on {1, …, n}, with edge i–j iff i < j and i | j.
- **K(D\_n)**: sandpile (critical) group = coker M\_n, where M\_n is L(D\_n) with the row and column of vertex 1 deleted. Equivalently M\_n = L(H\_n) + I, where H\_n is D\_n restricted to {2, …, n}.
- **rank\_p K** = dim K/pK = corank of M\_n over F\_p.
- **d(j)** = number of divisors of j. **G\_m** = L(D\_m) + diag(d(1), …, d(m)), an m × m integer matrix; **g\_m** = det G\_m.
- **E\_m**: rows 2..m, columns 1..m; E\_m\[d, j\] = −1 if d | j (d ≥ 2), else 0.
- **K\_m(p)** = ker(G\_m mod p); **Λ\_m(p)** = E\_m K\_m(p), a subspace of F\_p^{2..m}.
- **r\_m(n)** = #{primes q > √n : ⌊n/q⌋ = m}.
- **σ\_p(n)** = Σ\_m r\_m(n) · dim K\_m(p) − dim(Σ\_{m : r\_m(n) > 0} Λ\_m(p)).
- **δ\_p(n)** = rank\_p K(D\_n) − σ\_p(n). Theorem 1 gives δ\_p(n) ≥ 0.
- **W\_p(r)** = ∏*{k≥0}(1 − p^{−(2k+1)}) · p^{−r(r+1)/2} / ∏*{i=1}^{r}(1 − p^{−i}), the Clancy–Leake–Payne / Wood law.

### Conjecture C (frozen)

- **(C1)** For every prime p ≥ 7 and every r ≥ 0: #{n ≤ X : δ\_p(n) = r} / X → W\_p(r) as X → ∞.
- **(C2)** For p ∈ {2, 3, 5}: δ\_p(n) is tight (bounded in probability), but its limiting law is not W\_p.

### Pre-registered predictions for validation

The validation uses n ∈ \[1000, 2600\] and primes 7–31.

- Frequencies of δ\_p (r = 0 / r = 1 / r = 2) should be near W\_p: W\_7 = .855/.142/.003, W\_11 = .908/.091/.001, W\_13 = .923/.077, W\_17 ≈ .941/.059, W\_19 ≈ .947/.053, W\_23 ≈ .956/.043, W\_29 ≈ .965/.034, W\_31 ≈ .968/.032.
- **Declared failure criterion for C1:** for some p ≥ 7, either P(δ\_p ≥ 2) exceeds 5× its W\_p value with at least 3 occurrences, or P(δ\_p = 0) is off from W\_p(0) by more than 0.10.
- δ\_p is never negative; a negative value would mean Theorem 1 or the code is wrong.

Any change to the conjecture after this point is recorded as a separate hypothesis (H1, H2, …), never as an edit to C.

## 2. Exploration history and all candidates

The investigation started from one question: does a graph built purely from divisibility have a "random" Jacobian, in the Cohen–Lenstra / Wood sense? Five candidates were generated; four were discarded or falsified, and the fifth became Conjecture C.

### Phase 1: direction

The direction chosen was graphs on {1, …, n} defined by divisibility or coprimality, treated as chip-firing networks. The literature on the divisor graph covers longest paths, primitive sets and cliques; no work on its sandpile group was found (see References). Exact Smith normal forms and spanning-tree counts were computed for n ≤ 24 (`exp1.py`).

### Phase 2: candidates

| # | Candidate | Outcome | Reason |
| --- | --- | --- | --- |
| C1 | Prime-power torsion in the sandpile group of the coprime graph (e.g. 19⁴ at n = 19) | Discarded | Follows from standard Laplacian theory: 1 and every prime in (n/2, n\] are universal vertices, so n is a Laplacian eigenvalue with multiplicity π(n) − π(n/2) + 1. |
| C2 | Signature of the 0/1 coprimality matrix equals the Mertens function M(n) | Discarded (true but not new) | C = Z·diag(μ)·Zᵀ with Z of full column rank, so Sylvester's law gives inertia = sign counts of μ. Immediate from known gcd-matrix factorizations; Zagier already studied this matrix's spectrum. |
| C3 | K(D\_n) follows the Wood / Clancy–Leake–Payne law for random graphs | **Falsified** | p-ranks grow without bound: at n = 600 the ranks for p = 2, 3, 5, 7 are 12, 29, 17, 11, against a predicted typical value of 0 or 1. |
| C4 | Spanning-tree entropy: log τ(D\_n) vs Σ log deg | Deprioritized | Low expected significance; not tested. |
| C5 | After removing forced symmetry modes, the residual follows the Wood law | **Selected** as Conjecture C | See sections 1, 3 and 5. |

### How C3's failure led to C5

For composite n ≤ 620, the p-rank frequencies were nowhere near the random-graph prediction. For p = 3, r ≤ 3 never occurred once n > 310 (`exp2.py`, `analyze.py`). The mod-5 kernel vectors at n = 300 were all of one shape: a pair of 'gadgets' {q, 2q} and {q', 2q'} for primes q, q' in (n/3, n/2\], each hanging off vertex 2 (`kern.py`). That led to the prime-swap automorphism (Theorem 1).

Three successive versions of the bound were tested on pre-freeze data:

1. A large-vertex bound (rows of k > n/2 with p | d(k) − 1). The first run had a bug: the rank routine assumed square matrices and gave impossible values. After the fix it explained most of the 3-rank but none of the 5- or 7-rank.
2. The crude symmetry bound Σ(r\_m − 1)·corank\_p(G\_m). Never violated. It explains p = 5 and p = 7, while the 3-residual still grew.
3. The refined bound σ\_p (with cross-class cancellation), the version frozen. It made the 3-residual bounded and brought p = 11 into line with the Wood law.

Pre-freeze residual frequencies (composite n, 100 ≤ n ≤ 620):

| p | P(δ=0) / P(δ=1) / P(δ=2) observed | W\_p predicted |
| --- | --- | --- |
| 2 | .269 / .414 / .252 (+ .060 at 3) | .419 / .419 / .140 |
| 3 | .178 / .155 / .343 (+ .259 at 3) | .639 / .320 / .040 |
| 5 | .637 / .215 / .137 | .793 / .198 / .008 |
| 7 | .847 / .148 / .005 | .855 / .142 / .003 |
| 11 | .924 / .076 / 0 | .908 / .091 / .001 |
| 13 | .919 / .081 / 0 | .923 / .077 / .000 |

A side observation, also pre-freeze: for p = 3, rank\_3 K(D\_n) equals the cycle rank of the 'semiprime graph' Γ\_n (primes joined when their product lies in (n/2, n\]) up to an excess of 0–5. The first attempt used all components instead of bipartite components and produced a spurious −1; it was corrected.

## 3. Theorem 1: prime-swap symmetry forces p-rank (proved)

Theorem 1 says rank\_p K(D\_n) ≥ σ\_p(n) for every n and every prime p. It holds because primes above √n with equal ⌊n/q⌋ are interchangeable in D\_n.

It is convenient to introduce a one-parameter family that also drives Theorem 2. For integers m ≥ 1 and c ≥ 0, let

```latex
A_m^{(c)} = L(D_m) + c\,\mathrm{diag}\big(d(1),\dots,d(m)\big).
```

Then L(D\_n) = A\_n^{(0)} and G\_m = A\_m^{(1)}.

### Lemma A (twin blocks)

Let S be a symmetric integer matrix on an index set C ⊔ F\_1 ⊔ … ⊔ F\_r, where each F\_i is identified with \[a\]. Suppose S\[F\_i, F\_i\] = B for all i, S\[F\_i, F\_j\] = 0 for i ≠ j, and S\[C, F\_i\] = E for all i. Then corank\_p(S) ≥ (r − 1)·corank\_p(B) for every prime p.

*Proof.* Let y\_1, …, y\_k be a basis of ker(B mod p). For t ≤ k and 2 ≤ i ≤ r, let v\_{t,i} equal y\_t on F\_1, −y\_t on F\_i, and 0 elsewhere. Then S v\_{t,i} is E y\_t − E y\_t = 0 on C, B y\_t = 0 on F\_1, −B y\_t = 0 on F\_i, and 0 on every other block. For fixed i only the v\_{t,i} are nonzero on F\_i, where they restrict to −y\_t; so the (r − 1)k vectors are independent. ∎

### Lemma B (prime fibres)

Let ℓ be a prime with ℓ > √m, let m' = ⌊m/ℓ⌋, and let F\_ℓ = {jℓ : 1 ≤ j ≤ m'}. Then:

1. F\_ℓ is exactly the set of multiples of ℓ in \[m\], and ℓ ∤ j for j ≤ m' (because m'ℓ ≤ m < ℓ², so m' < ℓ).
2. For distinct primes ℓ, ℓ' > √m, no vertex of F\_ℓ is adjacent to a vertex of F\_ℓ'. Indeed jℓ | j'ℓ' would force ℓ | j', but j' ≤ m/ℓ' < √m < ℓ.
3. Under jℓ ↦ j, the principal submatrix of A\_m^{(c)} on F\_ℓ equals A\_{m'}^{(2c+1)}.
4. A vertex x outside every such fibre is adjacent to jℓ iff x | j. This depends only on j, not on ℓ.

*Proof of 3.* Inside F\_ℓ, jℓ \~ j'ℓ iff j \~ j' in D\_{m'}. Since ℓ ∤ j, d(jℓ) = 2d(j) and ⌊m/(jℓ)⌋ = ⌊m'/j⌋. So the degree of jℓ in D\_m is (2d(j) − 1) + (⌊m'/j⌋ − 1), and its diagonal entry is that plus 2c·d(j). The diagonal of L(D\_{m'}) at j is d(j) + ⌊m'/j⌋ − 2. The difference is (2c + 1)·d(j). ∎

*Proof of 4.* If x ∉ F\_ℓ then ℓ ∤ x, so x | jℓ iff x | j. Multiples of jℓ lie in F\_ℓ. Divisors of j are at most m' < √m, so they lie in no fibre. ∎

### Theorem 1

If q, q' > √n are primes with ⌊n/q⌋ = ⌊n/q'⌋, then substituting q ↔ q' in every multiple is an automorphism of D\_n. Moreover, for every prime p:

```latex
\operatorname{rank}_p K(D_n) \;\ge\; \sigma_p(n) \;\ge\; \sum_m \big(r_m(n)-1\big)\,\dim\ker_p G_m .
```

*Proof.* The automorphism statement follows from Lemma B(1, 2, 4) with m = n. Apply Lemma B to L(D\_n) = A\_n^{(0)}: each fibre block is A\_m^{(1)} = G\_m with coupling E\_m. Deleting vertex 1 removes a core row and column and does not affect the blocks.

Take any family y\_q ∈ ker\_p G\_m, one per prime q in class m. Place y\_q on F\_q and 0 on the core. The image under M\_n vanishes on every fibre and equals Σ\_m Σ\_q E\_m y\_q on the core. The kernel of the linear map (y\_q) ↦ Σ E\_m y\_q has dimension at least Σ\_m r\_m dim K\_m − dim(Σ\_m Λ\_m) = σ\_p(n). Finally, rank\_p K = corank\_p M\_n because K ≅ coker M\_n and det M\_n ≠ 0. ∎

**Explicit corollaries:**

- g\_2 = 5 gives rank\_5 ≥ π(n/2) − π(n/3) − 1.
- g\_3 = 3·7 gives rank\_3, rank\_7 ≥ π(n/3) − π(n/4) − 1.
- g\_4 = 2⁴·11 gives rank\_2, rank\_11 ≥ π(n/4) − π(n/5) − 1.

In pre-freeze data (n ≤ 620) these were never violated in 1,888 checks. The 5-rank bound was exactly attained in 133 of 472 cases.

## 4. Theorem 2 and its strengthenings (proved)

Theorem 2 is now fully proved, in a stronger form than claimed: every prime p divides g\_m for **all** sufficiently large m (Theorem 3). For p = 3 the forced 3-rank grows like n log log n / log n (Theorem 4). The engine is Lemma B iterated: inside a fibre block the same prime-swap structure repeats, with the weight c moving c → 2c + 1.

### Corollary C (nested twin bound)

For all m, c and p:

```latex
\operatorname{corank}_p A_m^{(c)} \;\ge\; \sum_{m'} \big(r_{m'}(m)-1\big)\,\operatorname{corank}_p A_{m'}^{(2c+1)},
```

where r\_{m'}(m) = #{primes ℓ > √m : ⌊m/ℓ⌋ = m'}. *Proof:* Lemma B makes each class a twin family as in Lemma A; different classes have disjoint supports. ∎

Since c\_0 = 1 and c\_{i+1} = 2c\_i + 1, the weight at nesting depth i is c\_i = 2^{i+1} − 1. At the bottom, A\_1^{(c)} = \[c\].

**Numerical checks:**

- The block identity of Lemma B(3) holds exactly (checked at m = 97, ℓ = 23).
- Corollary C held in 540 tests (c ∈ {1, 3, 7}, p ≤ 13, m < 90) with no violations.

### Theorem 2 (every prime divides some g\_m)

*Proof for odd p.* Let e = ord\_p(2) ≥ 2, so p | 2^e − 1 = c\_{e−1}. Build a chain a\_{e−1} = 1, a\_{e−2}, …, a\_0 with r\_{a\_{i+1}}(a\_i) ≥ 2 at each step. This is possible for any a = a\_{i+1}: for every large X, the interval (X/(a+1), X/a\] contains at least 2 primes (prime number theorem), and each exceeds √X once X > (a+1)².

The base has corank\_p \[2^e − 1\] = 1. Corollary C gives corank\_p A\_{a\_i}^{(c\_i)} ≥ 1 at every level up to i = 0. So p | det A\_{a\_0}^{(1)} = g\_{a\_0}.

*Proof for p = 2.* g\_4 = 176 by direct computation. ∎

**Growth corollary.** If p | g\_m then rank\_p K(D\_n) ≥ r\_m(n) − 1 = (1 + o(1))·n / (m(m+1) log n). So every p-rank of K(D\_n) tends to infinity.

### Theorem 3 (new: eventual divisibility)

For every prime p there is M\_p with p | g\_m for **all** m ≥ M\_p. In particular, 3 | g\_m for all m ≥ 11.

*Proof.* For odd p, keep the chain from Theorem 2 below level 1 fixed, with top class a\_1. Corollary C at the top needs only r\_{a\_1}(m) ≥ 2, which holds for all large m by the prime number theorem.

For p = 3, e = 2 and a\_1 = 1, so the condition is two primes in (m/2, m\]. That holds for every m ≥ 11 (the Ramanujan prime R\_2 = 11).

For p = 2, the matrix A\_a^{(c)} mod 2 does not depend on odd c, so det A\_4^{(3)} ≡ g\_4 ≡ 0 (mod 2). Take a\_1 = 4. ∎

This **corrects a claim made in chat before this phase**, that the first m with p | g\_m "looks random, about p on average." Divisibility is eventually permanent, and v\_p(g\_m) → ∞.

**Numerical check (m ≤ 260):**

- Every m ≤ 260 with 3 ∤ g\_m lies in {1, 2, 4, 6, 10}.
- The last m ≤ 260 with p ∤ g\_m is 235 for p = 5, 86 for p = 7 and 92 for p = 11.
- p = 13 still fails at most m ≤ 260. This is expected: ord\_13(2) = 12, so the chain is 11 levels deep and M\_13 is enormous.

### Theorem 4 (new: the 3-rank grows faster than n / log n)

```latex
\operatorname{rank}_3 K(D_n) \;\ge\; \Big(\tfrac12 + o(1)\Big)\,\frac{n\,\log\log n}{\log n}.
```

*Proof.* Theorem 1 and Corollary C (with depth-2 blocks \[3\]) give

```latex
\operatorname{rank}_3 K(D_n) \;\ge\; \sum_{m}\big(r_m(n)-1\big)\big(r_1(m)-1\big)^{+},
```

where r\_1(m) counts primes in (m/2, m\] above √m, so r\_1(m) \~ m/(2 log m). Restrict to m ≤ n^{1/4}. There, r\_m(n) = (1 + o(1))·n/(m(m+1) log n) uniformly. This uses the prime number theorem in intervals \[x, x + x^{θ}\] with θ = 7/12 + ε (Huxley), and m ≤ n^{1/4} < n^{5/17} keeps the interval long enough. The sum becomes (n / (2 log n))·Σ\_{m ≤ n^{1/4}} 1/(m log m) \~ n log log n / (2 log n). ∎

*Correction (revision 2, after Luma's critique):* the interval count is r\_m(n) = (1 + o(1))·n/(m(m+1) log(n/m)), not with log n; the two differ by a factor up to 4/3 for m near n^{1/4}. Since log(n/m) ≤ log n, the count is at least (1 + o(1))·n/(m(m+1) log n), which is all the lower bound needs. The theorem is unchanged; the corrected proof is in the paper (Theorem 5.5).

This matches the pre-freeze observation that rank\_3 tracks the cycle rank of the semiprime graph Γ\_n, whose size is of exactly this order.

### Proposition P1 (new: power-of-2 closed twins)

If 2^k ≤ n < 3·2^{k−1}, then v = e\_{2^{k−1}} − e\_{2^k} satisfies M\_n v = (k + 1)·v. Hence δ\_p(n) ≥ 1 whenever p | k + 1.

*Proof.* The only multiples of 2^{k−1} up to n are 2^{k−1} and 2^k, so both vertices have diagonal entry k. Every other neighbour of either one is a smaller power of 2, adjacent to both; those contributions cancel in M\_n v. v is supported on the core, while every symmetry mode vanishes there, so v is independent of them. ∎

P1 is the mechanism that disproves Conjecture C1 (section 5).

## 5. Independent validation: Conjecture C is false as frozen

Conjecture C fails. C1 is disproved by proof (Proposition P1) and also fails its own pre-declared data criterion at p = 7 and p = 11. C2 fails at p = 3, where δ\_3 is not bounded. Theorem 1 and every pre-registered P1 prediction held. For p ≥ 13, δ\_p still looks Wood-distributed.

### Design

- **Sample:** 84 composite n drawn at random (seed 20261206) from \[1000, 2600\], an interval never examined before.
- **Primes:** 2, 3, 5, 7, 11, 13 plus five never-tested primes, 17, 19, 23, 29, 31.
- **Code:** ranks from a new C program (`rankp.c`), checked against the Python code at n = 600.
- **Order of operations:** C was frozen and hashed at 17:12 UTC. Hypotheses P1, H1 and H2 were hashed at 17:16 UTC (`7e89bc5b…`), before any validation output was read. H4 was written after reading it and is labeled as such.

### Results

| p | δ\_p frequencies (0 / 1 / 2 / 3) | W\_p (0 / 1 / 2) | Pre-declared C1 failure criterion |
| --- | --- | --- | --- |
| 2 | .131 / .393 / .262 / .179 (+.036 at 4) | .419 / .419 / .140 | n/a (C2) |
| 3 | ranges 3 to 26; mode 6 | .639 / .320 / .040 | n/a; **C2 tightness fails** |
| 5 | .738 / .238 / .024 / 0 | .793 / .198 / .008 | n/a (C2) |
| 7 | .452 / .357 / .143 / .048 | .855 / .142 / .003 | **Fails** |
| 11 | .250 / .631 / .107 / .012 | .908 / .091 / .001 | **Fails** (still fails after P1: .536 / .381 / .083) |
| 13 | .940 / .060 | .923 / .077 / .000 | Passes |
| 17 | .976 / .024 | .941 / .059 / .000 | Passes |
| 19 | .869 / .119 / .012 | .947 / .053 / .000 | Passes (P(0) is 0.078 off; the limit was 0.10) |
| 23 | .929 / .071 | .956 / .043 / .000 | Passes |
| 29 | .976 / .024 | .965 / .034 / .000 | Passes |
| 31 | .988 / .012 | .968 / .032 / .000 | Passes |

### Checks that held

- **Theorem 1:** δ\_p ≥ 0 in all 924 (n, p) pairs.
- **P1 prediction 1:** δ\_11 ≥ 1 for all 28 sampled n in \[1024, 1536).
- **P1 prediction 2:** δ\_2 ≥ 1 and δ\_3 ≥ 1 for all 31 sampled n in \[2048, 2600\].

### Verdict on Conjecture C

1. **C1 is false as a natural-density statement, by proof.** Take X = 1.5·2^k with k ≡ −1 (mod p). Then P1 forces δ\_p ≥ 1 on at least a third of \[1, X\], which exceeds 1 − W\_p(0) for every p ≥ 7.
2. **C1 also fails empirically at p = 7 and 11 in this range,** beyond what P1 explains. A growing deterministic contribution is the likely cause (section 6).
3. **C2 is false at p = 3:** δ\_3 grows from 0–5 (n ≤ 620) to 3–26 (n ≤ 2600).
4. **What survives:** for 13 ≤ p ≤ 31, the frozen residual is consistent with W\_p at these sizes. A theory of a growing forced part (section 6, H2) predicts that this too should eventually fail, once n is large enough for the Mersenne level e = ord\_p(2) to switch on. That prediction is untested.

### Replacement hypotheses (recorded separately, not edits to C)

- **H1.** After subtracting all local core modes (P1-type and others), the residual follows W\_p in *logarithmic* density. The set of local modes is not yet characterized.
- **H4** (written after reading the validation output). Top vertices k ∈ (n/2, n\] with p | d(k) − 1 supply additional forced modes. **Tested: does not explain p = 3.** On 12 sampled n, the residual after adding these modes stays at 5 to 26, essentially equal to frozen δ\_3. The test for p = 7 and 11 was still running when this section was written; see section 8.

## 6. The anomalies at p = 2, 3, 5 are deterministic

The anomalies come from deterministic, mostly local structures in the 'core' (numbers with no prime factor above √n), which the prime-swap modes cannot see. The p = 2 anomaly is fully explained by one such structure, and p = 5 mostly. For p = 3, the semiprime-cycle structure explains part of the excess; what remains is a diffuse vector that is not yet understood.

Method (`anom.py`): every symmetry mode vanishes on the core. So projecting ker(M\_n mod p) onto core coordinates and taking a reduced echelon basis isolates what σ\_p misses. The results at n = 600 and n = 520 showed three kinds of structure:

| Structure | Example support (n, p) | Explanation |
| --- | --- | --- |
| (A) top powers of 2 | {256, 512} (600, p = 5 and p = 2) | Closed twins; Proposition P1. Eigenvalue k + 1 = 10. |
| (B) power-of-2 tower with a 3-branch | {128, 192, 384, 512} (520, p = 5) | A local mode on 2^a·{1, 3}; not yet characterized. |
| (C) products of two mid primes | {391 = 17·23, 437 = 19·23} and {11, 13} × {19, 23} products (600, p = 3) | Semiprime-cycle modes whose primes both lie in (n^{1/3}, n^{1/2}\]; d(k) = 4 gives diagonal 3. |
| (D) diffuse | support of size 159 at n = 330 (p = 3) | Not local; possibly genuinely random, possibly an unidentified global structure. |

### P1 explains the p = 2 anomaly

P1 forces δ\_p ≥ 1 on n ∈ \[2^k, 1.5·2^k) whenever p | k + 1. The ranges that hit the pre-freeze window were \[128, 192) and \[512, 768) for p = 2 (k = 7, 9), \[256, 384) for p = 3 (k = 8), and \[512, 768) for p = 5 (k = 9). Since 512 ≤ n ≤ 620 covers a large share of the pre-freeze sample, this produced the apparent p = 5 bias.

Residual frequencies on pre-freeze data (100 ≤ n ≤ 620) before and after subtracting the P1 mode. **This is an exploratory, post-freeze reanalysis of old data:**

| p | δ\_p (0 / 1 / 2 / 3) | δ\_p − P1 (0 / 1 / 2 / 3) | W\_p (0 / 1 / 2 / 3) |
| --- | --- | --- | --- |
| 2 | .269 / .414 / .252 / .060 | .394 / .454 / .130 / .021 | .419 / .419 / .140 / .020 |
| 5 | .637 / .215 / .137 / .012 | .704 / .282 / .014 / 0 | .793 / .198 / .008 / .000 |
| 7 | .847 / .148 / .005 / 0 | unchanged (P1 inactive for n ≥ 96) | .855 / .142 / .003 / .000 |
| 3 | .178 / .155 / .343 / .259 | .208 / .243 / .308 / .190 | .639 / .320 / .040 / .002 |

After P1, p = 2 matches the Wood law closely. p = 5 is much closer; the remaining excess at r = 1 is plausibly structure (B).

### p = 3 needs more

Adding the semiprime-cycle modes (structure C) and P1 to the explicit symmetry pair modes (`p3.py`, 90 values of n in \[300, 620\]) gives residual .189 / .489 / .267 / .056, still far from W\_3 = .639 / .320 / .040.

The remaining vectors are diffuse (for example, support 159 at n = 330). p = 3 is the one prime where every semiprime vertex in (n/2, n\] has diagonal ≡ 0, so 3 interacts with the bulk of the graph rather than with sparse local pieces. My working guess is that a further *global* structure exists for p = 3, but I have not found it.

### What this means

The anomalies are not noise. They are arithmetic structures with explicit, often log-periodic dependence on n: P1 switches on exactly on \[2^k, 1.5·2^k). This has one major consequence, proved rather than observed: **natural-density limits of δ\_p cannot exist in general** (section 5). Any correct randomness statement must remove these local modes and average logarithmically (hypothesis H1).

## 7. Does symmetry removal generalize?

The principle generalizes, but only when *all* forced structure is removed, not just the prime swaps. The best-known precedent is number-theoretic: Gerth's correction to Cohen–Lenstra. A second arithmetic graph (coprimality) confirms the principle; a third (the hyperbola graph) shows its limit.

### The principle, stated generally

Take a deterministic family of integer matrices, here graph Laplacians. Split the cokernel's p-rank into:

1. a **forced part**, built from explicit kernel modes supplied by automorphisms, twin blocks and other local structures; and
2. a **residual** that is conjectured to follow the random-matrix (Cohen–Lenstra / Wood / Clancy–Leake–Payne) law.

### Precedent: genus theory and Gerth

In class groups of quadratic fields, Gauss's genus theory determines Cl(K)\[2\] exactly: its order is 2^{ω(D)−1}, so it cannot be random. Gerth conjectured that the part left after removing it, 2·Cl(K)\[2^∞\], follows a Cohen–Lenstra-type law. Fouvry–Klüners proved this for the 4-rank, and Smith proved the full 2^∞ statement. The structural match is close: genus theory ↔ prime-swap twin modes, Gerth's 2·Cl ↔ the residual δ\_p. This precedent makes the divisor-graph principle more plausible and also **less novel**: what is new is the graph setting and the arithmetic source of the forced part, not the idea of 'remove the explicit part, then randomize'.

### Test 1: coprime graph (i \~ j iff gcd(i, j) = 1)

This graph inherits the same ∏ Sym(r\_m) prime-swap symmetry, plus a second family: vertices with the same radical (e.g. 2, 4, 8, 16) have identical neighbourhoods. They are open twins, and e\_u − e\_v is a kernel mode mod p whenever p divides their common degree.

Results for composite n in \[151, 451\] with p ∤ n, using the generic twin lemma with B − W in place of B (`general.py`, `coprime2.py`):

| p | Residual after prime swaps only | Residual after prime swaps + radical twins | W\_p predicted (0 / 1) |
| --- | --- | --- | --- |
| 7 | 1 to 45, mean ≈ 15 | .778 / .222 (N = 18) | .855 / .142 |
| 11 | 0 to 38, mean ≈ 10 | .950 / .050 (N = 20) | .908 / .091 |
| 13 | 0 to 32, mean ≈ 8 | .905 / .095 (N = 21) | .923 / .077 |

Removing all twin structure collapses the residual from tens to 0 or 1, in roughly Wood proportions. The samples are small (about 20 n per prime), so this is suggestive only.

### Test 2: hyperbola graph (i \~ j iff ij ≤ n): a boundary case

Prime-swap symmetry explains almost nothing here. For p = 13 the mean rank is 2.4 against a bound of 0.0; for p = 2 it is 85 against 18. The reason: N(k) = {j ≤ n/k}, so the neighbourhoods are nested and the graph is a **threshold graph**. Its Laplacian spectrum is integral and fully determined by its degree sequence (Merris), and its critical group is controlled by Christianson–Reiner's theory of threshold graphs. Every vertex sits in a twin class of all k sharing ⌊n/k⌋, so the 'forced part' is everything and no random residual is left.

### Lesson (hypothesis H3)

**H3.** For a graph on \[n\] whose edge rule is invariant under relabeling primes, let F be the span of all explicit twin modes: block twins from prime swaps and vertex twins of every kind. Then rank\_p − dim F has a Wood-type limit law (in logarithmic density), *provided* the twin structure does not exhaust the graph.

The divisor graph sits in the middle: forced and random parts coexist. The hyperbola graph is entirely forced. The coprime graph looks like the divisor graph once radical twins are included.

**Where else to test next:**

- gcd-graphs and unitary Cayley graphs of Z/n;
- additive analogues, such as i \~ j iff i + j is prime (prime relabeling does not act here, so a different forced part is expected);
- isogeny graphs, where Munier–Shnidman found a non-Cohen–Lenstra law that might be explained by a forced part;
- the Redheffer-style directed divisibility digraph.

## 8. Open questions and next research direction

The most promising direction is no longer "is the residual random?" It is **"what is the complete forced part?"** That is the analogue of building genus theory before Gerth.

### H4 result for p = 7 and 11 (completes section 5)

On 12 sampled n in \[1003, 2512\], adding the top-vertex Mersenne modes (k ∈ (n/2, n\] with 7 | d(k) − 1, i.e. mainly products of three primes) reduced the p = 7 residual to 0 at 8 values of n and 1 at 4. Frozen δ\_7 on the same n was 0, 1, 1, 0, 0, 1, 2, 2, 1, 1, 1, 2. So H4 accounts for the p = 7 excess.

For p = 11, H4 did not help. That test used only pairwise symmetry modes, which are weaker than σ\_p, so it is inconclusive rather than negative.

### Open questions, in priority order

1. **What is the p = 3 forced part?** δ\_3 grows roughly linearly over n ≤ 2600 and survives symmetry, semiprime-cycle, P1 and top-vertex modes. The residual vectors are diffuse. Products of two mid primes (n^{1/3} < ℓ ≤ n^{1/2}) occupy 'near-gadget' positions; a proof-quality version of Lemma B for *approximate* fibres may be the missing tool.
2. **The Mersenne–Landau law (H2).** Is rank\_p K(D\_n) of order n (log log n)^{e−1}/log n with e = ord\_p(2)? Proved as a lower bound for e = 2 (Theorem 4) and sketched for larger e. Whether the true order is larger, possibly even linear in n, is open.
3. **A complete list of local core modes.** P1 is one family; structure (B) ({128, 192, 384, 512}) is another. These modes are tied to the position of n relative to powers of 2 (and perhaps 3), which makes their effect log-periodic in n.
4. **Does any randomness statement survive?** After removing a complete forced part, does the residual follow W\_p in logarithmic density (H1)? The p ≥ 13 data and the p = 2 data after P1 are consistent with this; the coprime-graph data agrees too.
5. **Exact cokernel structure.** Theorem 1 controls ranks. Does K(D\_n) split as ⊕ coker(G\_m)^{r\_m−1} ⊕ (residual) at the level of groups, not just p-ranks?
6. **The sequence g\_m = det G\_m** (1, 5, 21, 176, 642, 8615, 29613, …): is v\_p(g\_m) asymptotically determined by the nesting? It is a natural candidate for an OEIS entry.

### Recommended next step

Build the forced part bottom-up from the automorphism and twin structure at every scale: prime swaps, nested gadgets, radical-type twins, power-of-2 towers and approximate mid-prime fibres. Measure what is left with logarithmic averaging, over n up to about 10⁴. That needs a sparse or block-structured mod-p solver, because dense elimination at n = 10⁴ is about 30× the cost of n = 2600.

A second, cheaper line: prove that the forced p-rank tends to infinity faster than n/log n for every odd p (H2 for all e). That is a clean theorem within reach of the methods in section 4.

## 11. Part II: choosing the direction, and frozen Part II predictions

I chose to test whether the Mersenne structure is general before spending more effort on the p = 3 residual. It is general: the numbers 2^k − 1 are the orbit of a renormalization map on a diagonal weight, and they appear in every arithmetic divisibility graph tested.

### Critical evaluation of the two directions

| Direction | Expected value | Risk |
| --- | --- | --- |
| Explain the p = 3 residual in D\_n | Closes one open case; narrow | Residual vectors are diffuse; may need a tool not yet built |
| Test whether 'recursive symmetry → Mersenne-type arithmetic' is general | If true: a reusable criterion across systems; if false: cheap to learn | The principle may reduce to known tools (spectral decimation, equivariant critical groups) |

The second was cheaper and could change how the first is approached, so it went first. It did: section 13 shows the p = 3 problem is plausibly *broken* mid-level symmetry, which is exact in function fields.

### Frozen Part II predictions

These were frozen at 18:03 UTC, before any Part II computation (`PART2_FROZEN.md`, SHA-256 `1ad880b5740986a18c04499f9257deb1dd0bed1af605d76cfd00de664a15db65`). PII-4 was added before its own computation but after PII-1 and PII-2 results were seen (second hash `b4f5e78c…`).

| Prediction | Content | Outcome |
| --- | --- | --- |
| PII-1a | Function-field divisor graph D\_N(F\_q): rank\_p ≥ top-fibre twin bound | **Held** (4 graphs, 11 primes) |
| PII-1b | Point-base forced primes are divisors of 2^k − 1, not q^k − 1, for q = 2 and q = 3 | **Held for q = 2; failed for q = 3** (5, 7, 13 appear with zero twin bound) |
| PII-1c | Residual (rank − bound) ≤ 3 for all odd p ≤ 31 | **Failed** (residuals up to 67) |
| PII-2 | Sierpiński gasket graphs: torsion primes ⊆ {2, 3, 5} | **Held**, but already a known theorem |
| PII-4a | Gaussian-ideal divisor graph: rank\_p ≥ twin bound | **Held** |
| PII-4b | 3 and 7 carry the largest forced ranks among odd primes | **Failed** (5 is largest: forced 20 vs 16 for 3) |

## 12. The renormalization lemma and the orbit criterion (proved)

The Mersenne numbers come from one identity about comparability graphs of posets. Multiplying a poset by a chain of length t multiplies a diagonal weight by t. Iterating sends the Laplacian's own zero mode, weight w = 1, through w = t^k; forced p-torsion appears whenever t^k ≡ 1 (mod p).

### Definitions

For a finite poset P with comparability graph G\_P, let h(x) = |{y : y ≤ x}| be the down-set size. For an integer weight w, set

```latex
A_P^{(w)} = L(G_P) + (w-1)\,\mathrm{diag}(h).
```

Thus A\_P^{(1)} = L(G\_P), and in Part I's notation A^{(c)} = A^{(w)} with w = c + 1.

### Lemma R (renormalization)

Let C\_t be the chain {1 < … < t}. The principal submatrix of A\_{P × C\_t}^{(w)} on the top layer P × {t} equals A\_P^{(tw)}.

*Proof.* Two top-layer elements (x, t), (y, t) are comparable iff x, y are. The down-set of (x, t) is ↓x × C\_t, of size t·h(x). Its up-set is ↑x × {t}. So its degree is t·h(x) + |↑x| − 2, and its diagonal entry is that plus (w − 1)·t·h(x). The diagonal of L(G\_P) at x is h(x) + |↑x| − 2. The difference is (tw − 1)·h(x). ∎

*Check:* exact equality on 30 random posets with t ∈ {2, 3, 4} and w ∈ {1, …, 5} (`lemma_t.py`).

### Definition: fibred poset

A poset X is **t-fibred over Q with r fibres** if it contains disjoint subsets F\_1, …, F\_r with isomorphisms ψ\_i : Q → F\_i, such that:

1. no element of F\_i is comparable to an element of F\_j for i ≠ j;
2. no element outside the fibres lies above a fibre element;
3. for z outside the fibres, z < ψ\_i(q) holds iff z ∈ B(q), for a set B(q) independent of i, with |B(q)| = (t − 1)·h\_Q(q).

Lemma R generalizes verbatim: the block of A\_X^{(w)} on each F\_i is A\_Q^{(tw)}. Lemma A (twin blocks, section 3) then gives corank\_p A\_X^{(w)} ≥ (r − 1)·corank\_p A\_Q^{(tw)}.

**Examples of fibred posets:**

- **Integers:** primes q > √n with equal ⌊n/q⌋, with t = 2.
- **F\_q\[x\]:** irreducibles of equal degree d > N/2, with t = 2.
- **Ideals of a number ring:** prime ideals of norm above √n with equal ⌊n/N(P)⌋, with t = 2. Conjugate split primes are always twins.
- **Generally:** any arithmetical semigroup in Knopfmacher's sense, with t = 2 for 'large' primes. Chains of length t > 2 arise from prime-power fibres.

### Theorem O (orbit criterion)

Let X\_0 ⊃ X\_1 ⊃ … ⊃ X\_k be a nesting chain in which each X\_{i−1} is t\_i-fibred over X\_i with at least 2 fibres, and X\_k is a single point. Then

```latex
p \mid t_1 t_2 \cdots t_k\, w_0 - 1 \;\Longrightarrow\; \operatorname{corank}_p A_{X_0}^{(w_0)} \ge 1 .
```

For the Laplacian (w\_0 = 1) with constant multiplier t: if p ∤ t, forced torsion first occurs at depth ord\_p(t) and recurs with period ord\_p(t). If p | t, it never occurs through point bases.

*Proof.* At depth k the point block is \[t^k w\_0 − 1\]. Apply Lemma A at each level, each contributing a factor (r\_i − 1) ≥ 1. ∎

**Consequences:**

- t = 2 gives Mersenne numbers. By the Bang–Zsigmondy theorem, 2^k − 1 has a primitive prime divisor for every k ∉ {1, 6}. So every depth except 6 introduces a prime not forced at any smaller depth. This is a prediction about the divisor graph at nesting depth 6, far beyond computable sizes.
- For p = 2 and t = 2 the criterion never fires. That is exactly why the 2-torsion of D\_n needs the non-point base G\_4 (Part I, Theorem 3).
- **Check with t = 3** (iterated twin family, r = 2, `lemma_t.py`): 13 | 3³ − 1 first appears at depth 3, as predicted. Other primes (5, 7, 47, …) also appear, from non-point blocks. The criterion is a guaranteed-torsion statement, not a complete description.

### The dichotomy with spectral decimation (a principle, not a theorem)

In both settings the forced prime support is the prime support of an *orbit sequence* a\_j = f(φ^j(c\_0)) of a renormalization map φ. Here f is the base determinant and c\_0 the singular parameter.

- **Twin fibres:** φ is affine and invertible mod p (w ↦ tw). The orbit of the singular point wanders, and every prime not dividing t appears (Zsigmondy).
- **Sierpiński decimation:** φ(z) = z(5 − 4z) fixes the singular value 0. The orbit is preperiodic and the prime support is finite ({2, 3, 5}).

This matches the arithmetic-dynamics dichotomy: for wandering orbits the Zsigmondy set is finite (infinitely many primitive primes), while preperiodic orbits have finite prime support (Rice; Ingram–Silverman). The twin-fibre half is Theorem O. The decimation half is consistent with the known Sierpiński formula, but I have not proved a general statement for decimation.

## 13. Tests in new systems

The renormalization bound held in every system tested: integers, F\_2\[x\], F\_3\[x\], Gaussian ideals, and constructed posets with t = 3. Two bolder predictions failed, and the failures were informative: in function fields the surplus torsion comes from *exact* symmetry at low and mid degrees, which the twin-fibre lemma cannot see.

### Function-field divisor graphs D\_N(F\_q)

The vertices are monic polynomials of degree ≤ N, with edges for divisibility; the graph is reduced at 1 (`ff.py`, `grank.c`, `ffbound.py`). Ranks by prime:

| (q, N) | Vertices | Actual rank\_p, p = 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31 | Top-fibre twin bound |
| --- | --- | --- | --- |
| (2, 9) | 1,023 | 57, 97, 1, 45, 7, 2, 5, 0, 1, 0, 0 | 44, 90, 0, 39, 5, 0, 5, 0, 0, 0, 0 |
| (2, 10) | 2,047 | 110, 204, 0, 88, 18, 10, 8, 5, 2, 0, 0 | 74, 167, 0, 71, 8, 0, 8, 0, 0, 0, 0 |
| (3, 5) | 364 | 26, 73, 2, 0, 16, 2, 1, 0, 1, 0, 4 | 21, 62, 0, 0, 14, 0, 0, 0, 0, 0, 0 |
| (3, 6) | 1,093 | 85, 229, 13, 28, 43, 14, 7, 9, 0, 1, 0 | 51, 162, 0, 0, 34, 0, 0, 0, 0, 0, 0 |

**What held.**

- The bound never exceeds the actual rank.
- For q = 2, the Mersenne primes 3 and 7 dominate. Five and 31 have no forced rank, as Theorem O predicts: the maximum nesting depth at N = 10 is 3. With irreducible counts 2, 1, 2, 3 in degrees 1–4, the deepest chain is 10 → 4 → 1 → 0.

**What failed, and why.** Over F\_3 at N = 6, the 5-, 7- and 13-ranks are 13, 28 and 14 with zero twin bound. The maximum depth there is 2, so Theorem O forces only p = 3.

The mod-13 kernel vectors sit on products (irreducible quadratic)·(irreducible cubic) and those times a linear factor (`ffk2.py`). In F\_q\[x\], swapping two irreducibles of the *same degree* is an automorphism at every degree, not only above N/2. The fibres of lower-degree irreducibles overlap (π·π' lies in both), so Lemma A does not apply.

Restricting M to the (−1)-eigenspace of a single transposition (`ffsym.py`) finds these primes directly:

| Swap two irreducibles of degree | dim V₋ | corank mod 5 / 7 / 11 / 13 |
| --- | --- | --- |
| 1 | 273 | 3 / 14 / 26 / 0 |
| 2 | 109 | 3 / 14 / 1 / 7 |
| 3 | 39 | 1 / 4 / 1 / 2 |
| 4 (top fibre) | 13 | 0 / 0 / 2 / 0 |

So the extra primes are forced by exact symmetry, but symmetry of a kind (overlapping fibres) that needs representation theory, not twin blocks.

**Consequence for the integer problem.** In ℤ, the analogous mid primes (n^{1/3} < ℓ ≤ n^{1/2}) are only *approximately* interchangeable: swapping them preserves divisibility only when ⌊n/ℓ⌋, ⌊n/ℓ²⌋, … agree. F\_q\[x\] is the exactly symmetric model; ℤ is a symmetry-broken version. This makes a concrete hypothesis for the unexplained p = 3 residual of Part I:

**H6.** The Part I p = 3 residual is the remnant of exact mid-degree symmetry in F\_q\[x\], broken in ℤ by floor-function mismatches.

### Gaussian-ideal divisor graph D\_n(ℤ\[i\])

The vertices are the 395 ideals of norm ≤ 500 (`gauss.py`, `gbound.py`).

|  | p = 2 | 3 | 5 | 7 | 11 | 13 | 17 | 19 | 23 | 29 | 31 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Actual rank\_p | 30 | 37 | 21 | 2 | 1 | 0 | 1 | 0 | 7 | 0 | 0 |
| Twin bound | 16 | 16 | 20 | 2 | 0 | 0 | 0 | 0 | 7 | 0 | 0 |

The bound held. The 5-rank is largest because the two-element base (ideals of norm ≤ 2) has determinant 5, exactly as in ℤ. The pattern matches ℤ closely: for p ≥ 5 the residual is 0 or 1, while p = 2 and 3 carry large residuals (14 and 21).

### Sierpiński gasket graphs (non-invertible renormalization)

| Level k | Vertices | Nonzero p-ranks (all primes < 200) | Exact τ |
| --- | --- | --- | --- |
| 1 | 6 | 2:1, 3:2 | 2·3³ |
| 2 | 15 | 2:4, 3:5, 5:1 | 2⁴·3⁸·5 |
| 3 | 42 | 2:13, 3:14, 5:4 | 2¹³·3²²·5⁵ |
| 4 | 123 | 2:40, 3:41, 5:13 | 2⁴⁰·3⁶³·5¹⁸ |
| 5 | 366 | 2:121, 3:122, 5:40 | not computed |
| 6 | 1,095 | 2:364, 3:365, 5:121 | not computed |

Only 2, 3 and 5 occur, as PII-2 predicted. This is already known: Chang, Chen and Yang's formula gives τ = 2^{(3^n−1)/2}·3^{(3^{n+1}+2n+1)/4}·5^{(3^n−2n−1)/4}, which matches the exact determinants above. The observed ranks follow clean patterns: rank\_2 = (3^k − 1)/2, rank\_3 = rank\_2 + 1, rank\_5 = (3^{k−1} − 1)/2. I have not checked whether these group-level patterns are in Kaiser–Sava-Huss–Wang's recursive description.

### Constructed t = 3 family

An iterated twin poset with chain length 3 and 2 fibres per level was built (`lemma_t.py`). 13 | 3³ − 1 appeared exactly at depth 3. The prime 3 (which divides t, so point bases can never force it) appeared only from depth 4, with rank 5–6, necessarily through non-point blocks. Other primes appeared from non-point blocks, so the criterion is a lower bound, not a classification.

## 14. Is this a new tool? A critical assessment

Partly. Lemma R with Theorem O is a small, reusable tool: it predicts guaranteed torsion primes, and the depth at which each appears, for any fibred poset, including every arithmetical semigroup tested. The broader principle, 'renormalization dynamics mod p controls torsion primes', is best seen as a bridge between existing tools, not a new tool in its own right.

### What the tool does

Given a family of comparability-graph Laplacians, one checks three things:

1. Locate the fibred (twin) structure.
2. Read off the multipliers t.
3. Compute the orbit sequence t\_1⋯t\_k − 1.

Its prime divisors are guaranteed torsion primes. The depth at which each first appears is a multiplicative order, and Zsigmondy guarantees a new prime at almost every depth.

This correctly predicted:

- Mersenne torsion in ℤ, F\_2\[x\] and ℤ\[i\];
- the absence of point-base 2-torsion;
- the absence of 5 and 31 at F\_2\[x\], N = 10;
- 13 at depth 3 for t = 3;
- eventual divisibility of g\_m by every odd prime (Part I, Theorem 3).

### What it does not do

- It gives lower bounds only. Non-point bases and overlapping symmetric structures add primes it cannot predict: 5, 7, 13 over F\_3; 5, 7, 47 in the t = 3 family.
- It needs *disjoint* fibres. Exact symmetries with overlapping fibres, as at low degree in F\_q\[x\], need the representation theory of ∏ Sym(r) acting on the vertex set. For p dividing the group order this is modular representation theory.

### Relation to existing tools

| Existing tool | Overlap | What is different here |
| --- | --- | --- |
| Spectral decimation (Fukushima–Shima, Teplyaev; spanning-tree counts by Teufl–Wagner, Anema) | Renormalizes a spectral parameter on self-similar graphs | Here the renormalized quantity is a diagonal *weight*, not the spectral parameter, and the map is linear in w. The arithmetic conclusion (infinitely many primes) is the opposite of the Sierpiński case. |
| Covering and voltage-graph decompositions of critical groups (Reiner–Tseng) | Splits a critical group along a group action | Twin fibres are a special symmetric structure. The new content is the recursion (fibres within fibres) and the weight scaling w → tw. |
| Gerth / genus-theory corrections to Cohen–Lenstra | Removes an explicit forced part before randomizing | The forced part here has a dynamical description (an orbit sequence) rather than a Galois-theoretic one. |
| Zsigmondy and dynamical Zsigmondy (Bang, Zsigmondy, Rice, Ingram–Silverman) | Prime support of orbit sequences | Supplies the arithmetic once the orbit is identified. Not new; this is the bridge's other end. |

### Honest novelty estimate

- Lemma R and Theorem O: probably new as stated (60%). They are also elementary, and someone working on critical groups of posets may have them in some form.
- 'Mersenne numbers control the Jacobian of divisibility': I found no prior statement (55% new).
- The decimation/Zsigmondy dichotomy as a general principle for self-similar Jacobians: plausible and attractive, but unproved beyond the twin-fibre case. It may be folklore among people who combine decimation with Smith normal forms (uncertain; I don't know).

### Sufficient conditions, stated plainly

Forced, recurring Mersenne-type torsion must appear in any family of symmetric integer matrices that has:

- (i) recursive twin-fibre structure with at least 2 fibres per level and unbounded depth;
- (ii) fibre blocks that equal the same matrix family with weight multiplied by t (for comparability graphs: a chain factor of length t);
- (iii) a singular point at depth 0 (any Laplacian).

Then, for every prime p ∤ t, p-torsion appears once the depth reaches ord\_p(t), and recurs with that period. Conditions (i)–(iii) are proved for ℤ (Part I). The same proof works for any arithmetical semigroup whose primes eventually number at least 2 in every interval (X/(a+1), X/a\] for fixed a: number rings by the prime ideal theorem, F\_q\[x\] by counting irreducibles of each degree.

## 15. Updated open problems and next direction

The highest-value next step is the function-field divisor graph treated as an *exactly symmetric laboratory*. There the full forced part can be computed by representation theory, the residual can be tested cleanly, and the results can be transferred to ℤ as a theory of broken symmetry (H6). This now outranks attacking the integer p = 3 residual directly, because it is the route most likely to explain it.

### Problems, in priority order

1. **Full equivariant forced part in F\_q\[x\].** The group ∏\_d Sym(I\_q(d)) acts on D\_N(F\_q). Compute corank\_p on each isotypic component (for p > max I\_q(d) the action is semisimple; otherwise modular). Test whether rank\_p minus the full equivariant forced part is small or random-like. A positive answer would give the first complete 'forced + random' decomposition of an arithmetic Jacobian.
2. **H6 (broken symmetry).** Model the integer divisor graph as a perturbation of the exactly symmetric picture: mid primes ℓ, ℓ' with matching ⌊n/ℓ⌋ but mismatched ⌊n/ℓ²⌋. Predict which kernel modes survive the breaking, and test against the Part I p = 3 residual.
3. **A theorem for the decimation half of the dichotomy.** Prove: for a self-similar graph family whose spectral-decimation map R fixes 0 and has integer coefficients, the torsion primes of the Jacobians lie in a finite set determined by R and the base. Sierpiński is consistent with this; Teufl–Wagner style product formulas suggest it is provable.
4. **Group structure, not just ranks.** The Sierpiński ranks fit rank\_2 = (3^k−1)/2, rank\_3 = rank\_2 + 1, rank\_5 = (3^{k−1}−1)/2 exactly; check them against the recursive description of Kaiser–Sava-Huss–Wang. For D\_n, does K split as ⊕ coker(G\_m)^{r\_m−1} ⊕ residual at the group level?
5. **Carried over from Part I:** H1 (log-density randomness after removing all local modes), H2 for e > 2, and the sequence g\_m.

### Status of all hypotheses after Part II

| Label | Statement | Status |
| --- | --- | --- |
| C1, C2 | Frozen randomness conjecture | False (Part I, section 5) |
| H1 | Wood law in log density after all local modes | Open |
| H2 | Forced p-rank ≳ n (log log n)^{e−1} / log n | Proved for e = 2; open for e > 2 |
| H3 | Symmetry removal transfers to other prime-relabeling-invariant graphs | Supported (coprime graph, ℤ\[i\] for p ≥ 5) |
| H4 | Top-vertex Mersenne modes | Explains p = 7; not p = 3 |
| H5 | Torsion-prime support = prime support of a renormalization orbit (Zsigmondy vs preperiodic) | Proved for twin fibres (Theorem O); consistent with Sierpiński; general case open |
| H6 | Integer p = 3 residual is broken mid-level symmetry | New; supported indirectly by F\_3\[x\] transposition data |

## 16. Part III: the twin factorization theorem (proved)

The twin-block rank bound upgrades to an exact statement about groups. The Jacobian of a twin-structured graph contains the forced blocks as an honest **subgroup**, and the quotient is a well-defined 'residual Jacobian' R. For the divisor graph, the number of spanning trees factors exactly as (forced part) × (residual part).

Part III predictions were frozen in `PART3_FROZEN.md` (first hash `07109567…`, 18:17 UTC). Later hashes record additions, each made before the corresponding computation.

### Theorem T-F (twin factorization)

Let S be a symmetric integer matrix with a core block A, r twin blocks B, identical coupling E between the core and each twin, and no coupling between twins (the setting of Lemma A). Set

```latex
Q = \begin{pmatrix} A & E \\ r\,E^{\mathsf T} & B \end{pmatrix}.
```

If B and Q are nonsingular, there is an exact sequence

```latex
0 \to \operatorname{coker}(B)^{\,r-1} \to \operatorname{coker}(S) \to \operatorname{coker}(Q) \to 0, \qquad \det S = \pm \det(B)^{\,r-1}\det Q .
```

*Proof.* Change variables unimodularly: y\_1 = z − Σ\_{i≥2} w\_i and y\_i = w\_i for i ≥ 2. Then replace the rows of the first twin by the sum of the rows of all twins.

- The core rows become A x + E z.
- The summed rows become r E^T x + B z.
- Twin i ≥ 2 rows become E^T x + B w\_i.

Ordering the coordinates as (x, z | w\_2, …, w\_r) gives the lower block-triangular form

```latex
\begin{pmatrix} Q & 0 \\ \ast & I_{r-1}\otimes B \end{pmatrix}.
```

Apply the snake lemma to 0 → ℤ^b → ℤ^{a+b} → ℤ^a → 0 with the vertical maps I⊗B, the whole matrix, and Q. Since ker Q = 0, the connecting map vanishes and the sequence is exact. Unimodular operations change the determinant only by sign. ∎

### Consequence for the divisor graph

Apply T-F once per class m. Classes have disjoint fibres, and each class's representative fibre joins the core of the next step. The result:

```latex
\bigoplus_m \operatorname{coker}(G_m)^{\,r_m(n)-1} \;\hookrightarrow\; K(D_n) \;\twoheadrightarrow\; R_n := \operatorname{coker}(Q_n), \qquad \tau(D_n) = \prod_m g_m^{\,r_m(n)-1}\cdot \det Q_n .
```

Here Q\_n is the matrix on the core plus one fibre per class, with each class's coupling rows multiplied by r\_m. This explains two Part I observations at once:

- Why r\_m mod p mattered: it appears explicitly in Q\_n.
- Why the forced part is a *subgroup*, not just a rank bound.

The same theorem applies to every fibred poset in section 12, including F\_q\[x\] and number rings.

### The residual Jacobian as the right object

R\_n is canonical: a quotient of K(D\_n) by an explicit symmetry-generated subgroup. It replaces the ad hoc defect δ\_p of Part I as the natural object for randomness questions. Conjecture C\* (section 17) is stated for R\_n.

## 17. Part III experiments

Every prediction that follows from T-F held exactly, including the multiplicities of 8- and 15-digit primes. The residual is arithmetically generic: it has huge prime factors, and its p-ranks follow the Wood law for p ≥ 13 on fresh data. Conjecture C\* fails at p = 7, where deterministic Mersenne modes enter the residual itself.

### Results against the frozen predictions

| ID | Prediction (frozen before computing) | Outcome |
| --- | --- | --- |
| PIII-1 | τ(D\_n) = ∏ g\_m^{r\_m−1}·det Q\_n | **Held**: 0 mismatches, all composite n in \[30, 200\], exact integer arithmetic (`tf.py`) |
| PIII-2 | τ(D\_N(F\_2)) is not fully forced: a prime factor above 10⁶ for some N ≤ 8 | **Held** from N = 4; at N = 8 the unfactored part has 300 digits (`fftau.py`, exact via CRT over about 50 primes) |
| PIII-3 | det Q\_n has a prime factor above 10⁶ for ≥ 80% of composite n in \[100, 200\] | **Held**: 80 of 80. At n = 200 the residual includes a 112-digit prime factor |
| PIII-5 | Exact twin-exponent law for large primes in F\_2\[x\] | **Held exactly**, table below |
| PIII-6 | R\_n p-ranks match W\_p(0) within 0.10 for p ∈ {13, 17, 19}, n ∈ \[300, 620\] | **Held**: 0.922 / 0.941 / 0.944 vs 0.923 / 0.941 / 0.947 (269 values of n) |
| C\* | Out of sample, n ∈ \[1000, 2600\] (84 random n): W\_p law for p ≥ 13; p = 7 after the H7 correction | **Held for p = 13, 17, 19, 23, 29, 31; failed for p = 7** |

### The exponent law on large primes (F\_2\[x\])

T-F predicts that a prime dividing the fibre determinant det A\_R^{(2)} appears in τ(D\_N(F\_2)) with exponent I\_2(N − R) − 1, summed over R with N − R > N/2. Here I\_2(d) is the number of irreducibles of degree d. The prediction for the 8- and 15-digit primes was registered before checking (`v13.py`):

| Prime (source block) | N = 5 | N = 6 | N = 7 | N = 8 | N = 9 |
| --- | --- | --- | --- | --- | --- |
| 631 (A\_2^{(2)}) | 1 | 2 | 5 | 8 | 17 |
| 13716893 (A\_3^{(2)}) | – | – | 2 | 5 | 8 |
| 850974644323751 (A\_4^{(2)}) | – | – | – | 0 | 5 |
| Predicted I\_2(N − R) − 1 | 1 / – / – | 2 / – / – | 5 / 2 / – | 8 / 5 / 0 | 17 / 8 / 5 |

All observed exponents equal the prediction. One unexplained extra factor exists: 1151 (from A\_3^{(2)}) appears once at N = 6, where the cubic fibres overlap (π² lies in its own fibre) and T-F does not apply.

### Residual Jacobian p-ranks, out of sample (C\*)

| p | Observed P(0) / P(1) / P(2) | W\_p | Verdict |
| --- | --- | --- | --- |
| 7 (after H7 correction) | .500 / .214 / .190 (+ .095 at 3–4) | .855 / .142 / .003 | **Fail** |
| 13 | .940 / .060 | .923 / .077 | Pass |
| 17 | .976 / .024 | .941 / .059 | Pass |
| 19 | .869 / .119 / .012 | .947 / .053 | Pass (0.078 off; the limit was 0.08) |
| 23 | .929 / .071 | .956 / .043 | Pass |
| 29 | .976 / .024 | .965 / .034 | Pass |
| 31 | .988 / .012 | .968 / .032 | Pass |

**Reading.** The H7 correction (decoupled classes where 7 | r\_m) fixed p = 7 on n ≤ 620 but not at n ≈ 2600. There, the H4 Mersenne modes (products of three primes, 7 = 2³ − 1) live in the core and hence inside R\_n. Theory (H2) predicts the same eventual failure for every odd p once n is large enough for depth ord\_p(2) to switch on. That is about depth 12 for p = 13, far beyond computation. So C\* is consistent with all data for p ≥ 13 but is expected to be false asymptotically, unless nested core Mersenne modes are also removed.

### Other Part III observations (exploratory, not pre-registered)

- **p = 11 in R\_n, n ∈ \[300, 620\]:** the 11-rank is 1 on long contiguous runs (377–402, 492–600). That is a deterministic, slowly switching structure, not explained by H7 or P1.
- **Note on T-F:** after the first class is factored out, Q is no longer symmetric. The proof never uses symmetry: it needs only identical row couplings and identical column couplings across twins, so iterating over classes is valid (and PIII-1 confirms it numerically).

## 18. Part III summary, failures and open problems

Part III produced one structural theorem (T-F) and the clearest picture so far of what the divisor graph's Jacobian is made of. It has four layers: an explicit forced subgroup; growing deterministic Mersenne core modes; log-periodic local modes; and a residual that looks random for every p ≥ 13 tested.

### Anatomy of K(D\_n) as currently understood

| Layer | Source | Status | Arithmetic signature |
| --- | --- | --- | --- |
| Forced subgroup ⊕ coker(G\_m)^{r\_m−1} | Prime-swap twins (exact) | **Proved** (T-F) | Smooth; Mersenne orbit via nesting (Theorem O) |
| Core Mersenne modes | Top vertices with p | d(k) − 1 (e.g. semiprimes for 3, three-prime products for 7) | Observed (H4); growth proved for p = 3 (Theorem 4) |
| Local log-periodic modes | Powers of 2 near n (P1) and unidentified runs (p = 11) | P1 **proved**; others open | Depend on n's position relative to 2^k |
| Residual | Whatever remains | Matches W\_p for 13 ≤ p ≤ 31, n ≤ 2600 (C\*) | Huge prime factors (80/80) |

### Failures in Part III, recorded

- **C* failed at p = 7*\* out of sample, despite the H7 correction that worked in-sample. The in-sample fix did not generalize, a reminder that post-hoc corrections need fresh data.
- **The p = 11 runs** in R\_n (n ∈ \[300, 620\]) remain unexplained.
- **1151¹ at N = 6** in F\_2\[x\] (an overlapping cubic fibre) is outside T-F's scope and unexplained.

### Open problems, in priority order

1. **Peel the core Mersenne modes off exactly.** T-F needs disjoint twins. Top vertices with p | d(k) − 1 are not twins, but they form a 'cycle-space' structure (proved kernel modes for p = 3 via the semiprime graph). A T-F analogue for this structure would make R\_n' := R\_n / (Mersenne core part) the next candidate for an exact random law, and would test C\* at p = 7.
2. **Prove randomness for a model.** Replace the large primes by a random model (Cramér-type: random prime positions with the right density) and prove the Wood law for R\_n in that model via the moment method. That would turn C\* (p ≥ 13) into a theorem conditional on prime-equidistribution input.
3. **Function fields at full symmetry.** In F\_q\[x\], extend T-F to overlapping fibres using ∏ Sym(I\_q(d)) representation theory. The 1151 case at N = 6 is the smallest test.
4. **Exact counts.** T-F gives exact product formulas for spanning trees of divisibility graphs up to the residual factor det Q\_n. Whether det Q\_n has any closed form is open; the 112-digit prime factor at n = 200 suggests not.

### Cumulative hypothesis status (Parts I–III)

| Label | Status |
| --- | --- |
| C1, C2 (frozen, Part I) | False |
| C\* (frozen, Part III) | Holds out of sample for 13 ≤ p ≤ 31; false at p = 7; expected false asymptotically for every odd p unless Mersenne core modes are removed |
| T-F, Lemma R, Theorem O, Theorems 1–4, P1 | Proved |
| H1, H6 | Open |
| H2 | Proved for e = 2 |
| H3 | Supported |
| H4 | Explains p = 7 growth |
| H5 | Proved for twin fibres |
| H7 | Explains p = 7 for n ≤ 620 only; failed out of sample |

## 19. Part IV: response to Luma's critique

Luma's critique was correct on both conceptual points, and checking them changed the conclusions. T-F gives an extension that can be non-split. And my 'randomness' evidence could not distinguish Cohen–Lenstra structure from the trivial model 'p divides the determinant about 1/p of the time'. With a proper test, it rejects C\* at p = 19.

Part IV predictions were frozen in `PART4_FROZEN.md` (hash `8d2e10b0…`, 18:55 UTC) before any Part IV computation.

### Exact sequence, not direct sum

T-F gives 0 → ⊕ coker(G\_m)^{r\_m−1} → K(D\_n) → R\_n → 0. A direct sum would mean K ≅ subgroup ⊕ quotient; an extension allows K to be 'glued' differently.

Test (PIV-1, `split.py`): compare the elementary divisors of K(D\_n), computed with FLINT's Smith normal form, against subgroup ⊕ quotient, for all composite n in \[10, 70\].

| Outcome | Count |
| --- | --- |
| Split (K ≅ subgroup ⊕ quotient) | 44 of 45 |
| **Non-split** | **1 of 45 (n = 54)** |

At n = 54 the 2-part of K is ℤ/8 ⊕ ℤ/256. Subgroup ⊕ quotient would give ℤ/16 ⊕ ℤ/128: same order 2¹¹, different group. So statements in sections 16–18 about the forced 'part' of K mean a subgroup in an extension, not a direct summand. Orders and p-ranks of the subgroup bound those of K; the full group structure needs the extension data.

**Correction (Part V).** The 44-of-45 figure holds only for n ≤ 70. With a faster exact test (p-adic valuations of FLINT invariant factors at primes dividing gcd(|Sub|, |R|)), non-splitting is **common** at larger n: 87 of 168 composite n in \[10, 220\] fail to split, at the primes 2 (64 cases), 3 (38) and 5 (17). Every case with gcd(|Sub|, |R|) = 1 splits, as the splitting theorem requires. The faster test reproduces the old result exactly on n ≤ 70.

### Large prime factors are not evidence of randomness

The huge primes in det Q\_n (PIII-2, PIII-3) show only that the residual is **not a product of the known forced factors**: the Jacobian is not fully determined by twin structure, unlike the Sierpiński case. Any structured but complicated integer sequence would show the same. In sections 17–18 the word 'generic' meant exactly this and nothing statistical.

### What the p-rank data can and cannot show

For large p the Wood law gives P(rank = 0) = ∏(1 − p^{−(2k+1)}) ≈ 1 − 1/p − 1/p³. The naive model 'det is a random integer mod p' gives 1 − 1/p. These differ by about p^{−3}, so 84 samples cannot tell them apart.

Out-of-sample data (84 random composite n in \[1000, 2600\]):

| p | Rank-0 count | Exact 95% CI | W\_p(0) | log-LR, Wood vs naive |
| --- | --- | --- | --- | --- |
| 13 | 79/84 | \[0.867, 0.980\] | 0.9227 | −0.009 |
| 17 | 82/84 | \[0.917, 0.997\] | 0.9410 | −0.010 |
| 19 | 73/84 | **\[0.778, 0.933\]** | **0.9472** | +0.018 |
| 23 | 78/84 | \[0.851, 0.973\] | 0.9564 | +0.004 |
| 29 | 82/84 | \[0.917, 0.997\] | 0.9655 | −0.001 |
| 31 | 83/84 | \[0.935, 1.000\] | 0.9677 | −0.002 |

**Corrected conclusions:**

1. The 'Wood-law match' for p ≥ 13 is really 'p divides det Q\_n at about the rate 1/p'. That is consistent with Cohen–Lenstra, but equally with almost any non-degenerate model. The distinctive Cohen–Lenstra predictions (rank ≥ 2 at rate about p^{−3}; independence across primes; the full Sylow distribution) were never tested with adequate power.
2. **C* is statistically rejected at p = 19:*\* 73/84 against 0.947, exact binomial p = 0.0047, below the Bonferroni threshold 0.0083 for six primes. My pre-declared criterion (|ΔP(0)| > 0.08) was too lenient and called it a pass. Both verdicts are recorded; the proper test governs.
3. A real randomness test needs either small p, where Cohen–Lenstra and naive models differ by about 1/p², but where deterministic modes intrude; or many more samples with decorrelated n; or moment tests (E|Sur(R\_n, G)| for small groups G).

## 20. TwinReduce: a general algorithm, benchmarked against FLINT

T-F generalizes to a reusable algorithm (TwinReduce) for any integer matrix with twin structure. For exact spanning-tree counts it beats FLINT by 9–12× on arithmetic graphs and by up to 640× on twin-rich graphs. It is slower on twin-free graphs, gains little for mod-p ranks, and my Python implementation can use far more memory.

### Theorem T-F' (twins that touch each other)

Allow an identical coupling W between every pair of twins. Then

```latex
0 \to \operatorname{coker}(B-W)^{\,r-1} \to \operatorname{coker} S \to \operatorname{coker} Q \to 0, \qquad Q = \begin{pmatrix} A & E \\ rF & B+(r-1)W \end{pmatrix}.
```

*Proof:* as for T-F, using Σ\_{j≠i} y\_j = z − y\_i. Twin i's rows become F x + W z + (B − W) w\_i, and the summed rows become r F x + (B + (r−1)W) z, again lower block-triangular. Symmetry is not used, so the step can be iterated. ∎

**Consequences for computation:**

- **Exact:** det S = ±det(B−W)^{r−1}·det Q.
- **Exact when p ∤ det(B−W):** rank\_p coker S = rank\_p coker Q, since the lower-right block is invertible mod p.
- **Otherwise:** bounds only. The full group needs the extension data (section 19).

**Algorithm** (`twinreduce.py`): repeatedly hash each vertex's off-diagonal row and column to find open twins (W = 0; contribute ℤ/d) and closed twins (W = w; contribute ℤ/(d − w)). Collapse each class to one vertex with rows scaled by r. Block twins (e.g. prime fibres) can be supplied as families; automatic block-twin detection is not implemented. The determinant identity was verified on divisor, coprime, hyperbola, Erdős–Rényi and Sierpiński graphs.

### Benchmark setup

- **Baseline:** FLINT 0.9 (python-flint) dense exact determinant (`fmpz_mat.det`) and rank mod p = 1000003 (`nmod_mat.rank`).
- **Pipeline:** TwinReduce in pure Python, then the same FLINT calls on Q.
- **Measurements:** one process per run (`bench1.py`); time and peak resident memory; timeout 900–1500 s.
- **Bug disclosed:** the first grid crashed on determinants over 4,300 digits (Python's string-conversion limit), for both methods. Those cases were rerun after the fix.

### Exact spanning-tree count (determinant)

| Graph | n | \|Q\| / size | FLINT time | TwinReduce time | Speedup | Memory FLINT / TR (MB) |
| --- | --- | --- | --- | --- | --- | --- |
| Divisor | 500 | 0.72 | 0.42 s | 0.48 s | 0.9× | 56 / 90 |
| Divisor | 1000 | 0.67 | 4.6 s | 1.1 s | 4.1× | 90 / 115 |
| Divisor | 2000 | 0.66 | 68.3 s | 7.4 s | 9.2× | 227 / 207 |
| Divisor | 3000 | 0.64 | 314 s | 32.0 s | 9.8× | 457 / 356 |
| Divisor | 5000 | 0.63 | not run (est. > 2000 s) | 168 s | — | — / 759 |
| Coprime | 1000 | 0.54 | 35.3 s | 4.0 s | 8.9× | 91 / 432 |
| Coprime | 2000 | 0.54 | 491 s | 40.4 s | 12.2× | 228 / 1786 |
| Hyperbola | 1000 | 0.060 | 6.6 s | 0.074 s | 89× | 91 / 65 |
| Hyperbola | 2000 | 0.043 | 93.6 s | 0.34 s | 272× | 228 / 118 |
| Hyperbola | 3000 | 0.035 | 409 s | 0.64 s | 640× | 457 / 203 |
| Hyperbola | 6000 | 0.025 | not run | 2.0 s | — | — / 640 |
| Erdős–Rényi G(n, ½) | 1000 | 1.00 | 2.5 s | 3.9 s | 0.65× | 93 / 272 |
| Erdős–Rényi G(n, ½) | 2000 | 1.00 | 27.9 s | 33.4 s | 0.83× | 228 / 824 |
| Sierpiński SG\_6 | 1094 | 1.00 | 16.5 s | 15.6 s | 1.06× (tie) | 133 / 146 |
| Sierpiński SG\_7 | 3281 | 1.00 | > 900 s | > 900 s | — | — |

### Rank mod p = 1000003 (exact in every case: p divided no forced factor)

| Graph, n | FLINT | TwinReduce | Speedup |
| --- | --- | --- | --- |
| Divisor, 500 | 0.08 s | 0.40 s | 0.19× |
| Divisor, 3000 | 5.96 s | 3.67 s | 1.6× |
| Coprime, 2000 | 1.87 s | 12.3 s | 0.15× |
| Hyperbola, 3000 | 5.21 s | 0.56 s | 9.4× |
| Erdős–Rényi, 2000 | 1.46 s | 5.30 s | 0.28× |
| Sierpiński SG\_7 | 6.29 s | 9.25 s | 0.68× |

### Reading the numbers

- **Decomposition overhead** (the reduction step alone): 0.3–3 s for divisor and hyperbola graphs, 4.2 s for Erdős–Rényi at n = 2000, and 12.2 s for the coprime graph at n = 2000 (dense rows). It is pure Python and scales with the number of nonzeros.
- **Why determinants gain more than ranks:** multimodular determinant cost grows roughly like size⁴ (size³ per prime times a prime count proportional to digits). Shrinking to 64% of the size therefore saves about 6× even before any digit savings. FLINT's modular rank is a single elimination, so the reduction overhead dominates.
- **Memory:** the Python dictionaries cost up to 8× FLINT's dense matrices on dense graphs (1,786 vs 228 MB, coprime n = 2000). This is an implementation artifact, not inherent to the method; a C implementation on sparse rows would remove it.
- **Maximum tractable size within about 300 s for an exact count:** divisor graph about 3,000 with FLINT vs above 5,000 with TwinReduce (168 s at 5,000); hyperbola about 2,500 vs above 6,000 (2 s at 6,000; the limit there is building the dense input, not the reduction).

### Caveats on the comparison

- Only dense FLINT was benchmarked. Sparse black-box methods (Wiedemann-type, as in LinBox) were not available here and might narrow the gaps.
- Twin-rich graphs such as threshold and hyperbola graphs already have closed-form theory (Merris; Christianson–Reiner). The 640× shows that the algorithm finds that structure automatically, not that the structure was unknown.

### Pre-registered outcomes

| ID | Prediction | Outcome |
| --- | --- | --- |
| PIV-2 | \|Q\_n\| / n ∈ \[0.30, 0.50\] | **Failed**: 0.63–0.67. I mis-estimated the core: one representative fibre per class, plus many classes with r\_m = 1, keeps far more vertices than predicted |
| PIV-3 | Divisor-graph det speedup 5–40× at n ≈ 2000 | **Held** (9.2×) |
| PIV-4 | Twin-free controls: pipeline slower | **Held for Erdős–Rényi** (0.65–0.83×); **Sierpiński: tie** for det (1.06×), slower for rank (0.68×) |
| PIV-5 | Hyperbola: size below 5%, speedup above 100× at n ≈ 2000 | **Held** (4.3%, 272×) |
| PIV-6 | Nonzero reduction on at least 2 of the tested families; about zero on Erdős–Rényi | **Held** (coprime, hyperbola, divisor; Erdős–Rényi 0%). Complete multipartite graphs were not tested |

## 21. Verdict: which directions are worth pursuing

The results split the program three ways. The **structural theory** is worth finishing and writing up. The **randomness program** is not worth pursuing in its current form: its evidence was weaker than I had claimed. The **computational tool** is real but niche, worth a lean C implementation only if someone needs exact counts on twin-heavy graphs.

| Direction | Evidence after Part IV | Decision |
| --- | --- | --- |
| Structural theory: Lemma R, Theorem O, T-F/T-F', Mersenne nesting, eventual divisibility of g\_m | Proved; T-F predicted exact multiplicities of 8- and 15-digit primes; extension shown non-split in 1 of 45 cases | **Pursue**: consolidate into a self-contained write-up ('twin factorization and Mersenne torsion in Jacobians of divisibility graphs') |
| Randomness of the residual (C1 → C\*) | C1 false; C\* fails at p = 7 and is rejected at p = 19 (p = 0.0047); for other p ≥ 13 the data cannot distinguish Cohen–Lenstra from the trivial 1/p model | **Stop in current form**. Restart only with moment tests, decorrelated samples at least 10× larger, and a model of deterministic modes |
| TwinReduce as a tool | 9–12× for exact counts on arithmetic graphs, 89–640× on twin-rich graphs; slower on twin-free graphs; little gain for mod-p ranks; Python memory overhead up to 8× | **Niche**. Worth a sparse C implementation only for a concrete use case; automatic block-twin detection is the missing piece for generality |

### What changed my mind

- The 'randomness' result reduced to a 1/p divisibility rate, which almost any model predicts.
- p = 19 rejected C\* once tested properly; the pre-declared threshold had been too lenient.
- The predicted size reduction (PIV-2) was badly wrong (0.64, not 0.30–0.50). The speedups held only because determinant cost grows faster than cubically.

### Next move

Consolidate the structural results. Two strengthenings would make them stand on their own:

1. Determine the extension class: when exactly does K(D\_n) split? The n = 54 case is the place to start.
2. Extend T-F to the Mersenne core modes, which are not twins but have cycle-space structure, so that a candidate for a 'purely residual' group exists before any randomness claim is revisited.

## 22. Part V: consolidated research package

The structural results are written up as a formal paper with full proofs, the software is consolidated into a tested package, and everything ships in one archive with the earlier experiment records. No new predictions were pre-registered in Part V; the splitting survey is exploratory and is labeled as such.

### New mathematics in Part V

- **Splitting theorem (Theorem S).**
  - (a) By Miyata's theorem, the twin extension splits if and only if K ≅ Sub ⊕ R as abstract groups, so the invariant-factor comparison is an exact splitting test.
  - (b) It can fail to split only at primes dividing gcd(|Sub|, |R|), because Ext(ℤ/a, ℤ/b) = ℤ/gcd(a, b).
- **Survey.** For composite n ≤ 220: all 30 gcd = 1 cases split, and 87 of 138 gcd > 1 cases do not. Typically the forced ℤ/16 from g\_4 = 2⁴·11 is glued into the residual 2-part, e.g. n = 54: ℤ/16 by ℤ/128 gives ℤ/8 ⊕ ℤ/256.

### Package contents

| Item | Contents |
| --- | --- |
| Paper (`paper/divjac.pdf`, LaTeX source) | 6 pages: theorems with proofs, computation, negative results, pre-registration ledger, references |
| `divjac` Python package | Graph builders (divisor, F\_q\[x\], ℤ\[i\], coprime, hyperbola, random, Sierpiński), fibre structure, TwinReduce (T-F, T-F'), FLINT invariants, exact splitting test, command-line tool |
| Test suite | 15 tests, one per exact statement (factorization identities, Lemma R, Theorem 3 for p = 3, P1, twin-exponent law, non-split n = 54, gcd ⇒ split); all pass in about 1 s |
| `archive/` | All Part I–IV scripts, raw data, benchmark logs, and freeze records with SHA-256 hashes |

### Revision 2: second critique by Luma

All three technical points in Luma's second critique were valid, and all are now fixed.

| Issue | Assessment | Action |
| --- | --- | --- |
| Theorem 5.5 (3-rank growth, Theorem 4 in section 4) used log n where the prime count in (n/(m+1), n/m\] is ≈ n/(m(m+1) log(n/m)) | **Valid**: the stated equality is false for m near n^{1/4} (ratio → 4/3). The bound survives because log(n/m) ≤ log n gives an inequality in the right direction | Proof rewritten with ≥, explicit control of the − 1 terms (O(n/log n) and O(n^{1/2})), and (r\_1(m) − 1)⁺; statement unchanged |
| Block-twin validation checked only outgoing (row) couplings | **Valid**: for nonsymmetric matrices an invalid block passed, and the unchecked reduction gives a wrong determinant (now a regression test) | Validation checks rows and columns; 17 tests pass |
| Splitting at every prime p ∤ r via constant / zero-sum decomposition over ℤ\_(p) | **Valid and stronger**: over ℤ\_(p) the matrix becomes block-diagonal with blocks Q (up to a unit rescaling) and I\_{r−1} ⊗ (B − W) | Added as Theorem 3.4(c) with proof, plus Corollary 3.5: for D\_n, non-splitting at p requires a class m with p \| r\_m and p \| g\_m |
| Miyata citation | Confirmed by Luma | No change |

**Check of Corollary 3.5:** 0 violations among all 119 non-split (n, p) pairs for n ≤ 220. The corollary permits 144 pairs, of which 119 are non-split, far sharper than the gcd criterion. The survey data predate the corollary, so this is a consistency check, not a blind test; the corollary itself is proved.

Example: at n = 54 the class m = 4 has r\_4 = 2 (primes 11, 13) and g\_4 = 2⁴·11, so 2 is permitted, and the extension does fail to split at 2.

## 23. Revision 2 frozen as the formal review candidate

Revision 2 is frozen as of 2026-12-06. Its files are fixed by a SHA-256 manifest of 104 entries, and the archive `review_candidate_rev2.zip` has hash `81d52b6f1b198286b283c0dbe77a3a0d3859b70b49bd0333dc7c44f6421f83eb`. Errors found in review go into a separate errata file that references the freeze. New mathematics goes into separate branches, so the candidate under review stays fixed.

| Branch | Question | Status |
| --- | --- | --- |
| A: extension classes | Exactly when does the twin extension split? Explain the 25 (n, p) pairs that Corollary 3.5 permits but that still split | Opened, not started |
| B: Mersenne core modes | A T-F analogue for the non-twin, cycle-space structure behind the growing 3- and 7-ranks | Opened, not started |
| C: randomness, done properly | Moment tests, decorrelated samples, logarithmic density, after removing all deterministic modes | Opened, not started |

Each branch will keep the same rules as the main investigation: predictions frozen and hashed before computation, failures recorded.

## 9. Literature references

These are the pages actually opened or returned by search during the investigation. The novelty search was a handful of web searches, not a systematic review; no sandpile-group work on the divisor graph of {1, …, n} was found.

**Sandpile groups and random-matrix laws**

- M. M. Wood, [The distribution of sandpile groups of random graphs](https://arxiv.org/pdf/1402.5149.pdf). Source of the W\_p law used throughout.
- A. Mészáros, [The distribution of sandpile groups of random regular graphs](https://arxiv.org/abs/1806.03736v1).
- Fulman, Kaplan, Singhal, Warnaar, [Sandpile groups of random bipartite graphs](https://people.smp.uq.edu.au/OleWarnaar/pubs/Sandpile.pdf).
- [The Distribution of Sandpile Groups of Random Graphs with their Pairings](https://arxiv.org/pdf/2311.07078).
- Munier and Shnidman, [Sandpile groups of supersingular isogeny graphs](https://arxiv.org/abs/2111.10389). An arithmetic family that does *not* follow naive Cohen–Lenstra.
- Glass and Kaplan, [Chip-firing games and critical groups](https://arxiv.org/pdf/1908.04395). Background.
- Christianson and Reiner, [The critical group of a threshold graph](https://hans.unc.edu/wp-content/uploads/sites/1917/2011/11/threshold.pdf). Explains the hyperbola-graph boundary case.

**Genus theory and Gerth's correction (the main precedent for symmetry removal)**

- A. Smith, [2^∞-Selmer groups, 2^∞-class groups, and Goldfeld's conjecture](https://arxiv.org/abs/1702.02325v1).
- [On the distribution of Cl(K)\[ℓ^∞\] for degree ℓ cyclic fields](https://arxiv.org/pdf/1812.06884). Summarizes Gerth's modification and the Fouvry–Klüners and Smith results.
- [Higher genus theory](https://arxiv.org/pdf/1909.13871). Frames Gerth as isolating the random part from the explicit part.
- [On the p-rank of class groups of p-extensions](https://arxiv.org/pdf/2212.09888).
- Jones and McLeman, [Cohen–Lenstra–Gerth heuristics via automorphism counts](https://arxiv.org/pdf/1712.10080).

**Divisor graphs and arithmetic matrices**

- Merzel, Mináč, Nguyen, Tân, [On divisibility relation graphs](https://arxiv.org/html/2507.06873v1). Surveys the divisor graph on {1, …, n} (paths, primitive sets, cliques); no sandpile results.
- D. Zagier, appendix in [The coprime quantum chain](https://arxiv.org/pdf/1701.02317): eigenvalues of the coprimality matrix. Showed candidate C2 was not new.
- [Redheffer matrix](https://en.wikipedia.com/wiki/Redheffer_matrix); J. Kline, [Unital sums of the Möbius and Mertens functions](https://cs.uwaterloo.ca/journals/JIS/VOL23/Kline/kline4.pdf); J.-P. Cardinal, [Symmetric matrices related to the Mertens function](https://ar5iv.labs.arxiv.org/html/0811.3701). Context for C2.

**Standard facts used in proofs (from memory, not re-sourced here)**

- The prime number theorem in short intervals \[x, x + x^{7/12+ε}\] (Huxley).
- The Ramanujan prime R\_2 = 11: (x/2, x\] contains at least two primes for x ≥ 11.
- Merris's theorem on Laplacian spectra of threshold graphs.

**Added in Part II**

- Kaiser, Sava-Huss, Wang, [Abelian sandpiles on Sierpiński gasket graphs](https://arxiv.org/abs/2209.03169). Recursive description of the Sierpiński sandpile group.
- Chang, Chen (and Yang), [Spanning trees on the Sierpinski gasket](https://arxiv.org/abs/cond-mat/0609453); the closed formula is restated in Anema, [Counting spanning trees on fractal graphs](https://arxiv.org/pdf/1211.7341), with a spectral-decimation proof in [arXiv:1602.01996](https://arxiv.org/pdf/1602.01996).
- Reiner and Tseng, [Critical groups of covering, voltage, and signed graphs](https://arxiv.org/abs/1301.2977).
- Ingram and Silverman, [Primitive divisors in arithmetic dynamics](https://arxiv.org/pdf/0707.2505.pdf); Silverman, [Primitive divisors, dynamical Zsigmondy sets, and Vojta's conjecture](https://arxiv.org/pdf/1209.3491.pdf); Laishram, Rout, Yadav, [Primitive prime divisors in the forward orbit of a polynomial](https://arxiv.org/pdf/2502.02600) (states Rice's preperiodic theorem and Bang–Zsigmondy).

## 10. Source code and data appendix

The complete bundle, 48 files covering every script, the raw rank outputs and the hashed freeze records, is in `divisor_sandpile_investigation.zip`, delivered alongside this doc. Below are the core programs and the full validation dataset.

### File index

| Path in bundle | Purpose |
| --- | --- |
| records/FROZEN\_CONJECTURE.md (+ .sha256) | Conjecture C as frozen, 17:12 UTC |
| records/HYPOTHESES\_POST\_FREEZE.md (+ .sha256) | P1, H1, H2 hashed before validation; outcome and H4 appended after |
| code/exp1.py | Exact Smith normal forms and spanning-tree counts, n ≤ 24 |
| code/exp2.py, analyze.py | Pre-freeze p-ranks (Python) and the falsification of C3 |
| code/rankp.c | Fast corank of M\_n mod p (validation) |
| code/nest.py | The family A\_m^(c); nested-twin lemma checks |
| code/sigma.py | Computes σ\_p(n) |
| code/thm3.py | Eventual divisibility of g\_m |
| code/anom.py, p1corr.py, p3.py, p3vec.py | Anomaly analysis (section 6) |
| code/general.py, coprime2.py | Coprime and hyperbola graphs (section 7) |
| code/validate.py, h4.py | Validation analysis and the H4 test |
| data/ranks\_*.json, r1113\_*.json | Pre-freeze p-ranks |
| data/outA.txt, outB.txt, validation\_results.json | Raw validation ranks and δ values |

### rankp.c: corank of M\_n over F\_p

```c
// corank over F_p of M_n = L(H_n)+I (divisor graph on 2..n). usage: rankp n p1 p2 ...
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static uint32_t inv(uint32_t a,uint32_t p){int64_t t=0,nt=1,r=p,nr=a;while(nr){int64_t q=r/nr,x;x=t-q*nt;t=nt;nt=x;x=r-q*nr;r=nr;nr=x;}return (uint32_t)((t%(int64_t)p+p)%p);}
int main(int argc,char**argv){int n=atoi(argv[1]);int m=n-1;
 int32_t *base=calloc((size_t)m*m,4);
 for(int i=2;i<=n;i++)for(int j=2*i;j<=n;j+=i){base[(i-2)*m+(j-2)]=-1;base[(j-2)*m+(i-2)]=-1;}
 for(int i=0;i<m;i++){int d=0;for(int j=0;j<m;j++)if(base[i*m+j])d++;base[i*m+i]=d+1;}
 uint32_t *A=malloc((size_t)m*m*4);
 printf("%d",n);
 for(int a=2;a<argc;a++){uint32_t p=atoi(argv[a]);
  for(size_t k=0;k<(size_t)m*m;k++){int32_t v=base[k]%(int32_t)p;if(v<0)v+=p;A[k]=v;}
  int r=0;
  for(int c=0;c<m&&r<m;c++){int piv=-1;for(int i=r;i<m;i++)if(A[(size_t)i*m+c]){piv=i;break;}
   if(piv<0)continue;
   if(piv!=r)for(int j=0;j<m;j++){uint32_t t=A[(size_t)r*m+j];A[(size_t)r*m+j]=A[(size_t)piv*m+j];A[(size_t)piv*m+j]=t;}
   uint32_t iv=inv(A[(size_t)r*m+c],p);uint32_t*R=A+(size_t)r*m;
   for(int j=c;j<m;j++)R[j]=(uint64_t)R[j]*iv%p;
   for(int i=r+1;i<m;i++){uint32_t f=A[(size_t)i*m+c];if(!f)continue;uint32_t g=p-f;uint32_t*Q=A+(size_t)i*m;
    for(int j=c;j<m;j++)Q[j]=(Q[j]+(uint64_t)g*R[j])%p;}
   r++;}
  printf(" %d",m-r);}
 printf("\n");return 0;}
```

### nest.py: the matrices A\_m^(c) and fibre classes

```python
import numpy as np
from math import isqrt
from sympy import primerange
from rk import rank_p
def dcount(k): return sum(1 for i in range(1,isqrt(k)+1) if k%i==0 for _ in ((1,) if i*i==k else (1,1)))
def A(m,c):
    M=np.zeros((m,m),dtype=np.int64)
    for i in range(1,m+1):
        for j in range(2*i,m+1,i): M[i-1,j-1]=M[j-1,i-1]=-1
    deg=-M.sum(1)
    M[np.diag_indices(m)]=deg+c*np.array([dcount(j) for j in range(1,m+1)])
    return M
def classes(m):
    r={}
    for l in primerange(isqrt(m)+1,m+1): r[m//l]=r.get(m//l,0)+1
    return r
```

### sigma.py: the symmetry rank σ\_p(n)

```python
import numpy as np
from math import isqrt
from functools import lru_cache
from sympy import primerange
from nsp import nullspace_p
from rk import rank_p
from nest import A
MAXM=60
def E(m):
    X=np.zeros((MAXM+1,m),dtype=np.int64)
    for j in range(1,m+1):
        for d in range(2,j+1):
            if j%d==0: X[d,j-1]=-1
    return X
@lru_cache(None)
def leak(m,p):
    _,B=nullspace_p(A(m,1),p)
    if not B: return 0,None
    L=np.stack([(E(m)@y)%p for y in B],axis=1)
    return len(B),L
def sigma(n,p):
    r={}
    for q in primerange(isqrt(n)+1,n+1): r[n//q]=r.get(n//q,0)+1
    tot=sum(c*leak(m,p)[0] for m,c in r.items())
    mats=[leak(m,p)[1] for m in r if leak(m,p)[0]]
    rk=rank_p(np.hstack(mats).T.copy(),p) if mats else 0
    return tot-rk
```

### Validation dataset (84 composite n, ranks and frozen δ)

```csv
n,rank_2,rank_3,rank_5,rank_7,rank_11,rank_13,rank_17,rank_19,rank_23,rank_29,rank_31,delta_2,delta_3,delta_5,delta_7,delta_11,delta_13,delta_17,delta_19,delta_23,delta_29,delta_31
1003,17,58,34,14,8,0,0,0,0,0,0,1,8,0,0,0,0,0,0,0,0,0
1046,17,55,36,13,10,0,0,0,0,2,0,1,6,0,0,1,0,0,0,0,0,0
1056,17,55,36,13,10,0,0,0,0,3,0,0,5,1,0,1,0,0,0,0,1,0
1064,18,57,32,14,10,0,0,0,0,2,0,2,5,0,0,1,0,0,0,0,0,0
1074,18,55,32,15,11,0,0,1,0,2,0,2,6,0,0,1,0,0,1,0,0,0
1125,19,55,31,13,13,0,0,0,0,2,0,1,6,0,0,1,0,0,0,0,0,0
1131,21,55,32,13,13,0,0,1,0,3,0,3,6,0,0,1,0,0,1,0,0,0
1136,20,55,32,14,13,0,0,0,0,2,0,1,5,0,1,1,0,0,0,0,0,0
1141,19,58,31,13,13,0,0,0,0,2,0,1,5,0,0,1,0,0,0,0,0,0
1162,16,61,34,14,12,0,1,0,0,2,0,0,6,0,0,1,0,0,0,0,0,0
1166,17,62,34,14,12,0,1,0,0,2,0,0,6,0,0,1,0,0,0,0,0,0
1173,20,61,32,15,13,0,1,0,1,2,0,1,4,0,0,1,0,0,0,1,0,0
1180,20,61,35,15,12,0,0,0,0,1,0,1,4,1,0,1,0,0,0,0,0,0
1214,19,70,37,18,13,0,0,0,0,0,0,1,6,0,1,3,0,0,0,0,0,0
1239,21,68,40,19,14,0,0,0,0,0,0,1,6,0,1,2,0,0,0,0,0,0
1248,24,69,41,18,14,0,0,0,0,0,0,2,6,0,1,2,0,0,0,0,0,0
1271,22,71,40,17,15,0,0,0,0,0,0,1,5,1,1,2,0,0,0,0,0,0
1280,22,74,38,16,14,1,0,0,0,0,0,2,6,0,0,1,1,0,0,0,0,0
1285,23,74,39,18,14,0,0,0,0,0,0,0,5,0,1,1,0,0,0,0,0,0
1325,27,74,41,19,15,1,0,0,0,1,0,2,4,0,0,1,1,0,0,0,0,0
1339,28,76,41,20,15,0,0,0,0,1,0,3,3,0,0,1,0,0,0,0,0,0
1359,28,81,43,20,14,0,0,0,0,1,0,3,3,1,0,1,0,0,0,0,0,0
1391,24,82,41,21,15,0,1,0,0,3,0,0,6,0,0,1,0,0,0,0,0,0
1410,25,86,41,21,15,0,1,0,0,2,0,1,8,0,0,1,0,0,0,0,0,0
1438,26,86,45,19,14,0,0,0,0,2,0,1,7,1,0,1,0,0,0,0,0,0
1466,27,89,47,21,12,0,0,0,0,1,1,3,8,0,1,1,0,0,0,0,0,1
1474,26,91,48,21,13,0,0,0,0,1,0,0,8,0,1,1,0,0,0,0,0,0
1482,24,91,47,20,13,0,0,0,1,1,0,0,8,0,0,1,0,0,0,1,0,0
1485,25,92,47,20,13,0,0,0,1,1,0,1,9,0,0,1,0,0,0,1,0,0
1545,25,90,47,20,13,1,0,1,0,1,0,1,7,0,0,0,1,0,1,0,0,0
1584,25,93,47,22,13,0,0,0,0,2,0,0,10,0,0,1,0,0,0,0,0,0
1638,27,92,49,21,14,0,0,0,0,3,0,1,9,0,0,0,0,0,0,0,0,0
1639,27,93,49,21,14,0,0,1,0,2,0,1,9,0,0,0,0,0,1,0,0,0
1646,31,98,50,23,15,0,1,0,0,2,0,4,12,0,0,0,0,1,0,0,0,0
1655,26,99,51,23,14,0,0,0,0,2,0,1,10,0,1,0,0,0,0,0,0,0
1700,30,96,51,24,17,0,0,0,1,2,0,2,13,0,1,1,0,0,0,1,0,0
1708,30,99,53,25,17,0,0,0,0,2,0,1,12,0,2,1,0,0,0,0,0,0
1732,32,101,56,25,19,0,0,0,0,2,0,2,12,2,2,1,0,0,0,0,0,0
1737,30,105,55,25,18,0,0,0,0,2,0,0,14,0,2,1,0,0,0,0,0,0
1756,31,107,57,25,18,0,0,0,0,2,0,0,13,0,3,1,0,0,0,0,0,0
1763,31,109,57,25,18,0,0,0,0,2,0,1,14,0,2,1,0,0,0,0,0,0
1773,32,109,59,25,19,0,0,0,0,2,0,2,14,0,3,2,0,0,0,0,0,0
1826,35,112,56,27,19,0,0,1,0,3,0,3,13,0,2,1,0,0,0,0,0,0
1837,35,114,55,27,19,0,0,1,0,2,0,2,14,0,2,1,0,0,0,0,0,0
1843,34,115,55,28,19,0,0,1,0,2,0,2,13,0,2,1,0,0,0,0,0,0
1899,35,122,57,26,20,0,0,0,0,2,0,1,18,0,1,1,0,0,0,0,0,0
1919,31,119,57,26,20,0,1,0,0,2,0,0,16,0,2,1,0,0,0,0,0,0
1920,33,119,58,25,20,0,1,0,0,2,0,2,16,1,1,1,0,0,0,0,0,0
1942,33,127,55,27,19,0,0,1,0,3,0,2,20,0,1,1,0,0,1,0,0,0
1948,32,129,55,27,18,0,0,0,0,3,0,1,22,1,2,1,0,0,0,0,0,0
1953,33,127,55,26,18,0,0,0,0,3,0,2,20,1,1,1,0,0,0,0,0,0
2016,38,128,54,26,21,0,1,0,0,3,0,1,17,1,0,0,0,0,0,0,0,0
2045,38,134,59,27,21,0,1,0,0,3,0,1,18,0,1,0,0,0,0,0,0,0
2074,41,137,59,29,21,0,1,0,0,3,0,3,17,0,1,0,0,0,0,0,0,0
2103,41,137,63,30,22,0,1,0,0,2,0,2,18,0,1,0,0,0,0,0,0,0
2108,40,138,63,29,21,0,1,0,0,2,0,1,18,0,0,0,0,0,0,0,0,0
2117,39,136,62,30,20,0,1,1,0,3,0,1,17,1,1,0,0,0,1,0,0,0
2121,38,137,62,28,20,0,1,0,0,3,0,1,18,0,0,0,0,0,0,0,0,0
2127,39,138,64,29,20,0,1,0,0,2,0,3,17,1,0,0,0,0,0,0,0,0
2138,37,138,64,29,21,1,1,1,0,2,0,2,18,0,0,1,1,0,1,0,0,0
2182,40,147,68,31,21,0,0,0,1,1,0,1,19,1,1,1,0,0,0,1,0,0
2198,43,150,68,31,20,0,0,0,0,0,0,2,20,0,1,1,0,0,0,0,0,0
2212,44,151,68,31,19,0,0,0,0,0,0,4,26,0,0,0,0,0,0,0,0,0
2214,43,150,68,32,19,0,0,0,0,0,0,3,25,0,1,0,0,0,0,0,0,0
2217,42,152,68,32,18,0,0,0,0,0,0,2,25,1,0,0,0,0,0,0,0,0
2236,43,152,68,32,19,0,0,1,0,1,0,3,26,1,0,0,0,0,1,0,0,0
2241,42,150,69,32,19,0,0,2,0,1,0,3,25,1,0,0,0,0,2,0,0,0
2284,42,150,68,31,21,1,1,0,0,2,0,3,24,0,0,1,0,1,0,0,0,0
2286,40,151,67,31,19,1,0,0,0,2,0,2,24,0,0,0,0,0,0,0,0,0
2294,41,150,67,32,20,1,0,0,0,3,0,1,24,2,0,0,0,0,0,0,0,0
2345,43,157,69,33,19,0,0,0,0,3,0,1,24,0,1,1,0,0,0,0,0,0
2394,47,156,72,35,24,0,0,1,0,4,0,3,23,1,1,1,0,0,1,0,0,0
2406,47,153,74,33,25,1,0,1,0,5,0,3,22,1,1,1,0,0,1,0,1,0
2493,48,170,73,36,28,1,1,0,0,4,0,1,25,0,2,2,0,0,0,0,0,0
2496,50,170,73,36,27,2,1,0,0,4,0,3,24,0,2,2,1,0,0,0,0,0
2509,48,174,75,36,26,0,1,0,0,3,0,2,24,1,3,2,0,0,0,0,0,0
2511,48,173,73,36,26,0,1,0,0,4,0,2,25,0,3,2,0,0,0,0,0,0
2512,47,172,73,36,26,0,1,0,0,4,0,1,24,0,2,2,0,0,0,0,0,0
2520,47,175,73,36,24,0,1,0,0,3,0,2,24,0,1,1,0,0,0,0,0,0
2541,44,174,74,35,24,0,0,0,0,3,0,1,24,1,1,1,0,0,0,0,0,0
2544,44,174,74,35,24,0,0,0,0,3,0,1,24,1,1,1,0,0,0,0,0,0
2571,47,179,76,34,24,0,0,0,1,3,0,2,23,0,1,1,0,0,0,1,0,0
2572,50,178,76,33,25,0,0,0,0,3,0,4,23,0,1,1,0,0,0,0,0,0
2588,48,178,78,32,26,0,0,1,0,3,0,3,22,0,1,1,0,0,0,0,0,0
```
