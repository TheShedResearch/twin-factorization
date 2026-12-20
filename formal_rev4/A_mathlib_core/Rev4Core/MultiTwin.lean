import Rev4Core.Weighted

/-!
Revision 4 CANDIDATE (experimental; not part of frozen Revision 3).

**Several twin families at once.** An abstract form of the mechanism behind Theorem 4.2 for all
prime classes simultaneously. A square matrix `M` on `ι` contains, for each family `k : K`, pairwise
uncoupled copies (indexed by `ρ k`) of a block `B k`; blocks of different families are uncoupled;
and every vertex outside all copies is coupled identically to the copies of each family.
Fix a base copy `b k` in each family. Then:

* `MultiTwin.dvec_mulVec`: the "difference" vectors are compatible with `M` (over any commutative ring);
* `MultiTwin.forced_kernel` / `MultiTwin.corank_bound` (over a field): kernel vectors of the blocks
  give independent kernel vectors of `M`, so
  `∑ₖ (|ρ k| - 1) · dim ker (B k) ≤ dim ker M`;
* `MultiTwin.detect` and `MultiTwin.multi_twin_subgroup` (over `ℤ`, `det M ≠ 0`): the direct sum
  `⨁ₖ coker(B k)^(|ρ k| - 1)` embeds in `coker M`.

The proof of `detect` is a direct averaging argument (written for this file); it does not iterate the
single-family factorization, which would only give a filtration, not a direct sum.
Written by Claude Opus 5.5, 2026-12-06/07. Lean v4.37.0-rc2, Mathlib e47bb54. Standard axioms only.
-/

open Matrix Finset

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace MultiTwin

variable {R : Type*} [CommRing R]
variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Fintype K] [DecidableEq K]
variable {ρ : K → Type*} [∀ k, Fintype (ρ k)] [∀ k, DecidableEq (ρ k)]
variable {α : K → Type*} [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)]

/-- Values of a difference vector on the copies: copy `i ≠ b k` carries `y k i`, the base copy carries
minus their sum. -/
def val (b : ∀ k, ρ k) (y : ∀ k, {i : ρ k // i ≠ b k} → α k → R) : (Σ k, ρ k × α k) → R :=
  fun t => if h : t.2.1 = b t.1 then -(∑ j, y t.1 j t.2.2) else y t.1 ⟨t.2.1, h⟩ t.2.2

/-- Place a function on the copies into `ι → R` along `fib` (zero elsewhere). -/
def place (fib : (Σ k, ρ k × α k) → ι) (g : (Σ k, ρ k × α k) → R) : ι → R :=
  fun z => ∑ t, if fib t = z then g t else 0

/-- The set of vertices outside all copies. -/
def core (fib : (Σ k, ρ k × α k) → ι) : Finset ι := univ \ univ.image fib

variable (fib : (Σ k, ρ k × α k) → ι) (hfib : Function.Injective fib)
include hfib

lemma place_fib (g : (Σ k, ρ k × α k) → R) (t : Σ k, ρ k × α k) : place fib g (fib t) = g t := by
  unfold place
  rw [Finset.sum_eq_single t]
  · simp
  · intro u _ hu; rw [if_neg (fun h => hu (hfib h))]
  · simp

omit hfib in
lemma place_core (g : (Σ k, ρ k × α k) → R) {z : ι} (hz : z ∈ core fib) : place fib g z = 0 := by
  unfold place
  apply sum_eq_zero
  intro t _
  rw [if_neg]
  intro h
  simp only [core, mem_sdiff, mem_univ, mem_image, true_and, not_exists] at hz
  exact hz t h

omit hfib in
lemma mem_core_or (z : ι) : z ∈ core fib ∨ ∃ t, fib t = z := by
  by_cases h : ∃ t, fib t = z
  · exact Or.inr h
  · left; simp only [core, mem_sdiff, mem_univ, mem_image, true_and]; exact h

omit hfib in
lemma fib_not_core (t : Σ k, ρ k × α k) : fib t ∉ core fib := by
  simp [core]

lemma sum_split (f : ι → R) : ∑ z, f z = ∑ z ∈ core fib, f z + ∑ t, f (fib t) := by
  have hsub : univ.image fib ⊆ (univ : Finset ι) := subset_univ _
  rw [← Finset.sum_sdiff hsub, Finset.sum_image (fun a _ c _ h => hfib h)]
  rfl

lemma sum_sigma_pair (g : (Σ k, ρ k × α k) → R) :
    ∑ t, g t = ∑ k, ∑ i : ρ k, ∑ s : α k, g ⟨k, (i, s)⟩ := by
  rw [Fintype.sum_sigma]
  apply sum_congr rfl; intro k _
  rw [Fintype.sum_prod_type]

omit hfib in
lemma val_base (b : ∀ k, ρ k) (y : ∀ k, {i : ρ k // i ≠ b k} → α k → R) (k : K) (s : α k) :
    val b y ⟨k, (b k, s)⟩ = -(∑ j, y k j s) := by
  simp [val]

omit hfib in
lemma val_ne (b : ∀ k, ρ k) (y : ∀ k, {i : ρ k // i ≠ b k} → α k → R) (k : K) (j : {i : ρ k // i ≠ b k})
    (s : α k) : val b y ⟨k, (j.1, s)⟩ = y k j s := by
  simp [val, j.2]

omit hfib in
lemma sum_val (b : ∀ k, ρ k) (y : ∀ k, {i : ρ k // i ≠ b k} → α k → R) (k : K) (s : α k) :
    ∑ i : ρ k, val b y ⟨k, (i, s)⟩ = 0 := by
  rw [← Finset.sum_erase_add _ _ (mem_univ (b k)), val_base]
  have : ∑ i ∈ univ.erase (b k), val b y ⟨k, (i, s)⟩ = ∑ j : {i : ρ k // i ≠ b k}, y k j s := by
    rw [Finset.sum_subtype (univ.erase (b k)) (p := fun i => i ≠ b k) (by simp)]
    apply sum_congr rfl; intro j _; exact val_ne b y k j s
  rw [this]; ring

omit hfib in
lemma val_add (b : ∀ k, ρ k) (y y' : ∀ k, {i : ρ k // i ≠ b k} → α k → R) (t : Σ k, ρ k × α k) :
    val b (y + y') t = val b y t + val b y' t := by
  unfold val; split_ifs
  · simp only [Pi.add_apply, sum_add_distrib]; ring
  · rfl

omit hfib in
lemma val_smul (b : ∀ k, ρ k) (c : R) (y : ∀ k, {i : ρ k // i ≠ b k} → α k → R) (t : Σ k, ρ k × α k) :
    val b (c • y) t = c * val b y t := by
  unfold val; split_ifs
  · simp only [Pi.smul_apply, smul_eq_mul, mul_sum, mul_neg]
  · rfl

omit hfib in
lemma place_add (g g' : (Σ k, ρ k × α k) → R) : place fib (g + g') = place fib g + place fib g' := by
  funext z; simp only [place, Pi.add_apply, ← sum_add_distrib]
  apply sum_congr rfl; intro t _; split_ifs <;> simp

omit hfib in
lemma place_smul (c : R) (g : (Σ k, ρ k × α k) → R) : place fib (c • g) = c • place fib g := by
  funext z; simp only [place, Pi.smul_apply, smul_eq_mul, mul_sum]
  apply sum_congr rfl; intro t _; split_ifs <;> simp

/-! ### Row formulas -/

variable (M : Matrix ι ι R) (B : ∀ k, Matrix (α k) (α k) R)

/-- Row of `M *ᵥ x` at a copy vertex. -/
lemma row_fib
    (hB : ∀ k i s i' s', M (fib ⟨k, (i, s)⟩) (fib ⟨k, (i', s')⟩) = if i = i' then B k s s' else 0)
    (hBx : ∀ k k' (t : ρ k × α k) (t' : ρ k' × α k'), k ≠ k' → M (fib ⟨k, t⟩) (fib ⟨k', t'⟩) = 0)
    (hF : ∀ x ∈ core fib, ∀ k i s, M (fib ⟨k, (i, s)⟩) x = M (fib ⟨k, (i, s)⟩) x)
    (hF' : ∀ x ∈ core fib, ∀ k (i i' : ρ k) s, M (fib ⟨k, (i, s)⟩) x = M (fib ⟨k, (i', s)⟩) x)
    (x : ι → R) (k : K) (i i₀ : ρ k) (s : α k) :
    (M *ᵥ x) (fib ⟨k, (i, s)⟩) =
      ∑ z ∈ core fib, M (fib ⟨k, (i₀, s)⟩) z * x z + ∑ s', B k s s' * x (fib ⟨k, (i, s')⟩) := by
  clear hF
  simp only [mulVec, dotProduct]
  rw [sum_split fib hfib]
  congr 1
  · apply sum_congr rfl; intro z hz; rw [hF' z hz k i i₀ s]
  · rw [sum_sigma_pair fib hfib, Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single i]
      · apply sum_congr rfl; intro s' _; rw [hB]; simp
      · intro i' _ hi'; apply sum_eq_zero; intro s' _; rw [hB, if_neg (Ne.symm hi')]; simp
      · simp
    · intro k' _ hk'; apply sum_eq_zero; intro i' _; apply sum_eq_zero; intro s' _
      rw [hBx k k' (i, s) (i', s') (Ne.symm hk')]; simp
    · simp

/-- Row of `M *ᵥ x` at a vertex outside all copies. -/
lemma row_core
    (hE : ∀ x ∈ core fib, ∀ k (i i' : ρ k) s, M x (fib ⟨k, (i, s)⟩) = M x (fib ⟨k, (i', s)⟩))
    (b : ∀ k, ρ k) (x : ι → R) (z₀ : ι) (hz₀ : z₀ ∈ core fib) :
    (M *ᵥ x) z₀ = ∑ z ∈ core fib, M z₀ z * x z +
      ∑ k, ∑ s, M z₀ (fib ⟨k, (b k, s)⟩) * ∑ i, x (fib ⟨k, (i, s)⟩) := by
  simp only [mulVec, dotProduct]
  rw [sum_split fib hfib, sum_sigma_pair fib hfib]
  congr 1
  apply sum_congr rfl; intro k _
  rw [Finset.sum_comm]
  apply sum_congr rfl; intro s _
  rw [mul_sum]
  apply sum_congr rfl; intro i _
  rw [hE z₀ hz₀ k i (b k) s]

/-! ### Difference vectors -/

/-- The difference vector of `y`. -/
def dvec (b : ∀ k, ρ k) (y : ∀ k, {i : ρ k // i ≠ b k} → α k → R) : ι → R := place fib (val b y)

omit hfib in
lemma dvec_add (b : ∀ k, ρ k) (y y' : ∀ k, {i : ρ k // i ≠ b k} → α k → R) :
    dvec fib b (y + y') = dvec fib b y + dvec fib b y' := by
  unfold dvec
  rw [show val b (y + y') = val b y + val b y' from funext (val_add b y y'), place_add]

omit hfib in
lemma dvec_smul (b : ∀ k, ρ k) (c : R) (y : ∀ k, {i : ρ k // i ≠ b k} → α k → R) :
    dvec fib b (c • y) = c • dvec fib b y := by
  unfold dvec
  rw [show val b (c • y) = c • val b y from funext (val_smul b c y), place_smul]

/-- **Compatibility.** `M` maps the difference vector of `z` to the difference vector of `B z`. -/
theorem dvec_mulVec
    (hB : ∀ k i s i' s', M (fib ⟨k, (i, s)⟩) (fib ⟨k, (i', s')⟩) = if i = i' then B k s s' else 0)
    (hBx : ∀ k k' (t : ρ k × α k) (t' : ρ k' × α k'), k ≠ k' → M (fib ⟨k, t⟩) (fib ⟨k', t'⟩) = 0)
    (hE : ∀ x ∈ core fib, ∀ k (i i' : ρ k) s, M x (fib ⟨k, (i, s)⟩) = M x (fib ⟨k, (i', s)⟩))
    (hF : ∀ x ∈ core fib, ∀ k (i i' : ρ k) s, M (fib ⟨k, (i, s)⟩) x = M (fib ⟨k, (i', s)⟩) x)
    (b : ∀ k, ρ k) (z : ∀ k, {i : ρ k // i ≠ b k} → α k → R) :
    M *ᵥ dvec fib b z = dvec fib b (fun k j => B k *ᵥ z k j) := by
  funext w
  rcases mem_core_or fib w with hw | ⟨⟨k, i, s⟩, rfl⟩
  · rw [row_core fib hfib M hE b _ w hw]
    unfold dvec
    rw [place_core fib _ hw]
    have h1 : ∑ z' ∈ core fib, M w z' * place fib (val b z) z' = 0 :=
      sum_eq_zero (fun z' hz' => by rw [place_core fib _ hz', mul_zero])
    have h2 : ∀ k s, ∑ i, place fib (val b z) (fib ⟨k, (i, s)⟩) = 0 := by
      intro k s; simp_rw [place_fib fib hfib]; exact sum_val b z k s
    simp [h1, h2]
  · rw [row_fib fib hfib M B hB hBx (fun _ _ _ _ _ => rfl) hF _ k i i s]
    unfold dvec
    have h1 : ∑ z' ∈ core fib, M (fib ⟨k, (i, s)⟩) z' * place fib (val b z) z' = 0 :=
      sum_eq_zero (fun z' hz' => by rw [place_core fib _ hz', mul_zero])
    rw [h1, zero_add, place_fib fib hfib]
    simp_rw [place_fib fib hfib]
    by_cases hi : i = b k
    · subst hi
      rw [val_base]
      simp_rw [val_base, mul_neg, mul_sum, sum_neg_distrib]
      rw [Finset.sum_comm]
      simp [mulVec, dotProduct]
    · rw [show i = (⟨i, hi⟩ : {i : ρ k // i ≠ b k}).1 from rfl, val_ne]
      simp_rw [val_ne b z k ⟨i, hi⟩]
      simp [mulVec, dotProduct]

/-- Over any commutative ring: forced kernel vectors. -/
theorem forced_kernel
    (hB : ∀ k i s i' s', M (fib ⟨k, (i, s)⟩) (fib ⟨k, (i', s')⟩) = if i = i' then B k s s' else 0)
    (hBx : ∀ k k' (t : ρ k × α k) (t' : ρ k' × α k'), k ≠ k' → M (fib ⟨k, t⟩) (fib ⟨k', t'⟩) = 0)
    (hE : ∀ x ∈ core fib, ∀ k (i i' : ρ k) s, M x (fib ⟨k, (i, s)⟩) = M x (fib ⟨k, (i', s)⟩))
    (hF : ∀ x ∈ core fib, ∀ k (i i' : ρ k) s, M (fib ⟨k, (i, s)⟩) x = M (fib ⟨k, (i', s)⟩) x)
    (b : ∀ k, ρ k) (y : ∀ k, {i : ρ k // i ≠ b k} → α k → R) (hy : ∀ k j, B k *ᵥ y k j = 0) :
    M *ᵥ dvec fib b y = 0 := by
  rw [dvec_mulVec fib hfib M B hB hBx hE hF]
  simp_rw [hy]
  funext w; unfold dvec place val; simp

omit hfib in
lemma dvec_fib_ne (b : ∀ k, ρ k) (y : ∀ k, {i : ρ k // i ≠ b k} → α k → R) (hfib : Function.Injective fib)
    (k : K) (j : {i : ρ k // i ≠ b k}) (s : α k) : dvec fib b y (fib ⟨k, (j.1, s)⟩) = y k j s := by
  unfold dvec; rw [place_fib fib hfib, val_ne]

end MultiTwin

namespace MultiTwin

open Module

variable {F : Type*} [Field F]
variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Fintype K] [DecidableEq K]
variable {ρ : K → Type*} [∀ k, Fintype (ρ k)] [∀ k, DecidableEq (ρ k)]
variable {α : K → Type*} [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)]

/-- **Corank bound** (over a field): `∑ₖ (|ρ k| - 1) · dim ker (B k) ≤ dim ker M`. -/
theorem corank_bound (fib : (Σ k, ρ k × α k) → ι) (hfib : Function.Injective fib)
    (M : Matrix ι ι F) (B : ∀ k, Matrix (α k) (α k) F)
    (hB : ∀ k i s i' s', M (fib ⟨k, (i, s)⟩) (fib ⟨k, (i', s')⟩) = if i = i' then B k s s' else 0)
    (hBx : ∀ k k' (t : ρ k × α k) (t' : ρ k' × α k'), k ≠ k' → M (fib ⟨k, t⟩) (fib ⟨k', t'⟩) = 0)
    (hE : ∀ x ∈ core fib, ∀ k (i i' : ρ k) s, M x (fib ⟨k, (i, s)⟩) = M x (fib ⟨k, (i', s)⟩))
    (hF : ∀ x ∈ core fib, ∀ k (i i' : ρ k) s, M (fib ⟨k, (i, s)⟩) x = M (fib ⟨k, (i', s)⟩) x)
    (b : ∀ k, ρ k) :
    ∑ k, (Fintype.card (ρ k) - 1) * finrank F (LinearMap.ker (B k).mulVecLin) ≤
      finrank F (LinearMap.ker M.mulVecLin) := by
  classical
  let Y := ∀ k, {i : ρ k // i ≠ b k} → LinearMap.ker (B k).mulVecLin
  let g : Y →ₗ[F] LinearMap.ker M.mulVecLin :=
    { toFun := fun y => ⟨dvec fib b (fun k j => (y k j : α k → F)), by
        rw [LinearMap.mem_ker, mulVecLin_apply]
        apply forced_kernel fib hfib M B hB hBx hE hF
        intro k j; have := (y k j).2; rwa [LinearMap.mem_ker, mulVecLin_apply] at this⟩
      map_add' := by
        intro y y'; apply Subtype.ext
        simp only [Submodule.coe_add]
        rw [← dvec_add]; rfl
      map_smul' := by
        intro c y; apply Subtype.ext
        simp only [SetLike.val_smul, RingHom.id_apply]
        rw [← dvec_smul]; rfl }
  have hg : Function.Injective g := by
    intro y y' h
    funext k j; apply Subtype.ext; funext s
    have := congrArg (fun v : LinearMap.ker M.mulVecLin => (v : ι → F) (fib ⟨k, (j.1, s)⟩)) h
    simp only [g, LinearMap.coe_mk, AddHom.coe_mk] at this
    rwa [dvec_fib_ne fib b _ hfib, dvec_fib_ne fib b _ hfib] at this
  have h1 := LinearMap.finrank_le_finrank_of_injective hg
  have h2 : finrank F Y = ∑ k, (Fintype.card (ρ k) - 1) * finrank F (LinearMap.ker (B k).mulVecLin) := by
    simp only [Y, Module.finrank_pi_fintype, sum_const, card_univ, smul_eq_mul]
    apply sum_congr rfl; intro k _
    congr 1
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  omega

end MultiTwin

namespace MultiTwin

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Fintype K] [DecidableEq K]
variable {ρ : K → Type*} [∀ k, Fintype (ρ k)] [∀ k, DecidableEq (ρ k)]
variable {α : K → Type*} [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)]

/-- **Detection** (over `ℤ`, `det M ≠ 0`): if the difference vector of `y` lies in the image of `M`,
then every component `y k j` lies in the image of `B k`. Proof by averaging over the copies. -/
theorem detect (fib : (Σ k, ρ k × α k) → ι) (hfib : Function.Injective fib)
    (M : Matrix ι ι ℤ) (B : ∀ k, Matrix (α k) (α k) ℤ) (hdet : M.det ≠ 0)
    (hB : ∀ k i s i' s', M (fib ⟨k, (i, s)⟩) (fib ⟨k, (i', s')⟩) = if i = i' then B k s s' else 0)
    (hBx : ∀ k k' (t : ρ k × α k) (t' : ρ k' × α k'), k ≠ k' → M (fib ⟨k, t⟩) (fib ⟨k', t'⟩) = 0)
    (hE : ∀ x ∈ core fib, ∀ k (i i' : ρ k) s, M x (fib ⟨k, (i, s)⟩) = M x (fib ⟨k, (i', s)⟩))
    (hF : ∀ x ∈ core fib, ∀ k (i i' : ρ k) s, M (fib ⟨k, (i, s)⟩) x = M (fib ⟨k, (i', s)⟩) x)
    (b : ∀ k, ρ k) (y : ∀ k, {i : ρ k // i ≠ b k} → α k → ℤ) (x : ι → ℤ)
    (hx : M *ᵥ x = dvec fib b y) :
    ∀ k j, y k j = B k *ᵥ (fun s => x (fib ⟨k, (j.1, s)⟩)) := by
  classical
  -- weights
  let N : ℤ := ∏ k, (Fintype.card (ρ k) : ℤ)
  let c : K → ℤ := fun k => ∏ k' ∈ univ.erase k, (Fintype.card (ρ k') : ℤ)
  have hc : ∀ k, c k * (Fintype.card (ρ k) : ℤ) = N := fun k => prod_erase_mul _ _ (mem_univ k)
  have hcard : ∀ k, 0 < Fintype.card (ρ k) := fun k => Fintype.card_pos_iff.mpr ⟨b k⟩
  have hN : N ≠ 0 := prod_ne_zero_iff.mpr (fun k _ => by have := hcard k; positivity)
  let avg : (Σ k, ρ k × α k) → ℤ := fun t => c t.1 * ∑ i, x (fib ⟨t.1, (i, t.2.2)⟩)
  let xt : ι → ℤ := fun z => if z ∈ core fib then N * x z else place fib avg z
  have xt_core : ∀ z ∈ core fib, xt z = N * x z := fun z hz => if_pos hz
  have xt_fib : ∀ t, xt (fib t) = avg t := fun t => by
    simp only [xt, if_neg (fib_not_core fib t)]; exact place_fib fib hfib avg t
  have hrowx_core : ∀ z ∈ core fib, (M *ᵥ x) z = 0 := by
    intro z hz; rw [hx]; exact place_core fib _ hz
  have hrowx_fib : ∀ k s, ∑ i, (M *ᵥ x) (fib ⟨k, (i, s)⟩) = 0 := by
    intro k s; rw [hx]; unfold dvec; simp_rw [place_fib fib hfib]; exact sum_val b y k s
  have hxt : M *ᵥ xt = 0 := by
    funext w
    rcases mem_core_or fib w with hw | ⟨⟨k, i, s⟩, rfl⟩
    · rw [row_core fib hfib M hE b _ w hw]
      have hx0 := hrowx_core w hw
      rw [row_core fib hfib M hE b _ w hw] at hx0
      simp only [Pi.zero_apply]
      have e1 : ∑ z ∈ core fib, M w z * xt z = N * ∑ z ∈ core fib, M w z * x z := by
        rw [mul_sum]; apply sum_congr rfl; intro z hz; rw [xt_core z hz]; ring
      have e2 : ∀ k s, ∑ i, xt (fib ⟨k, (i, s)⟩) = N * ∑ i, x (fib ⟨k, (i, s)⟩) := by
        intro k s; simp_rw [xt_fib]
        show ∑ _i : ρ k, c k * ∑ i', x (fib ⟨k, (i', s)⟩) = _
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hc k]; ring
      simp_rw [e1, e2]
      rw [show ∑ k, ∑ s, M w (fib ⟨k, (b k, s)⟩) * (N * ∑ i, x (fib ⟨k, (i, s)⟩)) =
          N * ∑ k, ∑ s, M w (fib ⟨k, (b k, s)⟩) * ∑ i, x (fib ⟨k, (i, s)⟩) by
        rw [mul_sum]; apply sum_congr rfl; intro k _; rw [mul_sum]; apply sum_congr rfl; intro s _; ring]
      rw [← mul_add, hx0, mul_zero]
    · rw [row_fib fib hfib M B hB hBx (fun _ _ _ _ _ => rfl) hF _ k i i s]
      simp only [Pi.zero_apply]
      have hsum := hrowx_fib k s
      simp_rw [row_fib fib hfib M B hB hBx (fun _ _ _ _ _ => rfl) hF x k _ i s] at hsum
      rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at hsum
      have e1 : ∑ z ∈ core fib, M (fib ⟨k, (i, s)⟩) z * xt z =
          c k * ((Fintype.card (ρ k) : ℤ) * ∑ z ∈ core fib, M (fib ⟨k, (i, s)⟩) z * x z) := by
        rw [← mul_assoc, hc k, mul_sum]; apply sum_congr rfl; intro z hz; rw [xt_core z hz]; ring
      have e2 : ∑ s', B k s s' * xt (fib ⟨k, (i, s')⟩) =
          c k * ∑ i', ∑ s', B k s s' * x (fib ⟨k, (i', s')⟩) := by
        simp_rw [xt_fib]; simp only [avg]
        rw [Finset.sum_comm, mul_sum]; apply sum_congr rfl; intro s' _
        rw [mul_sum, mul_sum, mul_sum]; apply sum_congr rfl; intro i' _; ring
      rw [e1, e2, ← mul_add, hsum, mul_zero]
  have hxt0 : xt = 0 := eq_zero_of_mulVec_eq_zero hdet hxt
  have hxcore : ∀ z ∈ core fib, x z = 0 := by
    intro z hz
    have := congrFun hxt0 z
    rw [xt_core z hz, Pi.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_left hN
  intro k j
  funext s
  have h := congrFun hx (fib ⟨k, (j.1, s)⟩)
  rw [dvec_fib_ne fib b y hfib, row_fib fib hfib M B hB hBx (fun _ _ _ _ _ => rfl) hF _ k _ j.1 s] at h
  rw [sum_eq_zero (fun z hz => by rw [hxcore z hz, mul_zero]), zero_add] at h
  rw [← h]; rfl

/-- **Theorem 4.2 mechanism, all families at once.** `⨁ₖ coker(B k)^(|ρ k| - 1) ↪ coker M`. -/
theorem multi_twin_subgroup (fib : (Σ k, ρ k × α k) → ι) (hfib : Function.Injective fib)
    (M : Matrix ι ι ℤ) (B : ∀ k, Matrix (α k) (α k) ℤ) (hdet : M.det ≠ 0)
    (hB : ∀ k i s i' s', M (fib ⟨k, (i, s)⟩) (fib ⟨k, (i', s')⟩) = if i = i' then B k s s' else 0)
    (hBx : ∀ k k' (t : ρ k × α k) (t' : ρ k' × α k'), k ≠ k' → M (fib ⟨k, t⟩) (fib ⟨k', t'⟩) = 0)
    (hE : ∀ x ∈ core fib, ∀ k (i i' : ρ k) s, M x (fib ⟨k, (i, s)⟩) = M x (fib ⟨k, (i', s)⟩))
    (hF : ∀ x ∈ core fib, ∀ k (i i' : ρ k) s, M (fib ⟨k, (i, s)⟩) x = M (fib ⟨k, (i', s)⟩) x)
    (b : ∀ k, ρ k) :
    ∃ f : (∀ k, {i : ρ k // i ≠ b k} → Twin.coker (B k)) →ₗ[ℤ] Twin.coker M, Function.Injective f := by
  classical
  let Ms : K → Type _ := fun k => {i : ρ k // i ≠ b k} → α k → ℤ
  let pk : ∀ k, Submodule ℤ (Ms k) := fun k =>
    Submodule.pi Set.univ (fun _ => LinearMap.range (B k).mulVecLin)
  let P : Submodule ℤ (∀ k, Ms k) := Submodule.pi Set.univ pk
  let D : (∀ k, Ms k) →ₗ[ℤ] (ι → ℤ) :=
    { toFun := fun y => dvec fib b y
      map_add' := fun y y' => dvec_add fib b y y'
      map_smul' := fun c y => dvec_smul fib b c y }
  have hle : P ≤ (LinearMap.range M.mulVecLin).comap D := by
    intro y hy
    have hy' : ∀ k j, ∃ z, B k *ᵥ z = y k j := by
      intro k j
      have := (Submodule.mem_pi.mp ((Submodule.mem_pi.mp hy) k (Set.mem_univ _))) j (Set.mem_univ _)
      obtain ⟨z, hz⟩ := LinearMap.mem_range.mp this
      exact ⟨z, by rw [← mulVecLin_apply]; exact hz⟩
    choose z hz using hy'
    rw [Submodule.mem_comap, LinearMap.mem_range]
    refine ⟨dvec fib b z, ?_⟩
    rw [mulVecLin_apply, dvec_mulVec fib hfib M B hB hBx hE hF]
    simp only [D, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1; funext k j; exact hz k j
  let Fq := P.mapQ (LinearMap.range M.mulVecLin) D hle
  have hFq : Function.Injective Fq := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro a ha
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective P a
    rw [LinearMap.mem_ker, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at ha
    obtain ⟨x, hx⟩ := LinearMap.mem_range.mp ha
    rw [mulVecLin_apply] at hx
    have := detect fib hfib M B hdet hB hBx hE hF b y x hx
    rw [Submodule.Quotient.mk_eq_zero]
    rw [Submodule.mem_pi]; intro k _
    rw [Submodule.mem_pi]; intro j _
    rw [this k j]; exact LinearMap.mem_range_self _ _
  let E : (∀ k, {i : ρ k // i ≠ b k} → Twin.coker (B k)) ≃ₗ[ℤ] ((∀ k, Ms k) ⧸ P) :=
    (LinearEquiv.piCongrRight (fun k => (Submodule.quotientPi
      (fun (_ : {i : ρ k // i ≠ b k}) => LinearMap.range (B k).mulVecLin)).symm)).trans
      (Submodule.quotientPi pk).symm
  exact ⟨Fq ∘ₗ E.toLinearMap, hFq.comp E.injective⟩

end MultiTwin
