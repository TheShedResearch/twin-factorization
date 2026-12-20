import Rev4Core.MultiTwin

/-!
Revision 4 CANDIDATE (experimental; not part of frozen Revision 3).

**Theorem 5.2 (orbit criterion), general finite posets.**

For a finite poset `P` and an integer weight `w`, `A_P^{(w)} = L(G_P) + (w - 1) diag(h)`, where `G_P`
is the comparability graph and `h(x) = |↓x|`. `X` is *`t`-fibred over `Q`* (structure `Fibred`) if it
contains disjoint copies `e(i, ·)` of `Q` (`i ∈ ρ`), order-embedded, pairwise incomparable, with nothing
outside the copies above them, and with outside down-sets independent of `i` of size `(t - 1) h_Q(q)`.

* `PosetOrbit.fibred_block` etc.: the blocks of `A_X^{(w)}` on the copies are `A_Q^{(tw)}` and the copies
  are coupled identically to the rest (this is Lemma 5.1 plus the definition of fibring).
* `PosetOrbit.step_singular`: with at least two copies, a kernel vector of `A_Q^{(tw)}` mod `p` gives a
  kernel vector of `A_X^{(w)}` mod `p`, supported on the copies.
* `PosetOrbit.orbit_criterion`: for a chain `X_0 ⊃ X_1 ⊃ … ⊃ X_k = pt` (inductive `Orbit`, which
  carries the weights `t_1 ⋯ t_i · w_0`), if `p ∣ t_1 ⋯ t_k w_0 - 1` then `A_{X_0}^{(w_0)}` is singular mod `p`.
* `PosetOrbit.laplacian_corank_two`: for `w_0 = 1` and a chain of length `≥ 1`, `cork_p L(G_{X_0}) ≥ 2`.
* `PosetOrbit.depth_periodic`: for `p ∤ t`, `p ∣ t^k - 1` iff `ord_p(t) ∣ k`.

Not formalized: "if `G_{X_0}` is connected then `p` divides `|K(G_{X_0})|`" (it needs the relation
between the full and the reduced Laplacian), and the concrete instances (polynomials over `𝔽_q`, number
rings) mentioned in the text.
Written by Claude Opus 5.5, 2026-12-07. Lean v4.37.0-rc2, Mathlib e47bb54. Standard axioms only.
-/

open Matrix Finset

set_option linter.unusedSectionVars false

namespace PosetOrbit

/-- A finite poset with decidable order. -/
structure FinPoset where
  X : Type
  [ft : Fintype X]
  [de : DecidableEq X]
  [po : PartialOrder X]
  [dle : DecidableRel ((· ≤ ·) : X → X → Prop)]

attribute [instance] FinPoset.ft FinPoset.de FinPoset.po FinPoset.dle

section Defs
variable {X : Type} [Fintype X] [DecidableEq X] [PartialOrder X] [DecidableRel ((· ≤ ·) : X → X → Prop)]

/-- `|↓x|` -/
def hgt (x : X) : ℕ := #(univ.filter (· ≤ x))
/-- `|↑x|` -/
def upc (x : X) : ℕ := #(univ.filter (x ≤ ·))

/-- `A_P^{(w)} = L(G_P) + (w - 1) diag(h)`. -/
def Aw (X : Type) [Fintype X] [DecidableEq X] [PartialOrder X] [DecidableRel ((· ≤ ·) : X → X → Prop)]
    (w : ℤ) : Matrix X X ℤ := fun x y =>
  if x = y then ((hgt x : ℤ) - 1) + ((upc x : ℤ) - 1) + (w - 1) * hgt x
  else if x ≤ y ∨ y ≤ x then -1 else 0

lemma Aw_symm (w : ℤ) (x y : X) : Aw X w x y = Aw X w y x := by
  unfold Aw
  by_cases h : x = y
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]; simp only [or_comm]

end Defs

/-- `X` is `t`-fibred over `Q`, with copies indexed by `ρ`. -/
structure Fibred (X Q ρ : Type) [Fintype X] [DecidableEq X] [PartialOrder X]
    [DecidableRel ((· ≤ ·) : X → X → Prop)] [Fintype Q] [DecidableEq Q] [PartialOrder Q]
    [DecidableRel ((· ≤ ·) : Q → Q → Prop)] [Fintype ρ] [DecidableEq ρ] (t : ℕ) where
  e : ρ × Q → X
  inj : Function.Injective e
  mono : ∀ i q q', e (i, q) ≤ e (i, q') ↔ q ≤ q'
  incomp : ∀ i j q q', i ≠ j → ¬ e (i, q) ≤ e (j, q')
  above : ∀ y, y ∉ Set.range e → ∀ i q, ¬ e (i, q) ≤ y
  down_indep : ∀ y, y ∉ Set.range e → ∀ i j q, y ≤ e (i, q) ↔ y ≤ e (j, q)
  [drange : DecidablePred (· ∈ Set.range e)]
  down_card : ∀ i q, #(univ.filter (fun y => y ∉ Set.range e ∧ y ≤ e (i, q))) = (t - 1) * hgt q

attribute [instance] Fibred.drange

section Fib
variable {X Q ρ : Type} [Fintype X] [DecidableEq X] [PartialOrder X]
  [DecidableRel ((· ≤ ·) : X → X → Prop)] [Fintype Q] [DecidableEq Q] [PartialOrder Q]
  [DecidableRel ((· ≤ ·) : Q → Q → Prop)] [Fintype ρ] [DecidableEq ρ] {t : ℕ}

lemma hgt_fib (F : Fibred X Q ρ t) (ht : 1 ≤ t) (i : ρ) (q : Q) :
    hgt (F.e (i, q)) = t * hgt q := by
  unfold hgt
  rw [← Finset.card_filter_add_card_filter_not (p := fun y => y ∈ Set.range F.e)]
  rw [Finset.filter_filter, Finset.filter_filter]
  have h1 : univ.filter (fun y => y ≤ F.e (i, q) ∧ y ∈ Set.range F.e) =
      (univ.filter (· ≤ q)).image (fun q'' => F.e (i, q'')) := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_image, Set.mem_range]
    constructor
    · rintro ⟨hy, ⟨⟨j, q''⟩, rfl⟩⟩
      by_cases hij : j = i
      · subst hij; exact ⟨q'', (F.mono j q'' q).mp hy, rfl⟩
      · exact absurd hy (F.incomp j i q'' q hij)
    · rintro ⟨q'', hq'', rfl⟩
      exact ⟨(F.mono i q'' q).mpr hq'', ⟨(i, q''), rfl⟩⟩
  have h2 : univ.filter (fun y => y ≤ F.e (i, q) ∧ ¬ y ∈ Set.range F.e) =
      univ.filter (fun y => y ∉ Set.range F.e ∧ y ≤ F.e (i, q)) := by
    ext y; simp [and_comm]
  rw [h1, h2, F.down_card]
  rw [Finset.card_image_of_injective]
  · have : t = (t - 1) + 1 := by omega
    conv_rhs => rw [this]
    simp only [hgt]; ring
  · intro a b h; exact (Prod.mk.inj (F.inj h)).2

lemma upc_fib (F : Fibred X Q ρ t) (i : ρ) (q : Q) : upc (F.e (i, q)) = upc q := by
  unfold upc
  have h1 : univ.filter (fun y => F.e (i, q) ≤ y) =
      (univ.filter (q ≤ ·)).image (fun q'' => F.e (i, q'')) := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hy
      by_cases hr : y ∈ Set.range F.e
      · obtain ⟨⟨j, q''⟩, rfl⟩ := hr
        by_cases hij : i = j
        · subst hij; exact ⟨q'', (F.mono i q q'').mp hy, rfl⟩
        · exact absurd hy (F.incomp i j q q'' hij)
      · exact absurd hy (F.above y hr i q)
    · rintro ⟨q'', hq'', rfl⟩
      exact (F.mono i q q'').mpr hq''
  rw [h1, Finset.card_image_of_injective]
  intro a b h; exact (Prod.mk.inj (F.inj h)).2

/-- The block of `A_X^{(w)}` on the copies is `A_Q^{(tw)}`; distinct copies are uncoupled. -/
lemma fibred_block (F : Fibred X Q ρ t) (ht : 1 ≤ t) (w : ℤ) (i : ρ) (q : Q) (i' : ρ) (q' : Q) :
    Aw X w (F.e (i, q)) (F.e (i', q')) = if i = i' then Aw Q (t * w) q q' else 0 := by
  by_cases hii : i = i'
  · subst hii
    rw [if_pos rfl]
    by_cases hqq : q = q'
    · subst hqq
      simp only [Aw, if_pos rfl, hgt_fib F ht, upc_fib F]
      push_cast
      have : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
      ring
    · have hne : F.e (i, q) ≠ F.e (i, q') := fun h => hqq (Prod.mk.inj (F.inj h)).2
      simp only [Aw, if_neg hne, if_neg hqq, F.mono]
  · rw [if_neg hii]
    have hne : F.e (i, q) ≠ F.e (i', q') := fun h => hii (Prod.mk.inj (F.inj h)).1
    simp only [Aw, if_neg hne]
    rw [if_neg]
    rintro (h | h)
    · exact F.incomp i i' q q' hii h
    · exact F.incomp i' i q' q (Ne.symm hii) h

lemma fibred_couple (F : Fibred X Q ρ t) (w : ℤ) (y : X) (hy : y ∉ Set.range F.e) (i j : ρ) (q : Q) :
    Aw X w y (F.e (i, q)) = Aw X w y (F.e (j, q)) := by
  have hne : ∀ k, y ≠ F.e (k, q) := fun k h => hy ⟨(k, q), h.symm⟩
  simp only [Aw, if_neg (hne i), if_neg (hne j)]
  have key : ∀ k, (y ≤ F.e (k, q) ∨ F.e (k, q) ≤ y) ↔ y ≤ F.e (k, q) := fun k =>
    ⟨fun h => h.resolve_right (F.above y hy k q), Or.inl⟩
  simp only [key]
  simp only [F.down_indep y hy i j q]

/-- Re-index the copies as a single `MultiTwin` family. -/
def fibT (F : Fibred X Q ρ t) : (Σ _ : Unit, ρ × Q) → X := fun s => F.e s.2

lemma fibT_injective (F : Fibred X Q ρ t) : Function.Injective (fibT F) := by
  rintro ⟨⟨⟩, a⟩ ⟨⟨⟩, b⟩ h
  have := F.inj h; subst this; rfl

lemma core_iff (F : Fibred X Q ρ t) (y : X) : y ∈ MultiTwin.core (fibT F) ↔ y ∉ Set.range F.e := by
  simp only [MultiTwin.core, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and,
    Set.mem_range, fibT]
  constructor
  · rintro h ⟨a, ha⟩; exact h ⟨⟨(), a⟩, ha⟩
  · rintro h ⟨⟨_, a⟩, ha⟩; exact h ⟨a, ha⟩

/-- **One level of the orbit criterion.** -/
theorem step_singular (p : ℕ) (F : Fibred X Q ρ t) (ht : 1 ≤ t) (h2 : 2 ≤ Fintype.card ρ) (w : ℤ)
    (v : Q → ZMod p) (hv : v ≠ 0) (hker : (Aw Q (t * w)).map (Int.cast : ℤ → ZMod p) *ᵥ v = 0) :
    ∃ u : X → ZMod p, u ≠ 0 ∧ (Aw X w).map (Int.cast : ℤ → ZMod p) *ᵥ u = 0 ∧
      ∀ y, y ∉ Set.range F.e → u y = 0 := by
  classical
  obtain ⟨i0, i1, hi⟩ : ∃ i0 i1 : ρ, i1 ≠ i0 := by
    by_contra h; push_neg at h
    have : Fintype.card ρ ≤ 1 := Fintype.card_le_one_iff.mpr (fun a b => (h a b).symm)
    omega
  let b : ∀ _ : Unit, ρ := fun _ => i0
  let y : ∀ k : Unit, {i : ρ // i ≠ b k} → Q → ZMod p := fun _ j => if j.1 = i1 then v else 0
  let M := (Aw X w).map (Int.cast : ℤ → ZMod p)
  have hker' := MultiTwin.forced_kernel (fibT F) (fibT_injective F) M
    (fun _ => (Aw Q (t * w)).map (Int.cast : ℤ → ZMod p))
    (by rintro ⟨⟩ i s i' s'; simp only [M, Matrix.map_apply, fibT, fibred_block F ht]
        split_ifs <;> simp)
    (by intro k k' _ _ h; exact absurd (Subsingleton.elim k k') h)
    (by rintro x hx ⟨⟩ i i' s; simp only [M, Matrix.map_apply, fibT,
          fibred_couple F w x ((core_iff F x).mp hx) i i' s])
    (by rintro x hx ⟨⟩ i i' s; simp only [M, Matrix.map_apply, fibT, Aw_symm _ _ x,
          fibred_couple F w x ((core_iff F x).mp hx) i i' s])
    b y (by rintro ⟨⟩ j; simp only [y]; split_ifs; exacts [hker, mulVec_zero _])
  refine ⟨MultiTwin.dvec (fibT F) b y, ?_, hker', ?_⟩
  · intro h0
    apply hv; funext q
    have := congrFun h0 (fibT F ⟨(), (i1, q)⟩)
    rw [MultiTwin.dvec_fib_ne (fibT F) b y (fibT_injective F) () ⟨i1, hi⟩ q] at this
    simpa [y] using this
  · intro z hz
    unfold MultiTwin.dvec
    exact MultiTwin.place_core (fibT F) _ ((core_iff F z).mpr hz)

end Fib

/-- Chains `X_0 ⊃ X_1 ⊃ … ⊃ X_k = pt`, carrying the weights: `Orbit p P w` holds when `P` is a point
and `p ∣ w - 1`, or `P` is `t`-fibred (`t ≥ 2`, at least two copies) over some `Q` with `Orbit p Q (t w)`. -/
inductive Orbit (p : ℕ) : FinPoset → ℤ → Prop
  | point (P : FinPoset) (hP : Fintype.card P.X = 1) (w : ℤ) (hw : (p : ℤ) ∣ w - 1) : Orbit p P w
  | step (P Q : FinPoset) (ρ : Type) [Fintype ρ] [DecidableEq ρ] (t : ℕ) (F : Fibred P.X Q.X ρ t)
      (ht : 2 ≤ t) (h2 : 2 ≤ Fintype.card ρ) (w : ℤ) (hQ : Orbit p Q ((t : ℤ) * w)) : Orbit p P w

lemma Aw_point (P : FinPoset) (hP : Fintype.card P.X = 1) (w : ℤ) (x y : P.X) : Aw P.X w x y = w - 1 := by
  have hxy : x = y := Fintype.card_le_one_iff.mp hP.le x y
  subst hxy
  have h1 : hgt x = 1 := by
    unfold hgt; rw [Finset.card_eq_one]; refine ⟨x, ?_⟩
    ext z; simp [Fintype.card_le_one_iff.mp hP.le z x]
  have h2 : upc x = 1 := by
    unfold upc; rw [Finset.card_eq_one]; refine ⟨x, ?_⟩
    ext z; simp [Fintype.card_le_one_iff.mp hP.le z x]
  simp [Aw, h1, h2]

/-- **Theorem 5.2 (orbit criterion).** Along a chain with `p ∣ t_1 ⋯ t_k w_0 - 1`, `A_{X_0}^{(w_0)}` has
a nonzero kernel vector mod `p`. -/
theorem orbit_criterion (p : ℕ) [Fact p.Prime] {P : FinPoset} {w : ℤ} (h : Orbit p P w) :
    ∃ u : P.X → ZMod p, u ≠ 0 ∧ (Aw P.X w).map (Int.cast : ℤ → ZMod p) *ᵥ u = 0 := by
  induction h with
  | point P hP w hw =>
    have hx : Nonempty P.X := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨x0⟩ := hx
    refine ⟨fun _ => 1, ?_, ?_⟩
    · intro h0; have := congrFun h0 x0; simp at this
    · funext x
      simp only [mulVec, dotProduct, Matrix.map_apply, Aw_point P hP w, mul_one, Pi.zero_apply]
      rw [Finset.sum_const, nsmul_eq_mul]
      have : ((w - 1 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hw
      rw [this, mul_zero]
  | step P Q ρ t F ht h2 w hQ ih =>
    obtain ⟨v, hv, hker⟩ := ih
    obtain ⟨u, hu, hku, -⟩ := step_singular p F (by omega) h2 w v hv hker
    exact ⟨u, hu, hku⟩

/-- The `p`-corank of `A^{(w)}`. -/
noncomputable def cork (p : ℕ) (X : Type) [Fintype X] [DecidableEq X] [PartialOrder X]
    [DecidableRel ((· ≤ ·) : X → X → Prop)] (w : ℤ) : ℕ :=
  Module.finrank (ZMod p) (LinearMap.ker ((Aw X w).map (Int.cast : ℤ → ZMod p)).mulVecLin)

theorem orbit_cork (p : ℕ) [Fact p.Prime] {P : FinPoset} {w : ℤ} (h : Orbit p P w) : 1 ≤ cork p P.X w := by
  obtain ⟨u, hu, hk⟩ := orbit_criterion p h
  unfold cork
  apply Nat.one_le_iff_ne_zero.mpr
  intro h0
  rw [Submodule.finrank_eq_zero] at h0
  have : u ∈ LinearMap.ker ((Aw P.X w).map (Int.cast : ℤ → ZMod p)).mulVecLin := by
    rw [LinearMap.mem_ker, mulVecLin_apply]; exact hk
  rw [h0, Submodule.mem_bot] at this
  exact hu this

/-- `A^{(1)}` is the Laplacian of the comparability graph: constant vectors are in its kernel. -/
lemma Aw_one_rowsum {X : Type} [Fintype X] [DecidableEq X] [PartialOrder X]
    [DecidableRel ((· ≤ ·) : X → X → Prop)] (x : X) : ∑ y, Aw X 1 x y = 0 := by
  rw [← Finset.sum_erase_add _ _ (mem_univ x)]
  have hoff : ∑ y ∈ univ.erase x, Aw X 1 x y =
      ∑ y ∈ univ.erase x, (if x ≤ y ∨ y ≤ x then (-1 : ℤ) else 0) := by
    apply Finset.sum_congr rfl; intro y hy
    simp only [Aw, if_neg (Ne.symm (Finset.ne_of_mem_erase hy))]
  rw [hoff, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
  have hdiag : Aw X 1 x x = ((hgt x : ℤ) - 1) + ((upc x : ℤ) - 1) := by simp [Aw]
  rw [hdiag]
  have hsplit : (univ.erase x).filter (fun y => x ≤ y ∨ y ≤ x) =
      ((univ.filter (x ≤ ·)).erase x) ∪ ((univ.filter (· ≤ x)).erase x) := by
    ext y; simp only [mem_filter, mem_erase, mem_univ, true_and, mem_union]; tauto
  have hdisj : Disjoint ((univ.filter (x ≤ ·)).erase x) ((univ.filter (· ≤ x)).erase x) := by
    rw [Finset.disjoint_left]
    intro y h1 h2
    simp only [mem_erase, mem_filter, mem_univ, true_and] at h1 h2
    exact h1.1 (le_antisymm h2.2 h1.2)
  rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (by simp),
    Finset.card_erase_of_mem (by simp)]
  have hu : 1 ≤ upc x := Finset.card_pos.mpr ⟨x, by simp⟩
  have hh : 1 ≤ hgt x := Finset.card_pos.mpr ⟨x, by simp⟩
  simp only [upc, hgt] at hu hh ⊢
  rw [nsmul_eq_mul]
  push_cast [Nat.cast_sub hu, Nat.cast_sub hh]
  ring

/-- **Theorem 5.2, Laplacian clause.** For `w_0 = 1` and a chain of length `≥ 1`
(the top level is a fibring step), `cork_p L(G_{X_0}) ≥ 2`. -/
theorem laplacian_corank_two (p : ℕ) [Fact p.Prime] (P Q : FinPoset) (ρ : Type) [Fintype ρ]
    [DecidableEq ρ] (t : ℕ) (F : Fibred P.X Q.X ρ t) (ht : 2 ≤ t) (h2 : 2 ≤ Fintype.card ρ)
    (hQ : Orbit p Q ((t : ℤ) * 1)) : 2 ≤ cork p P.X 1 := by
  classical
  obtain ⟨v, hv, hker⟩ := orbit_criterion p hQ
  obtain ⟨u, hu, hku, hsupp⟩ := step_singular p F (by omega) h2 1 v hv hker
  -- an outside vertex exists
  have hQne : Nonempty Q.X := by
    by_contra h; rw [not_nonempty_iff] at h
    apply hv; funext q; exact (IsEmpty.false q).elim
  obtain ⟨q0⟩ := hQne
  have hρne : Nonempty ρ := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i0⟩ := hρne
  obtain ⟨y0, hy0, -⟩ : ∃ y0, y0 ∉ Set.range F.e ∧ y0 ≤ F.e (i0, q0) := by
    have hc := F.down_card i0 q0
    have hpos : 0 < (t - 1) * hgt q0 := by
      have : 1 ≤ hgt q0 := Finset.card_pos.mpr ⟨q0, by simp⟩
      have : 1 ≤ t - 1 := by omega
      positivity
    rw [← hc] at hpos
    obtain ⟨y0, hy⟩ := Finset.card_pos.mp hpos
    simp only [mem_filter, mem_univ, true_and] at hy
    exact ⟨y0, hy⟩
  let Mp := (Aw P.X 1).map (Int.cast : ℤ → ZMod p)
  let one : P.X → ZMod p := fun _ => 1
  have hone : Mp *ᵥ one = 0 := by
    funext x
    simp only [Mp, one, mulVec, dotProduct, Matrix.map_apply, mul_one, Pi.zero_apply]
    rw [← Int.cast_sum, Aw_one_rowsum, Int.cast_zero]
  have hli : LinearIndependent (ZMod p) ![u, one] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have hy := congrFun hab y0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one, hsupp y0 hy0, mul_zero, zero_add,
      mul_one, Pi.zero_apply] at hy
    subst hy
    simp only [zero_smul, add_zero] at hab
    refine ⟨?_, rfl⟩
    by_contra ha
    apply hu; funext x
    have := congrFun hab x
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_left ha
  unfold cork
  have hmem : ∀ i, ![u, one] i ∈ LinearMap.ker Mp.mulVecLin := by
    intro i; fin_cases i
    · simp [LinearMap.mem_ker, mulVecLin_apply, hku, Mp]
    · simp [LinearMap.mem_ker, mulVecLin_apply, hone, Mp]
  let f : Fin 2 → LinearMap.ker Mp.mulVecLin := fun i => ⟨![u, one] i, hmem i⟩
  have hf : LinearIndependent (ZMod p) f := by
    apply LinearIndependent.of_comp (LinearMap.ker Mp.mulVecLin).subtype
    exact hli
  have := hf.fintype_card_le_finrank
  simpa using this

/-- **Theorem 5.2, depth clause.** For `p ∤ t`, `p ∣ t^k - 1` iff `ord_p(t) ∣ k`. -/
theorem depth_periodic (p : ℕ) [Fact p.Prime] (t : ℕ) (k : ℕ) :
    ((t : ZMod p) ^ k = 1) ↔ orderOf (t : ZMod p) ∣ k :=
  orderOf_dvd_iff_pow_eq_one.symm

end PosetOrbit
