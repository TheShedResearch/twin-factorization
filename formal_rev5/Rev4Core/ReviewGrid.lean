import Mathlib

/-! Abstract equal-side grid kernel construction. Each coordinate has one anchor
(none) and a set of free points (some). A row which ignores a coordinate pairs
the anchor with the corresponding free point, so every signed tensor mode cancels.
This is not yet an instantiation on divisibility graphs. -/
open Matrix Finset
namespace ReviewGrid

variable {F I α ρ : Type*} [Field F] [Fintype I] [DecidableEq I]
  [Fintype α] [DecidableEq α] [Fintype ρ]

def delta (a : α) (x : Option α) : F :=
  if x = some a then 1 else if x = none then -1 else 0

def weight (z : I → α) (x : I → Option α) : F :=
  ∏ i, delta (F := F) (z i) (x i)

lemma delta_sum (a : α) : ∑ x : Option α, delta (F := F) a x = 0 := by
  rw [Fintype.sum_option]
  simp [delta]

lemma weight_inner (z x : I → α) :
    weight (F := F) z (fun i => some (x i)) = if z = x then 1 else 0 := by
  classical
  by_cases h : z = x
  · subst x; simp [weight, delta]
  · rw [if_neg h]
    push_neg at h
    have h' : ∃ i, z i ≠ x i := by
      by_contra! hn
      exact h (funext hn)
    obtain ⟨i, hi⟩ := h'
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [delta, Ne.symm hi]

/-- Tensor cancellation along a coordinate ignored by the row. -/
lemma cancel (z : I → α) (f : (I → Option α) → F) (a : I)
    (hf : ∀ x y, (∀ j, j ≠ a → x j = y j) → f x = f y) :
    ∑ x, f x * weight z x = 0 := by
  classical
  let e := Equiv.funSplitAt a (Option α)
  have heq :
      ∑ x, f x * weight z x =
      ∑ q : Option α × ({j // j ≠ a} → Option α),
        f (e.symm q) * weight z (e.symm q) := by
    exact Fintype.sum_equiv e _ _ (fun x => by simp)
  rw [heq, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro y _
  have hterm (b : Option α) :
      f (e.symm (b,y)) * weight z (e.symm (b,y)) =
      (f (e.symm (none,y)) * ∏ j ∈ (univ : Finset I).erase a,
        delta (z j) ((e.symm (none,y)) j)) * delta (z a) b := by
    have hpass : ∀ j, j ≠ a → e.symm (b,y) j = e.symm (none,y) j := by
      intro j hj
      simp [e, Equiv.funSplitAt, Equiv.piSplitAt, hj]
    have hfa := hf _ _ hpass
    have hb : e.symm (b,y) a = b := by
      simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
    unfold weight
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ a), hb, hfa]
    have hp : (∏ j ∈ (univ : Finset I).erase a, delta (F := F) (z j) (e.symm (b,y) j)) =
        ∏ j ∈ (univ : Finset I).erase a, delta (F := F) (z j) (e.symm (none,y) j) := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [hpass j (Finset.mem_erase.mp hj).1]
    rw [hp, mul_assoc]
  simp_rw [hterm, ← Finset.mul_sum, delta_sum, mul_zero]

/-- A row-independent-coordinate matrix has at least |α|^|I| kernel modes. -/
theorem grid_bound (M : Matrix ρ (I → Option α) F)
    (hrows : ∀ r, ∃ a : I,
      ∀ x y, (∀ j, j ≠ a → x j = y j) → M r x = M r y) :
    Fintype.card (I → α) ≤ Module.finrank F (LinearMap.ker M.mulVecLin) := by
  classical
  let W : Matrix (I → Option α) (I → α) F := fun x z => weight z x
  have hW (c : (I → α) → F) (x : I → α) :
      W.mulVecLin c (fun i => some (x i)) = c x := by
    change ∑ z, weight z (fun i => some (x i)) * c z = c x
    simp [weight_inner]
  have hinj : Function.Injective W.mulVecLin := by
    intro x y h
    funext z
    have hh := congrFun h (fun i => some (z i))
    rw [hW, hW] at hh
    exact hh
  have hzero : M * W = 0 := by
    ext r z
    change (∑ x, M r x * weight z x) = 0
    obtain ⟨a, ha⟩ := hrows r
    exact cancel z (M r) a ha
  let E : ((I → α) → F) →ₗ[F] LinearMap.ker M.mulVecLin :=
    W.mulVecLin.codRestrict _ (fun c => by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hzero]
      simp)
  have hE : Function.Injective E := fun x y h => hinj (congrArg Subtype.val h)
  simpa only [Module.finrank_fintype_fun_eq_card] using LinearMap.finrank_le_finrank_of_injective hE

/-- Embed the entire grid in the columns of a larger matrix. The resulting
kernel modes extend by zero outside the grid. -/
theorem grid_bound_embed {J : Type*} [Fintype J] [DecidableEq J]
    (M : Matrix ρ J F) (e : (I → Option α) → J) (he : Function.Injective e)
    (hrows : ∀ r, ∃ a : I,
      ∀ x y, (∀ j, j ≠ a → x j = y j) → M r (e x) = M r (e y)) :
    Fintype.card (I → α) ≤ Module.finrank F (LinearMap.ker M.mulVecLin) := by
  classical
  let P : Matrix J (I → Option α) F := fun v x => if e x = v then 1 else 0
  have hp (c : (I → Option α) → F) (x : I → Option α) :
      P.mulVecLin c (e x) = c x := by
    change ∑ z, (if e z = e x then (1 : F) else 0) * c z = c x
    simp [he.eq_iff]
  have hinj : Function.Injective P.mulVecLin := by
    intro x y h
    funext z
    have hh := congrFun h (e z)
    rw [hp, hp] at hh
    exact hh
  let N : Matrix ρ (I → Option α) F := fun r x => M r (e x)
  have hMP : M * P = N := by
    ext r x
    change ∑ j, M r j * (if e x = j then (1 : F) else 0) = M r (e x)
    simp
  let E : LinearMap.ker N.mulVecLin →ₗ[F] LinearMap.ker M.mulVecLin :=
    (P.mulVecLin.comp (LinearMap.ker N.mulVecLin).subtype).codRestrict _ (fun c => by
      rw [LinearMap.mem_ker]
      change M.mulVecLin (P.mulVecLin c.1) = 0
      rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hMP]
      exact LinearMap.mem_ker.mp c.2)
  have hE : Function.Injective E := by
    intro x y h
    apply Subtype.ext
    exact hinj (congrArg Subtype.val h)
  exact (grid_bound N hrows).trans (LinearMap.finrank_le_finrank_of_injective hE)

#print axioms grid_bound
#print axioms grid_bound_embed
end ReviewGrid
