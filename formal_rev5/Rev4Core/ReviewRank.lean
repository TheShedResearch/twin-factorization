import Mathlib

/-! Independent review: the finite support rank argument.
This file does not claim Landau's asymptotic or the prime-grid construction. -/
open Matrix Finset
namespace ReviewRank

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]

/-- Extend a vector on a finite set by zero. -/
noncomputable def extend (T : Finset ι) : (T → F) →ₗ[F] (ι → F) where
  toFun x i := if h : i ∈ T then x ⟨i,h⟩ else 0
  map_add' x y := by funext i; by_cases h : i ∈ T <;> simp [h]
  map_smul' c x := by funext i; by_cases h : i ∈ T <;> simp [h]

theorem extend_inj (T : Finset ι) : Function.Injective (extend (F := F) T) := by
  intro x y h
  funext i
  have hi := congrFun h i.1
  simpa [extend, i.2] using hi

/-- If only rows in R can see coordinates in T, at least |T|-|R|
independent kernel modes exist. The two sets need not be disjoint. -/
theorem support_bound (M : Matrix ι ι F) (T R : Finset ι)
    (hzero : ∀ i ∉ R, ∀ j ∈ T, M i j = 0) :
    T.card - R.card ≤ Module.finrank F (LinearMap.ker M.mulVecLin) := by
  classical
  let restrict : (ι → F) →ₗ[F] (R → F) :=
    { toFun := fun z i => z i.1
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let A := M.mulVecLin.comp (extend (F := F) T)
  let B := restrict.comp A
  have hz (x : LinearMap.ker B) : M.mulVecLin (extend T x.1) = 0 := by
    funext i
    by_cases hi : i ∈ R
    · have h := congrFun (LinearMap.mem_ker.mp x.2) ⟨i,hi⟩
      exact h
    · change (∑ j, M i j * (extend T x.1) j) = 0
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : j ∈ T
      · simp [hzero i hi j hj]
      · simp [extend, hj]
  let E : LinearMap.ker B →ₗ[F] LinearMap.ker M.mulVecLin :=
    ((extend (F := F) T).comp (LinearMap.ker B).subtype).codRestrict _ (fun x => LinearMap.mem_ker.mpr (hz x))
  have hE : Function.Injective E := by
    intro x y h
    apply Subtype.ext
    apply extend_inj T
    exact congrArg Subtype.val h
  have h1 := LinearMap.finrank_le_finrank_of_injective hE
  have h2 := LinearMap.finrank_range_add_finrank_ker B
  have h3 := Submodule.finrank_le (LinearMap.range B)
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h2 h3
  omega

end ReviewRank
