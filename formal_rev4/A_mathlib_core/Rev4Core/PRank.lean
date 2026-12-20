import Rev4Core.DivAll

/-!
Revision 4 CANDIDATE (experimental; not part of frozen Revision 3).

**`p`-rank of a cokernel equals the `p`-corank of the matrix.** For a finite abelian group `G`, the
`p`-rank `rk_p G` (the number of cyclic factors of order divisible by `p`) is `dim_{𝔽_p} (𝔽_p ⊗ G)`.
We prove `dim_{𝔽_p} (𝔽_p ⊗ coker M) = dim ker (M mod p)` for every square integer matrix `M`
(right exactness of `⊗`, then rank–nullity). This turns the corank statements into the paper's
statements about `rk_p K(D_n)`.
Written by Claude Opus 5.5, 2026-12-07. Lean v4.37.0-rc2, Mathlib e47bb54. Standard axioms only.
-/

open Matrix Finset TensorProduct

namespace DivGraph

/-- `p`-rank of an abelian group: `dim_{𝔽_p} (𝔽_p ⊗_ℤ G)`. -/
noncomputable def rkp (p : ℕ) (G : Type*) [AddCommGroup G] : ℕ :=
  Module.finrank (ZMod p) (ZMod p ⊗[ℤ] G)

theorem rkp_coker_eq_cork (p : ℕ) [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) : rkp p (Twin.coker M) = cork p M := by
  classical
  set F := ZMod p
  set Mp := M.map (Int.cast : ℤ → F)
  let f := M.mulVecLin
  let g := (LinearMap.range f).mkQ
  have hfg : Function.Exact f g := by
    intro y; simp [g, Submodule.Quotient.mk_eq_zero]
  have hg : Function.Surjective g := Submodule.mkQ_surjective _
  let fb := f.baseChange F
  let gb := g.baseChange F
  have hex : Function.Exact fb gb := by
    have := lTensor_exact F hfg hg
    simpa only [fb, gb, LinearMap.baseChange_eq_ltensor] using this
  have hgb : Function.Surjective gb := by
    have := LinearMap.lTensor_surjective F hg
    simpa only [gb, LinearMap.baseChange_eq_ltensor] using this
  -- `F ⊗ coker M ≃ (F ⊗ ℤ^ι) / range fb`
  let E1 : ((F ⊗[ℤ] (ι → ℤ)) ⧸ LinearMap.range fb) ≃ₗ[F] F ⊗[ℤ] Twin.coker M :=
    hex.linearEquivOfSurjective hgb
  -- `F ⊗ ℤ^ι ≃ F^ι`
  let e : F ⊗[ℤ] (ι → ℤ) ≃ₗ[F] (ι → F) := TensorProduct.piScalarRight ℤ F F ι
  have hcomm : ∀ x, e (fb x) = Mp.mulVecLin (e x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul c v =>
      simp only [fb, f, LinearMap.baseChange_tmul, e, TensorProduct.piScalarRight_apply,
        TensorProduct.piScalarRightHom_tmul, mulVecLin_apply]
      funext i
      simp only [Mp, mulVec, dotProduct, Matrix.map_apply, zsmul_eq_mul, Int.cast_sum, Int.cast_mul,
        Finset.sum_mul]
      apply sum_congr rfl; intro j _; ring
    | add x y hx hy => simp only [map_add, hx, hy]
  have hrange : (LinearMap.range fb).map e.toLinearMap = LinearMap.range Mp.mulVecLin := by
    ext w; constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨e x, (hcomm x).symm⟩
    · rintro ⟨v, rfl⟩
      refine ⟨fb (e.symm v), ⟨e.symm v, rfl⟩, ?_⟩
      simp [hcomm]
  let E2 : ((F ⊗[ℤ] (ι → ℤ)) ⧸ LinearMap.range fb) ≃ₗ[F] ((ι → F) ⧸ LinearMap.range Mp.mulVecLin) :=
    Submodule.Quotient.equiv _ _ e hrange
  unfold rkp cork
  rw [← E1.finrank_eq, E2.finrank_eq]
  have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.range Mp.mulVecLin)
  have h2 := LinearMap.finrank_range_add_finrank_ker Mp.mulVecLin
  change _ = Module.finrank F (LinearMap.ker Mp.mulVecLin)
  omega

end DivGraph
