import Mathlib

/-!
Revision 4 candidate, experimental: Theorem 3.7(b), global form.
A short exact sequence `0 → A → B → C → 0` of finite abelian groups with `gcd(|A|, |C|) = 1`
splits: `B ≃ A × C`, compatibly with the maps. Pure Mathlib; no new axioms.
-/

namespace TwinSplit

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

theorem exists_retraction_of_coprime [Finite A] [Finite C]
    (f : A →ₗ[ℤ] B) (g : B →ₗ[ℤ] C) (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hcop : Nat.Coprime (Nat.card A) (Nat.card C)) :
    ∃ l : B →ₗ[ℤ] A, l ∘ₗ f = LinearMap.id := by
  set n := Nat.card C
  have hmem : ∀ b : B, n • b ∈ LinearMap.range f := by
    intro b
    rw [← hfg.linearMap_ker_eq, LinearMap.mem_ker, map_nsmul, card_nsmul_eq_zero']
  let e := LinearEquiv.ofInjective f hf
  let φ : B →ₗ[ℤ] A :=
    { toFun := fun b => e.symm ⟨n • b, hmem b⟩
      map_add' := fun x y => by
        rw [← map_add]; congr 1; ext; simp [smul_add]
      map_smul' := fun c x => by
        rw [RingHom.id_apply, ← map_zsmul]; congr 1; ext; simp [smul_comm c n x] }
  have hφ : ∀ a, φ (f a) = n • a := by
    intro a
    apply e.injective
    ext
    simp [φ, e, LinearEquiv.ofInjective_apply]
  -- Bezout: |A| * x + n * y = 1
  have hgcd : Int.gcd (Nat.card A) n = 1 := by simpa [Int.gcd_natCast_natCast] using hcop
  obtain ⟨x, y, hxy⟩ : ∃ x y : ℤ, (Nat.card A : ℤ) * x + (n : ℤ) * y = 1 := by
    refine ⟨Int.gcdA (Nat.card A) n, Int.gcdB (Nat.card A) n, ?_⟩
    rw [← Int.gcd_eq_gcd_ab, hgcd]; rfl
  refine ⟨y • φ, ?_⟩
  ext a
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply, hφ, LinearMap.id_coe, id_eq]
  have hA : (Nat.card A : ℤ) • a = 0 := by rw [natCast_zsmul, card_nsmul_eq_zero']
  calc y • n • a = ((n : ℤ) * y) • a := by rw [← natCast_zsmul, smul_smul, mul_comm]
    _ = (1 - (Nat.card A : ℤ) * x) • a := by rw [← hxy]; ring_nf
    _ = a := by rw [sub_smul, one_smul, mul_comm, mul_smul, hA, smul_zero, sub_zero]

/-- **Theorem 3.7(b), global form.** If `gcd(|A|, |C|) = 1`, the sequence splits: `B ≃ A × C`. -/
noncomputable def splitOfCoprime [Finite A] [Finite C]
    (f : A →ₗ[ℤ] B) (g : B →ₗ[ℤ] C) (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hg : Function.Surjective g) (hcop : Nat.Coprime (Nat.card A) (Nat.card C)) :
    B ≃ₗ[ℤ] A × C :=
  ((Function.Exact.splitInjectiveEquiv hfg hg)
    ⟨(exists_retraction_of_coprime f g hf hfg hcop).choose,
     (exists_retraction_of_coprime f g hf hfg hcop).choose_spec⟩).1

end TwinSplit

#print axioms TwinSplit.splitOfCoprime
