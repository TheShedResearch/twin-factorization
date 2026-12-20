import Mathlib
import PaperLib.RingTheory.CohenMacaulay.Miyata
/-
Revision 4 CANDIDATE (experimental; not part of frozen Revision 3).
Environment: Lean 4 v4.36.0; google-deepmind/formal-papers (PaperLib) commit
91adefe6461210c45db016e24d90cbff62062886, which pins Mathlib v4.36.0 and TauCeti v4.36.0
(full resolved versions in lake-manifest.json). Written by Claude Opus 5.5, 2026-12-06.
No `sorry`; standard axioms only (see BUILD_LOG.txt / AXIOMS.txt).
-/

/-!
Revision 4 candidate, experimental: Theorem 3.7(a) for finite abelian groups.
A short exact sequence `0 → A → B → C → 0` of finite abelian groups splits iff `B ≃ A × C`.
The hard direction is Miyata's theorem, taken from PaperLib
(`Module.exists_section_of_linearEquiv_prod_of_isFiniteLength`, fully proved, standard axioms).
-/

namespace TwinSplit

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

theorem splits_iff_nonempty_equiv_prod [Finite B] [Finite C]
    (f : A →ₗ[ℤ] B) (g : B →ₗ[ℤ] C) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g) :
    (∃ s : C →ₗ[ℤ] B, g ∘ₗ s = LinearMap.id) ↔ Nonempty (B ≃ₗ[ℤ] A × C) := by
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨((Function.Exact.splitSurjectiveEquiv hfg hf) ⟨s, hs⟩).1⟩
  · intro h
    have hB : IsFiniteLength ℤ B :=
      (isFiniteLength_iff_isNoetherian_isArtinian).mpr ⟨inferInstance, isArtinian_of_finite⟩
    haveI : Module.Finite ℤ C := Module.Finite.of_finite
    exact Module.exists_section_of_linearEquiv_prod_of_isFiniteLength hf hg hfg hB h

end TwinSplit

