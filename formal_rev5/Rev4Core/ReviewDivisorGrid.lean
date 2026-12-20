import Rev4Core.ReviewGrid
import Rev4Core.ReviewDivisorRank

/-! Finite prime-grid specialization. Existence of prime families in the
required intervals and identification of the paper's two residuals are separate. -/
open Matrix Finset
namespace DivGraph
variable {I α : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype α] [DecidableEq α]

theorem review_grid_rank (p n : ℕ) [Fact p.Prime]
    (e : (I → Option α) → V n) (he : Function.Injective e)
    (label : I × Option α → ℕ) (hl : Function.Injective label)
    (hgrid : ∀ x, e x ∈ reviewTop n (Fintype.card I))
    (hfac : ∀ x, (e x).1.primeFactors = univ.image (fun a : I => label (a,x a)))
    (hpow : (2 : ZMod p)^(Fintype.card I) = 1) :
    Fintype.card (I → α) ≤ rkp p (Twin.coker (Mred n)) := by
  classical
  rw [rkp_coker_eq_cork]
  unfold cork
  apply ReviewGrid.grid_bound_embed _ e he
  intro r
  have hentry (x : I → Option α) (hne : r ≠ e x) :
      (Mred n).map (Int.cast : ℤ → ZMod p) r (e x) =
      if r.1 ∣ (e x).1 then -1 else 0 := by
    simp only [Matrix.map_apply, Mred, if_neg hne]
    have hh := review_top_no_multiple (hgrid x) hne
    by_cases hd : r.1 ∣ (e x).1 <;> simp [hd, hh]
  by_cases hrow : ∃ z, e z = r
  · obtain ⟨z,rfl⟩ := hrow
    have hz (x : I → Option α) :
        (Mred n).map (Int.cast : ℤ → ZMod p) (e z) (e x) = 0 := by
      by_cases h : e z = e x
      · simp only [h, Matrix.map_apply, Mred, if_pos rfl]
        have hd := review_top_degree (hgrid x)
        have hcast : (deg n (e x).1 : ZMod p) + 1 = (2 : ZMod p)^(Fintype.card I) := by
          simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using
            congrArg (fun t : ℕ => (t : ZMod p)) hd
        rw [hpow] at hcast
        simpa using (add_right_cancel (b := (1 : ZMod p)) (hcast.trans (zero_add 1).symm))
      · rw [hentry x h]
        simp [review_top_no_multiple (hgrid z) (Ne.symm h)]
    exact ⟨Classical.choice ‹Nonempty I›, fun x y _ => (hz x).trans (hz y).symm⟩
  push_neg at hrow
  have hn (x : I → Option α) : r ≠ e x := Ne.symm (hrow x)
  by_cases hhit : ∃ z, r.1 ∣ (e z).1
  · obtain ⟨z,hd⟩ := hhit
    have hsq (x : I → Option α) : Squarefree (e x).1 :=
      (Finset.mem_filter.mp (hgrid x)).2.2.1
    have hs := (hsq z).squarefree_of_dvd hd
    have hsub := Nat.primeFactors_mono hd (hsq z).ne_zero
    have hneq : r.1.primeFactors ≠ (e z).1.primeFactors := by
      intro hh
      apply hn z
      apply Subtype.ext
      rw [← Nat.prod_primeFactors_of_squarefree hs, ← Nat.prod_primeFactors_of_squarefree (hsq z), hh]
    have hmiss : ∃ a : I, label (a,z a) ∉ r.1.primeFactors := by
      by_contra! hall
      apply hneq
      apply Finset.Subset.antisymm hsub
      rw [hfac]
      intro q hq
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hq
      exact hall a
    obtain ⟨a,ha⟩ := hmiss
    have hiff (x : I → Option α) :
        r.1 ∣ (e x).1 ↔ r.1.primeFactors ⊆ (e x).1.primeFactors := by
      simpa only [Nat.prod_primeFactors_of_squarefree hs] using
        (Nat.prod_primeFactors_dvd_iff (n := r.1) (hsq x).ne_zero)
    have hdir (x y : I → Option α) (hxy : ∀ j, j ≠ a → x j = y j) :
        r.1.primeFactors ⊆ (e x).1.primeFactors →
        r.1.primeFactors ⊆ (e y).1.primeFactors := by
      intro hx q hq
      have hz := hsub hq
      rw [hfac] at hz
      obtain ⟨b,_,hb⟩ := Finset.mem_image.mp hz
      have hba : b ≠ a := by
        intro h; subst b; exact ha (hb ▸ hq)
      have hxp := hx hq
      rw [hfac] at hxp
      obtain ⟨c,_,hc⟩ := Finset.mem_image.mp hxp
      have hcb : c = b := congrArg Prod.fst (hl (hc.trans hb.symm))
      subst c
      rw [hfac]
      exact Finset.mem_image.mpr ⟨b,Finset.mem_univ _,by rw [← hxy b hba, hc]⟩
    refine ⟨a,fun x y hxy => ?_⟩
    rw [hentry x (hn x), hentry y (hn y)]
    have hsame : (r.1 ∣ (e x).1) ↔ (r.1 ∣ (e y).1) := by
      rw [hiff, hiff]
      exact ⟨hdir x y hxy, hdir y x (fun j hj => (hxy j hj).symm)⟩
    simp only [hsame]
  · push_neg at hhit
    exact ⟨Classical.choice ‹Nonempty I›,fun x y _ => by
      rw [hentry x (hn x), hentry y (hn y)]
      simp [hhit]⟩

#print axioms review_grid_rank
end DivGraph
