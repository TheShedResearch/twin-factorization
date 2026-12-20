import Rev4Core.PRank
import Rev4Core.ReviewRank

/-! Finite squarefree top-vertex bound from the independent Rev 4 review.
No asymptotic input is assumed. -/
open Matrix Finset
namespace DivGraph

/-- Top-half squarefree nonsink vertices having exactly k prime factors. -/
def reviewTop (n k : ℕ) : Finset (V n) :=
  univ.filter fun x => n / 2 < x.1 ∧ Squarefree x.1 ∧ x.1.primeFactors.card = k

/-- Possible nonzero constraint rows: squarefree nonsink vertices with fewer factors. -/
def reviewRows (n k : ℕ) : Finset (V n) :=
  univ.filter fun x => Squarefree x.1 ∧ x.1.primeFactors.card < k

lemma review_divisors_card {m : ℕ} (hm : Squarefree m) :
    m.divisors.card = 2 ^ m.primeFactors.card := by
  rw [Nat.card_divisors hm.ne_zero]
  calc
    _ = ∏ _p ∈ m.primeFactors, (2 : ℕ) := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [Nat.factorization_eq_one_of_squarefree hm
        (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)]
    _ = _ := by simp

lemma review_top_degree {n k : ℕ} {v : V n} (hv : v ∈ reviewTop n k) :
    deg n v.1 + 1 = 2 ^ k := by
  have h := Finset.mem_filter.mp hv |>.2
  have hvn := Finset.mem_Icc.mp v.2
  have hhalf : n < 2 * v.1 := by omega
  have hq1 : 1 ≤ n / v.1 := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hq2 : n / v.1 < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  have hq : n / v.1 = 1 := by omega
  have hd := deg_formula (n := n) (k := v.1) (by omega) hvn.2
  rw [review_divisors_card h.2.1, h.2.2, hq] at hd
  omega

lemma review_proper_divisor_row {n k : ℕ} {i j : V n}
    (hj : j ∈ reviewTop n k) (hne : i ≠ j) (hd : i.1 ∣ j.1) :
    i ∈ reviewRows n k := by
  have h := Finset.mem_filter.mp hj |>.2
  have hs := h.2.1.squarefree_of_dvd hd
  have hsub := Nat.primeFactors_mono hd h.2.1.ne_zero
  have hlt : i.1.primeFactors.card < j.1.primeFactors.card := by
    by_contra! hle
    have heq := Finset.eq_of_subset_of_card_le hsub hle
    apply hne
    apply Subtype.ext
    rw [← Nat.prod_primeFactors_of_squarefree hs,
      ← Nat.prod_primeFactors_of_squarefree h.2.1, heq]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, h.2.2 ▸ hlt⟩

lemma review_top_no_multiple {n k : ℕ} {i j : V n}
    (hj : j ∈ reviewTop n k) (hne : i ≠ j) : ¬ j.1 ∣ i.1 := by
  intro hd
  obtain ⟨a, ha⟩ := hd
  have hi := Finset.mem_Icc.mp i.2
  have h := Finset.mem_filter.mp hj |>.2
  have hjn := Finset.mem_Icc.mp j.2
  have h2 : 2 ≤ a := by
    rcases a with _ | _ | a
    · simp at ha; omega
    · exact False.elim (hne (Subtype.ext (by simpa using ha)))
    · omega
  have hmul := Nat.mul_le_mul_left j.1 h2
  omega

/-- The finite bound with top and proper-divisor row counts, equivalent to
the squarefree counting statement in the review. -/
theorem review_rank_bound (p n k : ℕ) [Fact p.Prime]
    (hpow : (2 : ZMod p)^k = 1) :
    (reviewTop n k).card - (reviewRows n k).card ≤
      rkp p (Twin.coker (Mred n)) := by
  rw [rkp_coker_eq_cork]
  unfold cork
  apply ReviewRank.support_bound
  intro i hi j hj
  simp only [Matrix.map_apply, Mred]
  by_cases hij : i = j
  · subst i
    rw [if_pos rfl]
    have hd := review_top_degree hj
    have hcast : (deg n j.1 : ZMod p) + 1 = (2 : ZMod p)^k := by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using
        congrArg (fun t : ℕ => (t : ZMod p)) hd
    rw [hpow] at hcast
    simpa using (add_right_cancel (b := (1 : ZMod p)) (hcast.trans (zero_add 1).symm))
  · rw [if_neg hij, if_neg]
    · simp
    · rintro (hd | hd)
      · exact hi (review_proper_divisor_row hj hij hd)
      · exact review_top_no_multiple hj hij hd
/-- S_k(n): positive squarefree integers at most n with k prime factors. -/
def reviewSq (n k : ℕ) : Finset ℕ :=
  (Icc 1 n).filter fun x => Squarefree x ∧ x.primeFactors.card = k

def reviewS (n k : ℕ) : ℕ := (reviewSq n k).card

lemma review_top_card (n k : ℕ) (hk : 0 < k) :
    (reviewTop n k).card = reviewS n k - reviewS (n / 2) k := by
  have h :
      (reviewTop n k).image Subtype.val = reviewSq n k \ reviewSq (n / 2) k := by
    ext x
    simp only [Finset.mem_image, reviewTop, Finset.mem_filter, Finset.mem_univ, true_and,
      reviewSq, Finset.mem_sdiff, Finset.mem_Icc]
    constructor
    · rintro ⟨v, ⟨hvhalf, hvsq, hvk⟩, rfl⟩
      have hvn := Finset.mem_Icc.mp v.2
      exact ⟨⟨⟨by omega, hvn.2⟩, hvsq, hvk⟩, by omega⟩
    · rintro ⟨⟨⟨hx1, hxn⟩, hxsq, hxk⟩, hnot⟩
      have hx2 : 2 ≤ x := by
        by_contra! h
        have hx : x = 1 := by omega
        subst x
        simp at hxk
        omega
      have hh : n / 2 < x := by
        by_contra! h
        exact hnot ⟨⟨hx1, h⟩, hxsq, hxk⟩
      exact ⟨⟨x, mem_Icc.mpr ⟨hx2,hxn⟩⟩, ⟨hh,hxsq,hxk⟩, rfl⟩
  have hsub : reviewSq (n/2) k ⊆ reviewSq n k := by
    intro x hx
    simp only [reviewSq, mem_filter, mem_Icc] at hx ⊢
    exact ⟨⟨hx.1.1, by omega⟩, hx.2⟩
  rw [← Finset.card_image_of_injective (reviewTop n k) Subtype.val_injective, h,
    Finset.card_sdiff_of_subset hsub]
  rfl

lemma review_rows_card_le (n k : ℕ) :
    (reviewRows n k).card ≤ ∑ j ∈ Icc 1 (k-1), reviewS n j := by
  have hsub : (reviewRows n k).image Subtype.val ⊆
      (Icc 1 (k-1)).biUnion (reviewSq n) := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
    have hr := (Finset.mem_filter.mp hv).2
    have hvn := Finset.mem_Icc.mp v.2
    have hpos : 0 < v.1.primeFactors.card :=
      Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
    apply Finset.mem_biUnion.mpr
    refine ⟨v.1.primeFactors.card, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hvn.2⟩, hr.1, rfl⟩
  rw [← Finset.card_image_of_injective (reviewRows n k) Subtype.val_injective]
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

/-- Exact finite counting formula from review p.8 (naturals use truncated subtraction). -/
theorem review_rank_bound_counts (p n k : ℕ) [Fact p.Prime]
    (hk : 0 < k) (hpow : (2 : ZMod p)^k = 1) :
    reviewS n k - reviewS (n/2) k - (∑ j ∈ Icc 1 (k-1), reviewS n j) ≤
      rkp p (Twin.coker (Mred n)) := by
  have h := review_rank_bound p n k hpow
  rw [review_top_card n k hk] at h
  have hr := review_rows_card_le n k
  omega

#print axioms review_rank_bound
#print axioms review_rank_bound_counts
end DivGraph
