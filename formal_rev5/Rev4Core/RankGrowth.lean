import Rev4Core.PRank

/-!
Revision 4 CANDIDATE (experimental; not part of frozen Revision 3).

**Theorem 4.2 (rank form) and Theorem 5.3 (rank growth).**

* `DivGraph.rank_all`: `rk_p K(D_n) ≥ ∑_m (r_m(n) - 1) · rk_p coker(G_m)` (all classes at once).
* `DivGraph.rank_ge_rr`: if `p ∣ g_m` then `rk_p K(D_n) ≥ r_m(n) - 1`.
* `DivGraph.rr_lower`: `r_m(n) ≥ (θ(n/m) - θ(n/(m+1))) / log n` for `n ≥ (m+1)²` (Chebyshev `θ`).
* `DivGraph.rank_growth`: if `p ∣ g_m` (`m ≥ 1`), then for every `ε > 0`, eventually
  `rk_p K(D_n) ≥ (1 - ε) · n / (m (m+1) log n)`; this is the paper's `(1 + o(1))` bound.
* `DivGraph.rank_tendsto_atTop`: `rk_p K(D_n) → ∞` for every prime `p`.

Analytic input: Mathlib's prime number theorem in the form `θ(x)/x → 1`
(`Chebyshev.tendsto_theta_div_atTop`), a proved theorem, and `log = o(id)`.
Written by Claude Opus 5.5, 2026-12-07. Lean v4.37.0-rc2, Mathlib e47bb54. Standard axioms only.
-/

open Matrix Finset Filter Real Chebyshev Nat
open scoped Topology

namespace DivGraph

/-- **Theorem 4.2, rank form, all classes at once.** -/
theorem rank_all (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ∑ m ∈ classes n, (rr n m - 1) * rkp p (Twin.coker (Gm m)) ≤ rkp p (Twin.coker (Mred n)) := by
  simp only [rkp_coker_eq_cork]; exact corank_all p n

lemma cork_pos_of_dvd (p : ℕ) [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (h : (p : ℤ) ∣ A.det) : 1 ≤ cork p A := by
  unfold cork
  have hdet : (A.map (Int.cast : ℤ → ZMod p)).det = 0 := by
    rw [show A.map (Int.cast : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix A from rfl,
      ← RingHom.map_det]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  apply Nat.one_le_iff_ne_zero.mpr
  intro h0
  rw [Submodule.finrank_eq_zero] at h0
  have : v ∈ LinearMap.ker (A.map (Int.cast : ℤ → ZMod p)).mulVecLin := by
    rw [LinearMap.mem_ker, mulVecLin_apply]; exact hMv
  rw [h0, Submodule.mem_bot] at this
  exact hv this

lemma rr_pos_mem {n m : ℕ} (h : 0 < rr n m) : m ∈ classes n := by
  obtain ⟨q, hq⟩ := Finset.card_pos.mp h
  obtain ⟨⟨h1, h2⟩, hp, -, hdiv⟩ := mem_classPrimes.mp hq
  simp only [classes, mem_filter, mem_Icc]
  refine ⟨⟨?_, ?_⟩, h⟩
  · rw [← hdiv]; exact (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
  · rw [← hdiv]; exact Nat.div_le_self _ _

/-- If `p ∣ g_m`, then `rk_p K(D_n) ≥ r_m(n) - 1`. -/
theorem rank_ge_rr (p : ℕ) [Fact p.Prime] (n m : ℕ) (hpm : (p : ℤ) ∣ (Gm m).det) :
    rr n m - 1 ≤ rkp p (Twin.coker (Mred n)) := by
  rw [rkp_coker_eq_cork]
  by_cases h : 0 < rr n m
  · have hmem := rr_pos_mem h
    calc rr n m - 1 = (rr n m - 1) * 1 := (mul_one _).symm
      _ ≤ (rr n m - 1) * cork p (Gm m) := Nat.mul_le_mul_left _ (cork_pos_of_dvd p _ hpm)
      _ ≤ ∑ m' ∈ classes n, (rr n m' - 1) * cork p (Gm m') :=
          Finset.single_le_sum (f := fun m' => (rr n m' - 1) * cork p (Gm m')) (by intros; positivity) hmem
      _ ≤ cork p (Mred n) := corank_all p n
  · omega

/-- Primes in `(n/(m+1), n/m]` belong to class `m` once `n ≥ (m+1)²`. -/
lemma sdiff_sub_classPrimes {n m : ℕ} (hm : 1 ≤ m) (hn : (m + 1) * (m + 1) ≤ n) :
    primesLE (n / m) \ primesLE (n / (m + 1)) ⊆ classPrimes n m := by
  intro q hq
  rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE] at hq
  obtain ⟨⟨hqm, hp⟩, hq2⟩ := hq
  have hlt : n / (m + 1) < q := by
    by_contra h; push_neg at h; exact hq2 ⟨h, hp⟩
  have h1 : n < q * (m + 1) := (Nat.div_lt_iff_lt_mul (by omega)).mp hlt
  have h2 : q * m ≤ n := (Nat.le_div_iff_mul_le (by omega)).mp hqm
  have hk : m + 1 ≤ n / (m + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr hn
  have hq3 : m + 1 < q := lt_of_le_of_lt hk hlt
  rw [mem_classPrimes]
  refine ⟨⟨hp.one_lt.le, ?_⟩, hp, ?_, ?_⟩
  · exact le_trans hqm (Nat.div_le_self _ _)
  · calc n < q * (m + 1) := h1
      _ ≤ q * q := Nat.mul_le_mul_left _ hq3.le
  · apply le_antisymm
    · have : n / q < m + 1 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by linarith)
      omega
    · exact (Nat.le_div_iff_mul_le hp.pos).mpr (by linarith)

/-- `θ(n/m) - θ(n/(m+1)) ≤ r_m(n) · log n` for `n ≥ (m+1)²`. -/
lemma theta_diff_le {n m : ℕ} (hm : 1 ≤ m) (hn : (m + 1) * (m + 1) ≤ n) :
    θ ((n : ℝ) / (m : ℕ)) - θ ((n : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤ (rr n m : ℝ) * Real.log n := by
  rw [theta_eq_sum_primesLE, theta_eq_sum_primesLE, Nat.floor_div_eq_div, Nat.floor_div_eq_div]
  have hsub : primesLE (n / (m + 1)) ⊆ primesLE (n / m) :=
    primesLE_mono (Nat.div_le_div_left (by omega) (by omega))
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  calc ∑ p ∈ primesLE (n / m) \ primesLE (n / (m + 1)), Real.log p
      ≤ ∑ _p ∈ primesLE (n / m) \ primesLE (n / (m + 1)), Real.log n := by
        apply Finset.sum_le_sum; intro p hp
        rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE] at hp
        have hp1 : 1 ≤ p := hp.1.2.one_lt.le
        have hpn : p ≤ n := le_trans hp.1.1 (Nat.div_le_self _ _)
        exact Real.log_le_log (by exact_mod_cast hp1) (by exact_mod_cast hpn)
    _ = (#(primesLE (n / m) \ primesLE (n / (m + 1))) : ℝ) * Real.log n := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (rr n m : ℝ) * Real.log n := by
        apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast (by nlinarith : 1 ≤ n)))
        exact_mod_cast Finset.card_le_card (sdiff_sub_classPrimes hm hn)

/-- **Theorem 5.3, rank growth.** If `p ∣ g_m` with `m ≥ 1`, then for every `ε > 0`, eventually
`rk_p K(D_n) ≥ (1 - ε) · n / (m (m+1) log n)`. -/
theorem rank_growth (p : ℕ) [Fact p.Prime] (m : ℕ) (hm : 1 ≤ m) (hpm : (p : ℤ) ∣ (Gm m).det)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (1 - ε) * ((n : ℝ) / ((m : ℝ) * ((m : ℝ) + 1) * Real.log n)) ≤ rkp p (Twin.coker (Mred n)) := by
  set c : ℝ := (m : ℝ) * ((m : ℝ) + 1) with hc
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hc0 : 0 < c := by positivity
  set δ : ℝ := ε / (2 * (2 * (m : ℝ) + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  -- `θ(x)/x → 1` along `x = n/m` and `x = n/(m+1)`
  have hT := Chebyshev.tendsto_theta_div_atTop
  have hA : Tendsto (fun n : ℕ => (n : ℝ) / (m : ℕ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by exact_mod_cast hm)
  have hB : Tendsto (fun n : ℕ => (n : ℝ) / ((m + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by positivity)
  have e1 := (hT.comp hA).eventually_const_lt (show 1 - δ < 1 by linarith)
  have e2 := (hT.comp hB).eventually_lt_const (show (1 : ℝ) < 1 + δ by linarith)
  -- `log n ≤ (ε / (2c)) · n` eventually
  have e3 : ∀ᶠ n : ℕ in atTop, Real.log n ≤ (ε / (2 * c)) * n := by
    have := Real.isLittleO_log_id_atTop.def (show 0 < ε / (2 * c) by positivity)
    have h' := tendsto_natCast_atTop_atTop.eventually this
    filter_upwards [h', eventually_ge_atTop 1] with n hn hn1
    have h0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
    simpa [Real.norm_eq_abs, abs_of_nonneg h0, abs_of_nonneg (show (0 : ℝ) ≤ n by positivity)] using hn
  filter_upwards [e1, e2, e3, eventually_ge_atTop ((m + 1) * (m + 1)), eventually_ge_atTop 3]
    with n h1 h2 h3 hn hn3
  simp only [Function.comp_apply] at h1 h2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hxA : (0 : ℝ) < (n : ℝ) / (m : ℕ) := by positivity
  have hxB : (0 : ℝ) < (n : ℝ) / ((m + 1 : ℕ) : ℝ) := by positivity
  rw [lt_div_iff₀ hxA] at h1
  rw [div_lt_iff₀ hxB] at h2
  have hdiff := theta_diff_le hm hn
  have hrk := rank_ge_rr p n m hpm
  have hrk' : (rr n m : ℝ) - 1 ≤ rkp p (Twin.coker (Mred n)) := by
    have : (rr n m : ℝ) - 1 ≤ ((rr n m - 1 : ℕ) : ℝ) := by
      rcases Nat.eq_zero_or_pos (rr n m) with h | h
      · simp [h]
      · rw [Nat.cast_sub h]; simp
    exact this.trans (by exact_mod_cast hrk)
  -- `r_m(n) · log n ≥ (1 - δ(2m+1)) · n / c`
  have hcast1 : ((m : ℕ) : ℝ) = (m : ℝ) := rfl
  have hcast2 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  rw [hcast2] at h2
  have key : (1 - δ) * ((n : ℝ) / m) - (1 + δ) * ((n : ℝ) / ((m : ℝ) + 1)) ≤ (rr n m : ℝ) * Real.log n := by
    rw [hcast2] at hdiff; linarith
  have key2 : (1 - δ * (2 * m + 1)) * ((n : ℝ) / c) ≤ (rr n m : ℝ) * Real.log n := by
    convert key using 1
    rw [hc]; field_simp
    try ring
  -- divide by `log n`
  have key3 : (1 - ε / 2) * ((n : ℝ) / (c * Real.log n)) ≤ rr n m := by
    have hδ' : δ * (2 * m + 1) = ε / 2 := by
      rw [hδ]; field_simp
      try ring
    rw [hδ'] at key2
    have e : (1 - ε / 2) * ((n : ℝ) / (c * Real.log n)) = ((1 - ε / 2) * ((n : ℝ) / c)) / Real.log n := by
      field_simp
    rw [e, div_le_iff₀ hlog]; exact key2
  have key4 : 1 ≤ (ε / 2) * ((n : ℝ) / (c * Real.log n)) := by
    rw [show (ε / 2) * ((n : ℝ) / (c * Real.log n)) = (ε / (2 * c)) * n / Real.log n by
      field_simp]
    rw [le_div_iff₀ hlog]; linarith
  linarith

/-- **Theorem 5.3, divergence.** For every prime `p`, `rk_p K(D_n) → ∞`. -/
theorem rank_tendsto_atTop (p : ℕ) [hp : Fact p.Prime] :
    Tendsto (fun n => (rkp p (Twin.coker (Mred n)) : ℝ)) atTop atTop := by
  obtain ⟨m, hm, hpm⟩ := every_prime_dvd_some_gm p hp.out
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set c : ℝ := (m : ℝ) * ((m : ℝ) + 1)
  have hc0 : 0 < c := by positivity
  -- `n / (c log n) → ∞`
  have hf : Tendsto (fun n : ℕ => (n : ℝ) / (c * Real.log n)) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    have := Real.isLittleO_log_id_atTop.def (show 0 < 1 / (c * (|b| + 1)) by positivity)
    have h' := tendsto_natCast_atTop_atTop.eventually this
    filter_upwards [h', eventually_ge_atTop 2] with n hn hn2
    have h0 : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hn' : Real.log n ≤ 1 / (c * (|b| + 1)) * n := by
      simpa [Real.norm_eq_abs, abs_of_pos h0, abs_of_nonneg (show (0 : ℝ) ≤ n by positivity)] using hn
    rw [le_div_iff₀ (by positivity)]
    have : c * Real.log n * (|b| + 1) ≤ n := by
      have := mul_le_mul_of_nonneg_left hn' (show 0 ≤ c * (|b| + 1) by positivity)
      rw [show c * (|b| + 1) * (1 / (c * (|b| + 1)) * n) = n by field_simp] at this
      linarith
    nlinarith [abs_nonneg b, le_abs_self b, mul_pos hc0 h0]
  apply tendsto_atTop_mono' atTop (rank_growth p m hm hpm (1 / 2) (by norm_num))
  have : Tendsto (fun n : ℕ => (1 - 1 / 2 : ℝ) * ((n : ℝ) / (c * Real.log n))) atTop atTop :=
    hf.const_mul_atTop (by norm_num)
  convert this using 2

end DivGraph
