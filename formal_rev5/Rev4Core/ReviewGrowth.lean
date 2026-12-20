import Rev4Core.ReviewDivisorRank

/-! Analytic transfer from explicitly stated squarefree-counting limits.
The three normalized limits are hypotheses, not theorems of this file.
The Landau asymptotic and its consequences for the lower-order terms need
independent formalization to make the result unconditional. -/
open Finset Filter
open scoped Topology
namespace DivGraph

noncomputable def reviewScale (n k : ℕ) : ℝ :=
  (n : ℝ) * (Real.log (Real.log n))^(k-1) / Real.log n

lemma reviewScale_pos (k : ℕ) : ∀ᶠ n : ℕ in atTop, 0 < reviewScale n k := by
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp 1)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hnat : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have he := hN.trans_le hnat
  have hpos := (Real.exp_pos 1).trans he
  have hlog := Real.log_lt_log (Real.exp_pos 1) he
  rw [Real.log_exp] at hlog
  unfold reviewScale
  exact div_pos (mul_pos hpos (pow_pos (Real.log_pos hlog) _)) (by linarith)

theorem review_growth_conditional (p k : ℕ) [Fact p.Prime]
    (hk : 0 < k) (hpow : (2 : ZMod p)^k = 1)
    (hmain : Tendsto (fun n : ℕ => (reviewS n k : ℝ) / reviewScale n k)
      atTop (𝓝 (1 / ((k-1).factorial : ℝ))))
    (hhalf : Tendsto (fun n : ℕ => (reviewS (n/2) k : ℝ) / reviewScale n k)
      atTop (𝓝 (1 / (2 * ((k-1).factorial : ℝ)))))
    (hlower : Tendsto (fun n : ℕ =>
      ((∑ j ∈ Icc 1 (k-1), reviewS n j : ℕ) : ℝ) / reviewScale n k)
      atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (1 / (2 * ((k-1).factorial : ℝ)) - ε) * reviewScale n k ≤
        (rkp p (Twin.coker (Mred n)) : ℝ) := by
  have hlim := (hmain.sub hhalf).sub hlower
  have hcoeff : 1 / ((k-1).factorial : ℝ) -
      1 / (2 * ((k-1).factorial : ℝ)) - 0 =
      1 / (2 * ((k-1).factorial : ℝ)) := by ring
  rw [hcoeff] at hlim
  have hev := hlim.eventually (Ioi_mem_nhds (show
    1 / (2 * ((k-1).factorial : ℝ)) - ε <
      1 / (2 * ((k-1).factorial : ℝ)) by linarith))
  filter_upwards [hev, reviewScale_pos k] with n hn hpos
  have hcount := review_rank_bound_counts p n k hk hpow
  have hnat : reviewS n k ≤
      rkp p (Twin.coker (Mred n)) + reviewS (n/2) k +
        (∑ j ∈ Icc 1 (k-1), reviewS n j) := by omega
  have hreal : (reviewS n k : ℝ) ≤
      (rkp p (Twin.coker (Mred n)) : ℝ) + (reviewS (n/2) k : ℝ) +
        ((∑ j ∈ Icc 1 (k-1), reviewS n j : ℕ) : ℝ) := by exact_mod_cast hnat
  have hnorm : (reviewS n k : ℝ) / reviewScale n k -
      (reviewS (n/2) k : ℝ) / reviewScale n k -
      ((∑ j ∈ Icc 1 (k-1), reviewS n j : ℕ) : ℝ) / reviewScale n k ≤
      (rkp p (Twin.coker (Mred n)) : ℝ) / reviewScale n k := by
    rw [← sub_div, ← sub_div]
    exact (div_le_div_iff_of_pos_right hpos).2 (by linarith)
  exact (le_div_iff₀ hpos).mp (le_trans hn.le hnorm)

#print axioms review_growth_conditional
end DivGraph
