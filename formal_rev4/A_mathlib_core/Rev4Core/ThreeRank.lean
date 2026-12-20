import Rev4Core.RankGrowth

/-!
Revision 4 CANDIDATE (experimental; not part of frozen Revision 3).

**Theorem 5.5, conditional on an explicitly stated short-interval prime hypothesis.**

* `DivGraph.cork3_Gm`: `cork_3(G_m) ≥ r_1(m) - 1` (nested forced vectors: the primes `l ∈ (m/2, m]`
  are pairwise uncoupled vertices of `G_m` with diagonal `3`).
* `DivGraph.rank3_lower`: `rk_3 K(D_n) ≥ ∑_m (r_m(n) - 1)(r_1(m) - 1)`.
* `DivGraph.ShortIntervalPrimes`: the hypothesis, stated as a `Prop` (NOT an axiom). It is the lower
  half of Huxley's prime number theorem in short intervals for intervals `(x - h, x]` with
  `h ≥ x^{2/3}` (Huxley 1972 covers `h ≥ x^{7/12+ε}`).
* `DivGraph.rank3_huxley`: under that hypothesis, for every `ε > 0`, eventually
  `rk_3 K(D_n) ≥ (1/2 - ε) · n log log n / log n`.

Written by Claude Opus 5.5, 2026-12-07. Lean v4.37.0-rc2, Mathlib e47bb54. Standard axioms only;
the hypothesis enters only as an explicit argument of `rank3_huxley`.
-/

open Matrix Finset Filter Real Chebyshev Nat
open scoped Topology

set_option linter.unusedSectionVars false

namespace DivGraph

/-! ### Nested forced vectors in `G_m` -/

lemma class1_facts {m l : ℕ} (hl : l ∈ classPrimes m 1) :
    l.Prime ∧ 1 ≤ l ∧ l ≤ m ∧ m < 2 * l := by
  obtain ⟨⟨h1, h2⟩, hp, -, hdiv⟩ := mem_classPrimes.mp hl
  refine ⟨hp, h1, h2, ?_⟩
  have : m / l < 2 := by omega
  exact (Nat.div_lt_iff_lt_mul hp.pos).mp this |>.trans_le (by rw [mul_comm])

/-- the vertex `l` of `G_m` (index `l - 1`). -/
def fib1 (m : ℕ) : (Σ _ : Unit, {l // l ∈ classPrimes m 1} × Fin 1) → Fin m :=
  fun t => ⟨t.2.1.1 - 1, by have := class1_facts t.2.1.2; omega⟩

lemma fib1_val (m : ℕ) (t : Σ _ : Unit, {l // l ∈ classPrimes m 1} × Fin 1) :
    (fib1 m t).1 + 1 = t.2.1.1 := by
  have := class1_facts t.2.1.2; simp only [fib1]; omega

lemma fib1_injective (m : ℕ) : Function.Injective (fib1 m) := by
  rintro ⟨⟨⟩, l, s⟩ ⟨⟨⟩, l', s'⟩ h
  have hl : l = l' := Subtype.ext (by
    rw [← fib1_val m ⟨(), (l, s)⟩, ← fib1_val m ⟨(), (l', s')⟩, h])
  subst hl
  have : s = s' := Subsingleton.elim _ _
  subst this; rfl

lemma deg_class1 {m l : ℕ} (hl : l ∈ classPrimes m 1) : deg m l = 1 := by
  obtain ⟨hp, h1, h2, h3⟩ := class1_facts hl
  have f := deg_formula (n := m) (k := l) h1 h2
  have hd : #l.divisors = 2 := by
    rw [Nat.Prime.divisors hp]; exact card_pair (Nat.Prime.one_lt hp).ne
  have hq : m / l = 1 := (mem_classPrimes.mp hl).2.2.2
  omega

lemma Gm_fib1 (m : ℕ) (i : {l // l ∈ classPrimes m 1}) (s : Fin 1) (i' : {l // l ∈ classPrimes m 1})
    (s' : Fin 1) :
    Gm m (fib1 m ⟨(), (i, s)⟩) (fib1 m ⟨(), (i', s')⟩) = if i = i' then 3 else 0 := by
  have hv := fib1_val m ⟨(), (i, s)⟩
  have hv' := fib1_val m ⟨(), (i', s')⟩
  simp only at hv hv'
  by_cases hii : i = i'
  · subst hii
    have hs : s = s' := Subsingleton.elim _ _
    subst hs
    simp only [Gm, if_pos rfl, hv, deg_class1 i.2]
    obtain ⟨hp, -⟩ := class1_facts i.2
    rw [Nat.Prime.divisors hp, card_pair (Nat.Prime.one_lt hp).ne]; norm_num
  · have hne : fib1 m ⟨(), (i, s)⟩ ≠ fib1 m ⟨(), (i', s')⟩ := fun h => by
      have := fib1_injective m h
      simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, true_and] at this
      exact hii this.1
    simp only [Gm, if_neg hne, if_neg hii, hv, hv']
    have hp := (class1_facts i.2).1
    have hp' := (class1_facts i'.2).1
    have hq : i.1 ≠ i'.1 := fun h => hii (Subtype.ext h)
    rw [if_neg]
    rintro (h | h)
    · exact hq ((Nat.prime_dvd_prime_iff_eq hp hp').mp h)
    · exact hq ((Nat.prime_dvd_prime_iff_eq hp' hp).mp h).symm

lemma Gm_core1 (m : ℕ) (x : Fin m) (hx : x ∈ MultiTwin.core (fib1 m))
    (i : {l // l ∈ classPrimes m 1}) (s : Fin 1) :
    Gm m x (fib1 m ⟨(), (i, s)⟩) = if x.1 + 1 = 1 then -1 else 0 := by
  have hv := fib1_val m ⟨(), (i, s)⟩
  simp only at hv
  obtain ⟨hp, h1, h2, h3⟩ := class1_facts i.2
  have hne : x ≠ fib1 m ⟨(), (i, s)⟩ := fun h => by
    simp only [MultiTwin.core, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and] at hx
    exact hx ⟨_, h.symm⟩
  have hxv : x.1 + 1 ≠ i.1 := fun h => hne (Fin.ext (by omega))
  simp only [Gm, if_neg hne, hv]
  have key : (x.1 + 1 ∣ i.1 ∨ i.1 ∣ x.1 + 1) ↔ x.1 + 1 = 1 := by
    constructor
    · rintro (h | h)
      · rcases (Nat.dvd_prime hp).mp h with h' | h'
        · exact h'
        · exact absurd h' hxv
      · exfalso
        obtain ⟨c, hc⟩ := h
        have hxm : x.1 + 1 ≤ m := x.2
        rcases c with _ | _ | c
        · omega
        · exact hxv (by omega)
        · nlinarith
    · intro h; left; rw [h]; exact one_dvd _
  simp only [key]

/-- **Nested bound.** `cork_3(G_m) ≥ r_1(m) - 1`. -/
theorem cork3_Gm (m : ℕ) : rr m 1 - 1 ≤ cork 3 (Gm m) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  rcases (classPrimes m 1).eq_empty_or_nonempty with he | hne
  · simp [rr, he]
  have h := MultiTwin.corank_bound (F := ZMod 3) (fib1 m) (fib1_injective m)
    ((Gm m).map (Int.cast : ℤ → ZMod 3)) (fun _ => (0 : Matrix (Fin 1) (Fin 1) (ZMod 3)))
    (by
      rintro ⟨⟩ i s i' s'
      simp only [Matrix.map_apply, Gm_fib1]
      split_ifs
      · simp only [Matrix.zero_apply]; rfl
      · simp)
    (by intro k k' _ _ h; exact absurd (Subsingleton.elim k k') h)
    (by rintro x hx ⟨⟩ i i' s; simp only [Matrix.map_apply, Gm_core1 m x hx])
    (by
      rintro x hx ⟨⟩ i i' s
      have hs : ∀ a b : Fin m, Gm m a b = Gm m b a := fun a b => by
        rw [← Aw_two]; exact Aw_symm m 2 a b
      simp only [Matrix.map_apply, hs _ x, Gm_core1 m x hx])
    (fun _ => ⟨(classPrimes m 1).min' hne, min'_mem _ _⟩)
  have hk : Module.finrank (ZMod 3)
      (LinearMap.ker (0 : Matrix (Fin 1) (Fin 1) (ZMod 3)).mulVecLin) = 1 := by
    rw [Matrix.mulVecLin_zero, LinearMap.ker_zero, finrank_top, Module.finrank_fin_fun]
  rw [Fintype.sum_unique, hk, mul_one, Fintype.card_coe] at h
  exact h

/-- `rk_3 K(D_n) ≥ ∑_m (r_m(n) - 1)(r_1(m) - 1)`. -/
theorem rank3_lower (n : ℕ) :
    ∑ m ∈ classes n, (rr n m - 1) * (rr m 1 - 1) ≤ rkp 3 (Twin.coker (Mred n)) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  rw [rkp_coker_eq_cork]
  calc ∑ m ∈ classes n, (rr n m - 1) * (rr m 1 - 1)
      ≤ ∑ m ∈ classes n, (rr n m - 1) * cork 3 (Gm m) :=
        Finset.sum_le_sum (fun m _ => Nat.mul_le_mul_left _ (cork3_Gm m))
    _ ≤ cork 3 (Mred n) := corank_all 3 n

/-! ### The short-interval hypothesis -/

/-- number of primes in `(a, b]`. -/
noncomputable def primesIn (a b : ℝ) : ℕ := #(primesLE ⌊b⌋₊ \ primesLE ⌊a⌋₊)

/-- **Hypothesis (not an axiom).** Lower half of the prime number theorem in short intervals
`(x - h, x]` for `x^{2/3} ≤ h ≤ x` (stated as `x² ≤ h³`), uniformly in `h`. It follows from
Huxley's theorem (1972), which covers `h ≥ x^{7/12+ε}`; it is not proved here. -/
def ShortIntervalPrimes : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ x : ℝ in atTop, ∀ h : ℝ, 0 < h → h ≤ x → x ^ 2 ≤ h ^ 3 →
    (1 - δ) * (h / Real.log x) ≤ primesIn (x - h) x

/-! ### Elementary estimates -/

/-- classes are disjoint, so `∑_{m ∈ S} r_m(n) ≤ π(n)`. -/
lemma sum_rr_le (n : ℕ) (S : Finset ℕ) : ∑ m ∈ S, rr n m ≤ #(primesLE n) := by
  have hdisj : (S : Set ℕ).PairwiseDisjoint (classPrimes n) := by
    intro m _ m' _ hmm
    rw [Function.onFun, Finset.disjoint_left]
    intro q h1 h2
    exact hmm ((mem_classPrimes.mp h1).2.2.2.symm.trans (mem_classPrimes.mp h2).2.2.2)
  have hsub : S.biUnion (classPrimes n) ⊆ primesLE n := by
    intro q hq
    obtain ⟨m, -, hq⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨⟨-, h2⟩, hp, -⟩ := mem_classPrimes.mp hq
    exact Nat.mem_primesLE.mpr ⟨h2, hp⟩
  calc ∑ m ∈ S, rr n m = #(S.biUnion (classPrimes n)) := (card_biUnion hdisj).symm
    _ ≤ #(primesLE n) := card_le_card hsub

lemma rr_one_le (m : ℕ) : rr m 1 ≤ m := by
  have : classPrimes m 1 ⊆ Icc 1 m := filter_subset _ _
  unfold rr; simpa using card_le_card this

/-- per-term telescoping bound. -/
lemma loglog_step {k : ℝ} (hk : 2 ≤ k) :
    Real.log (Real.log (k + 1)) - Real.log (Real.log k) ≤ 1 / (k * Real.log k) := by
  have hk0 : 0 < k := by linarith
  have hl : 0 < Real.log k := Real.log_pos (by linarith)
  have hl1 : 0 < Real.log (k + 1) := Real.log_pos (by linarith)
  have h1 : Real.log (Real.log (k + 1)) - Real.log (Real.log k) =
      Real.log (Real.log (k + 1) / Real.log k) := by rw [Real.log_div hl1.ne' hl.ne']
  have h2 : Real.log (Real.log (k + 1) / Real.log k) ≤ Real.log (k + 1) / Real.log k - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h3 : Real.log (k + 1) - Real.log k ≤ 1 / k := by
    rw [← Real.log_div (by linarith) hk0.ne']
    have := Real.log_le_sub_one_of_pos (show 0 < (k + 1) / k by positivity)
    have e : (k + 1) / k - 1 = 1 / k := by field_simp; ring
    linarith
  have h4 : Real.log (k + 1) / Real.log k - 1 = (Real.log (k + 1) - Real.log k) / Real.log k := by
    field_simp
  rw [h1]
  calc _ ≤ (Real.log (k + 1) - Real.log k) / Real.log k := h4 ▸ h2
    _ ≤ (1 / k) / Real.log k := div_le_div_of_nonneg_right h3 hl.le
    _ = 1 / (k * Real.log k) := by field_simp

/-- `∑_{m=a}^{b} 1/((m+1) log m) ≥ log log (b+2) - log log (a+1)` for `a ≥ 2`. -/
lemma sum_inv_loglog (a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b + 1) :
    Real.log (Real.log ((b : ℝ) + 2)) - Real.log (Real.log ((a : ℝ) + 1)) ≤
      ∑ m ∈ Icc a b, 1 / (((m : ℝ) + 1) * Real.log m) := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases hab' : a ≤ b + 1
    · rw [Finset.sum_Icc_succ_top (by omega)]
      have ih' := ih hab'
      have hstep := loglog_step (k := (b : ℝ) + 2) (by have : (0 : ℝ) ≤ b := b.cast_nonneg; linarith)
      have hmono : 1 / (((b : ℝ) + 2) * Real.log ((b : ℝ) + 2)) ≤
          1 / ((((b + 1 : ℕ) : ℝ) + 1) * Real.log ((b + 1 : ℕ) : ℝ)) := by
        push_cast
        have hb1 : (2 : ℝ) ≤ (b : ℝ) + 1 := by
          have : (a : ℝ) ≤ b + 1 := by exact_mod_cast hab'
          have : (2 : ℝ) ≤ a := by exact_mod_cast ha
          linarith
        have hl : 0 < Real.log ((b : ℝ) + 1) := Real.log_pos (by linarith)
        apply one_div_le_one_div_of_le (by positivity)
        have : (b : ℝ) + 1 + 1 = (b : ℝ) + 2 := by ring
        rw [this]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.log_le_log (by linarith) (by linarith)
      have e : ((b + 1 : ℕ) : ℝ) + 2 = (b : ℝ) + 2 + 1 := by push_cast; ring
      rw [e]
      linarith
    · have hab2 : a = b + 2 := by omega
      subst hab2
      have : Icc (b + 2) (b + 1) = ∅ := by ext x; simp
      rw [this, sum_empty]
      have e : ((b + 1 : ℕ) : ℝ) + 2 = ((b + 2 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [e]; simp

/-- the summation range: largest `y` with `y (y+1)³ ≤ n`. -/
def ytop (n : ℕ) : ℕ := Nat.findGreatest (fun y => y * (y + 1) ^ 3 ≤ n) n

lemma ytop_spec (n : ℕ) : ytop n * (ytop n + 1) ^ 3 ≤ n :=
  Nat.findGreatest_spec (P := fun y => y * (y + 1) ^ 3 ≤ n) (Nat.zero_le n) (by simp)

lemma ytop_next (n : ℕ) : n < (ytop n + 1) * (ytop n + 2) ^ 3 := by
  by_cases h : ytop n + 1 ≤ n
  · have := Nat.findGreatest_is_greatest (P := fun y => y * (y + 1) ^ 3 ≤ n)
      (k := ytop n + 1) (Nat.lt_succ_self _) h
    simp only [not_le] at this
    simpa [add_assoc] using this
  · push_neg at h
    have : 1 ≤ (ytop n + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
    nlinarith

lemma log_ytop (n : ℕ) (hn : 1 ≤ n) : Real.log n / 4 ≤ Real.log ((ytop n : ℝ) + 2) := by
  have h := ytop_next n
  have h' : (n : ℝ) < ((ytop n : ℝ) + 2) ^ 4 := by
    have : (ytop n + 1) * (ytop n + 2) ^ 3 ≤ (ytop n + 2) ^ 4 := by
      calc (ytop n + 1) * (ytop n + 2) ^ 3 ≤ (ytop n + 2) * (ytop n + 2) ^ 3 :=
            Nat.mul_le_mul_right _ (by omega)
        _ = (ytop n + 2) ^ 4 := by ring
    exact_mod_cast lt_of_lt_of_le h this
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have := Real.log_lt_log hn0 h'
  rw [Real.log_pow] at this
  push_cast at this
  linarith

lemma ytop_sq (n : ℕ) : ytop n * ytop n ≤ n := by
  have h := ytop_spec n
  have : ytop n * ytop n ≤ ytop n * (ytop n + 1) ^ 3 := by
    apply Nat.mul_le_mul_left
    calc ytop n ≤ ytop n + 1 := Nat.le_succ _
      _ ≤ (ytop n + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  omega

/-- For `m` in range, `r_m(n) ≥ (1 - δ) · n / (m (m+1) log n)`, given the hypothesis at `x = n/m`. -/
lemma rr_lower_huxley {n m : ℕ} (hm : 1 ≤ m) (hmn : m * (m + 1) ^ 3 ≤ n) (δ : ℝ)
    (H : ∀ h : ℝ, 0 < h → h ≤ (n : ℝ) / m → ((n : ℝ) / m) ^ 2 ≤ h ^ 3 →
      (1 - δ) * (h / Real.log ((n : ℝ) / m)) ≤ primesIn ((n : ℝ) / m - h) ((n : ℝ) / m))
    (hδ : δ ≤ 1) (hx : 1 < (n : ℝ) / m) :
    (1 - δ) * ((n : ℝ) / ((m : ℝ) * ((m : ℝ) + 1) * Real.log n)) ≤ rr n m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hn1 : (m + 1) * (m + 1) ≤ n := by
    have : (m + 1) * (m + 1) ≤ m * (m + 1) ^ 3 := by
      have : 1 ≤ m * (m + 1) := by nlinarith
      nlinarith
    omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by nlinarith)
  set h : ℝ := (n : ℝ) / ((m : ℝ) * ((m : ℝ) + 1)) with hh
  have hpos : 0 < h := by positivity
  have hle : h ≤ (n : ℝ) / m := by
    rw [hh]; apply div_le_div_of_nonneg_left hn0.le hm0; nlinarith
  have hcube : ((n : ℝ) / m) ^ 2 ≤ h ^ 3 := by
    have hmn' : (m : ℝ) * ((m : ℝ) + 1) ^ 3 ≤ n := by exact_mod_cast hmn
    rw [hh, div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (n : ℝ) ^ 2 * (m : ℝ) ^ 2 * ((m : ℝ) * ((m : ℝ) + 1) ^ 3) ≤ (n : ℝ) ^ 2 * (m : ℝ) ^ 2 * n :=
      mul_le_mul_of_nonneg_left hmn' (by positivity)
    nlinarith
  have hH := H h hpos hle hcube
  have hsub : (n : ℝ) / m - h = (n : ℝ) / ((m + 1 : ℕ) : ℝ) := by
    rw [hh]; push_cast; field_simp; ring
  rw [hsub] at hH
  have hcount : primesIn ((n : ℝ) / ((m + 1 : ℕ) : ℝ)) ((n : ℝ) / (m : ℕ)) ≤ rr n m := by
    unfold primesIn
    rw [Nat.floor_div_eq_div, Nat.floor_div_eq_div]
    exact card_le_card (sdiff_sub_classPrimes hm hn1)
  have hlogx : 0 < Real.log ((n : ℝ) / m) := Real.log_pos hx
  have hlogle : Real.log ((n : ℝ) / m) ≤ Real.log n :=
    Real.log_le_log (by positivity) (div_le_self hn0.le (by exact_mod_cast hm))
  have h1 : (1 - δ) * ((n : ℝ) / ((m : ℝ) * ((m : ℝ) + 1) * Real.log n)) ≤
      (1 - δ) * (h / Real.log ((n : ℝ) / m)) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    rw [hh, div_div]
    apply div_le_div_of_nonneg_left hn0.le (by positivity)
    exact mul_le_mul_of_nonneg_left hlogle (by positivity)
  calc _ ≤ _ := h1
    _ ≤ _ := hH
    _ ≤ _ := by exact_mod_cast hcount

lemma log_sq_le {x : ℝ} (hx : 1 ≤ x) : Real.log x ^ 2 ≤ 4 * x := by
  have hx0 : 0 ≤ x := by linarith
  have hs : 0 < √x := Real.sqrt_pos.mpr (by linarith)
  have h1 : Real.log √x ≤ √x - 1 := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt hx0] at h1
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx
  have h2 : Real.log x ≤ 2 * √x := by linarith
  have h3 : Real.log x ^ 2 ≤ (2 * √x) ^ 2 := pow_le_pow_left₀ hl h2 2
  rw [mul_pow, Real.sq_sqrt hx0] at h3
  linarith

/-- `r_1(m) ≥ (1 - 3δ) · m / (2 log m)` for all large `m` (prime number theorem). -/
lemma rr1_lower (δ : ℝ) (hδ : 0 < δ) :
    ∃ M : ℕ, 4 ≤ M ∧ ∀ m ≥ M, (1 - 3 * δ) * ((m : ℝ) / (2 * Real.log m)) ≤ rr m 1 := by
  have hT := Chebyshev.tendsto_theta_div_atTop
  have hA : Tendsto (fun m : ℕ => (m : ℝ) / ((1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  have hB : Tendsto (fun m : ℕ => (m : ℝ) / ((1 + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  have e1 := (hT.comp hA).eventually_const_lt (show 1 - δ < 1 by linarith)
  have e2 := (hT.comp hB).eventually_lt_const (show (1 : ℝ) < 1 + δ by linarith)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (e1.and (e2.and (eventually_ge_atTop 4)))
  refine ⟨max M 4, le_max_right _ _, fun m hm => ?_⟩
  obtain ⟨h1, h2, h4⟩ := hM m (le_trans (le_max_left _ _) hm)
  simp only [Function.comp_apply] at h1 h2
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hlog : 0 < Real.log m := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  have hxA : (0 : ℝ) < (m : ℝ) / ((1 : ℕ) : ℝ) := by positivity
  have hxB : (0 : ℝ) < (m : ℝ) / ((1 + 1 : ℕ) : ℝ) := by positivity
  rw [lt_div_iff₀ hxA] at h1
  rw [div_lt_iff₀ hxB] at h2
  have hd := theta_diff_le (n := m) (m := 1) le_rfl (by omega)
  have c1 : (m : ℝ) / ((1 : ℕ) : ℝ) = m := by simp
  have c2 : (m : ℝ) / ((1 + 1 : ℕ) : ℝ) = m / 2 := by norm_num
  rw [c1] at h1 hd
  rw [c2] at h2 hd
  have key : (1 - 3 * δ) * (m / 2) ≤ (rr m 1 : ℝ) * Real.log m := by nlinarith
  rw [show (1 - 3 * δ) * ((m : ℝ) / (2 * Real.log m)) = ((1 - 3 * δ) * (m / 2)) / Real.log m by
    field_simp]
  rw [div_le_iff₀ hlog]; exact key

lemma natsub_mul_ge (a b : ℕ) : (a : ℝ) * b - a - b ≤ (((a - 1) * (b - 1) : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha; simp
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb; simp
  push_cast [Nat.cast_sub ha, Nat.cast_sub hb, Nat.cast_mul]
  nlinarith

/-- **Theorem 5.5 (conditional).** Assuming `ShortIntervalPrimes` (a consequence of Huxley's theorem,
taken as an explicit hypothesis), for every `ε > 0`, eventually
`rk_3 K(D_n) ≥ (1/2 - ε) · n log log n / log n`. -/
theorem rank3_huxley (H : ShortIntervalPrimes) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (1 / 2 - ε) * ((n : ℝ) * Real.log (Real.log n) / Real.log n) ≤ rkp 3 (Twin.coker (Mred n)) := by
  -- the trivial range `ε ≥ 1/2`
  by_cases hεbig : 1 / 2 ≤ ε
  · filter_upwards [eventually_ge_atTop 3] with n hn
    have hl : 1 < Real.log n := by
      rw [Real.lt_log_iff_exp_lt (by positivity)]
      have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      exact lt_of_lt_of_le this (by exact_mod_cast hn)
    have : 0 ≤ (n : ℝ) * Real.log (Real.log n) / Real.log n := by
      apply div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg hl.le)) (by linarith)
    have : (1 / 2 - ε) * ((n : ℝ) * Real.log (Real.log n) / Real.log n) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) this
    exact this.trans (by positivity)
  push_neg at hεbig
  set δ : ℝ := ε / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  -- hypothesis threshold
  obtain ⟨X, hX⟩ := eventually_atTop.mp (H δ hδ0)
  -- `r_1` threshold
  obtain ⟨M1, hM14, hM1⟩ := rr1_lower δ hδ0
  set M0 := M1
  set C0 : ℝ := Real.log (Real.log ((M0 : ℝ) + 1))
  have hC0 : 0 ≤ C0 := by
    apply Real.log_nonneg
    rw [Real.le_log_iff_exp_le (by positivity)]
    have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have : (4 : ℝ) ≤ M0 := by exact_mod_cast hM14
    linarith
  set D : ℝ := Real.log 4 + C0
  have hD : 0 ≤ D := by have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num); positivity
  -- prime counting `π(n) ≤ 2 n / log n` eventually
  have hpi : ∀ᶠ n : ℕ in atTop, (#(primesLE n) : ℝ) ≤ 2 * ((n : ℝ) / Real.log n) := by
    have h1 := (Nat.isEquivalent_primeCounting.isLittleO.def (show (0 : ℝ) < 1 by norm_num))
    have h2 := tendsto_natCast_atTop_atTop.eventually (h1.and (eventually_gt_atTop 1))
    filter_upwards [h2] with n ⟨hn, hn1⟩
    simp only [Pi.sub_apply, Nat.floor_natCast, Real.norm_eq_abs, one_mul] at hn
    rw [primesLE_card_eq_primeCounting]
    have hv : 0 ≤ (n : ℝ) / Real.log n := div_nonneg (by positivity) (Real.log_pos hn1).le
    rw [abs_of_nonneg hv] at hn
    have := le_abs_self (((Nat.primeCounting n : ℕ) : ℝ) - (n : ℝ) / Real.log n)
    linarith
  -- `log log n → ∞`
  have hLL : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hL : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hpi, hLL.eventually_ge_atTop ((D + 8) / ε),
    hL.eventually_ge_atTop (4 * Real.log ((M0 : ℝ) + 2)),
    eventually_ge_atTop (⌈(max X 2) ^ 2⌉₊), eventually_ge_atTop 3] with n hpin hLLn hLn hnX hn3
  set L := Real.log n
  set LL := Real.log (Real.log n)
  set y := ytop n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hL1 : 1 < L := by
    rw [Real.lt_log_iff_exp_lt hn0]
    have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    exact lt_of_lt_of_le this (by exact_mod_cast hn3)
  have hL0 : 0 < L := by linarith
  have hLL0 : 0 ≤ LL := Real.log_nonneg hL1.le
  -- `y ≥ M0`
  have hyM : M0 ≤ y := by
    have h1 := log_ytop n (by omega)
    have h2 : Real.log ((M0 : ℝ) + 2) ≤ Real.log ((y : ℝ) + 2) := by
      change L / 4 ≤ _ at h1; linarith
    have := (Real.log_le_log_iff (by positivity) (by positivity)).mp h2
    exact_mod_cast (by linarith : (M0 : ℝ) ≤ y)
  -- `n / m ≥ max X 2` for `m ≤ y`
  have hxX : ∀ m, 1 ≤ m → m ≤ y → max X 2 ≤ (n : ℝ) / m := by
    intro m hm1 hmy
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
    have hyy : (y : ℝ) * y ≤ n := by exact_mod_cast ytop_sq n
    have hnX' : (max X 2) ^ 2 ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hnX)
    rw [le_div_iff₀ hm0]
    have hmy' : (m : ℝ) ≤ y := by exact_mod_cast hmy
    have hX2 : 0 ≤ max X 2 := le_trans (by norm_num) (le_max_right X 2)
    -- `(max X 2 · m)² ≤ (max X 2)² · y² ≤ n · n`
    have : (max X 2 * m) ^ 2 ≤ (n : ℝ) ^ 2 := by
      calc (max X 2 * m) ^ 2 = (max X 2) ^ 2 * (m * m) := by ring
        _ ≤ (n : ℝ) * ((y : ℝ) * y) := by
            apply mul_le_mul hnX' (mul_le_mul hmy' hmy' hm0.le (by positivity)) (by positivity)
              (by positivity)
        _ ≤ (n : ℝ) * n := mul_le_mul_of_nonneg_left hyy hn0.le
        _ = (n : ℝ) ^ 2 := by ring
    nlinarith [sq_nonneg (max X 2 * m - n), mul_nonneg hX2 hm0.le]
  set R := Icc M0 y
  -- lower bound for `r_m(n)` on `R`
  have hrm : ∀ m ∈ R, (1 - δ) * ((n : ℝ) / ((m : ℝ) * ((m : ℝ) + 1) * L)) ≤ rr n m := by
    intro m hmR
    obtain ⟨hm1, hmy⟩ := mem_Icc.mp hmR
    have hm1' : 1 ≤ m := by omega
    have hmn : m * (m + 1) ^ 3 ≤ n := by
      have := ytop_spec n
      calc m * (m + 1) ^ 3 ≤ y * (y + 1) ^ 3 :=
            Nat.mul_le_mul hmy (Nat.pow_le_pow_left (by omega) 3)
        _ ≤ n := this
    have hx := hxX m hm1' hmy
    exact rr_lower_huxley hm1' hmn δ (hX _ (le_trans (le_max_left _ _) hx)) (by linarith)
      (lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) hx))
  -- lower bound for `r_1(m)` on `R`
  have hr1 : ∀ m ∈ R, (1 - 3 * δ) * ((m : ℝ) / (2 * Real.log m)) ≤ rr m 1 := by
    intro m hmR; exact hM1 m (mem_Icc.mp hmR).1
  -- step 1: rank ≥ sum over `R`
  have hstep1 : ((∑ m ∈ R, (rr n m - 1) * (rr m 1 - 1) : ℕ) : ℝ) ≤ rkp 3 (Twin.coker (Mred n)) := by
    have h1 : ∑ m ∈ R, (rr n m - 1) * (rr m 1 - 1) ≤ ∑ m ∈ classes n, (rr n m - 1) * (rr m 1 - 1) := by
      apply Finset.sum_le_sum_of_ne_zero
      intro m _ hne
      apply rr_pos_mem
      by_contra h0; push_neg at h0
      apply hne; simp [Nat.le_zero.mp h0]
    exact_mod_cast h1.trans (rank3_lower n)
  -- step 2: `∑ (a-1)(b-1) ≥ ∑ ab - ∑ a - ∑ b`
  have hstep2 : ∑ m ∈ R, ((rr n m : ℝ) * rr m 1) - ∑ m ∈ R, (rr n m : ℝ) - ∑ m ∈ R, (rr m 1 : ℝ) ≤
      ((∑ m ∈ R, (rr n m - 1) * (rr m 1 - 1) : ℕ) : ℝ) := by
    push_cast [Nat.cast_sum]
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_le_sum; intro m _
    have := natsub_mul_ge (rr n m) (rr m 1)
    push_cast at this ⊢
    linarith
  -- step 3: the main term
  have hmain : ((1 - δ) * (1 - 3 * δ) / 2) * ((n : ℝ) / L) * (LL - D) ≤
      ∑ m ∈ R, ((rr n m : ℝ) * rr m 1) := by
    have hterm : ∀ m ∈ R, ((1 - δ) * (1 - 3 * δ) / 2) * ((n : ℝ) / L) * (1 / (((m : ℝ) + 1) * Real.log m))
        ≤ (rr n m : ℝ) * rr m 1 := by
      intro m hmR
      have hm4 : 4 ≤ m := le_trans hM14 (mem_Icc.mp hmR).1
      have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      have hlm : 0 < Real.log m := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
      have ha := hrm m hmR
      have hb := hr1 m hmR
      have ha0 : 0 ≤ (1 - δ) * ((n : ℝ) / ((m : ℝ) * ((m : ℝ) + 1) * L)) := by
        apply mul_nonneg (by linarith) (by positivity)
      have hb0 : 0 ≤ (1 - 3 * δ) * ((m : ℝ) / (2 * Real.log m)) := by
        apply mul_nonneg (by linarith) (by positivity)
      calc ((1 - δ) * (1 - 3 * δ) / 2) * ((n : ℝ) / L) * (1 / (((m : ℝ) + 1) * Real.log m))
          = ((1 - δ) * ((n : ℝ) / ((m : ℝ) * ((m : ℝ) + 1) * L))) *
            ((1 - 3 * δ) * ((m : ℝ) / (2 * Real.log m))) := by field_simp
        _ ≤ (rr n m : ℝ) * rr m 1 := mul_le_mul ha hb hb0 (by positivity)
    have hsum := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum] at hsum
    have hS := sum_inv_loglog M0 y (by omega) (by omega)
    have hy4 : L / 4 ≤ Real.log ((y : ℝ) + 2) := log_ytop n (by omega)
    have hLLy : LL - Real.log 4 ≤ Real.log (Real.log ((y : ℝ) + 2)) := by
      have : Real.log (L / 4) ≤ Real.log (Real.log ((y : ℝ) + 2)) :=
        Real.log_le_log (by positivity) hy4
      rw [Real.log_div hL0.ne' (by norm_num)] at this
      exact this
    have hc : 0 ≤ ((1 - δ) * (1 - 3 * δ) / 2) * ((n : ℝ) / L) := by
      apply mul_nonneg _ (by positivity)
      apply div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
    calc ((1 - δ) * (1 - 3 * δ) / 2) * ((n : ℝ) / L) * (LL - D)
        ≤ ((1 - δ) * (1 - 3 * δ) / 2) * ((n : ℝ) / L) *
          ∑ m ∈ R, 1 / (((m : ℝ) + 1) * Real.log m) := by
          apply mul_le_mul_of_nonneg_left _ hc
          change LL - (Real.log 4 + C0) ≤ _
          linarith
      _ ≤ _ := hsum
  -- step 4: corrections
  have hcorr1 : ∑ m ∈ R, (rr n m : ℝ) ≤ 2 * ((n : ℝ) / L) := by
    have := sum_rr_le n R
    have h' : (∑ m ∈ R, (rr n m : ℝ)) ≤ (#(primesLE n) : ℝ) := by exact_mod_cast this
    linarith
  have hcorr2 : ∑ m ∈ R, (rr m 1 : ℝ) ≤ 2 * ((n : ℝ) / L) := by
    have h1 : ∑ m ∈ R, (rr m 1 : ℝ) ≤ (y : ℝ) * y := by
      calc ∑ m ∈ R, (rr m 1 : ℝ) ≤ ∑ _m ∈ R, (y : ℝ) := by
            apply sum_le_sum; intro m hm
            have := rr_one_le m
            have hmy := (mem_Icc.mp hm).2
            exact_mod_cast this.trans hmy
        _ = (#R : ℝ) * y := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (y : ℝ) * y := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have : #R ≤ y := by
              simp only [R, Nat.card_Icc]; omega
            exact_mod_cast this
    -- `(y² L)² = y⁴ L² ≤ n · 4n`
    have hy4 : ((y : ℝ) * y) ^ 2 ≤ n := by
      have := ytop_spec n
      have : y * y * (y * y) ≤ n := by
        calc y * y * (y * y) ≤ y * (y + 1) ^ 3 := by
              have : y * y * y ≤ (y + 1) ^ 3 := by
                calc y * y * y ≤ (y + 1) * (y + 1) * (y + 1) :=
                      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
                  _ = (y + 1) ^ 3 := by ring
              nlinarith
          _ ≤ n := this
      have h' : ((y : ℝ) * y) * ((y : ℝ) * y) ≤ n := by exact_mod_cast this
      nlinarith
    have hlsq := log_sq_le (show (1 : ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega))
    have : ((y : ℝ) * y * L) ^ 2 ≤ (2 * n) ^ 2 := by
      calc ((y : ℝ) * y * L) ^ 2 = ((y : ℝ) * y) ^ 2 * L ^ 2 := by ring
        _ ≤ (n : ℝ) * (4 * n) := mul_le_mul hy4 hlsq (by positivity) (by positivity)
        _ = (2 * n) ^ 2 := by ring
    have h2 : (y : ℝ) * y * L ≤ 2 * n := by
      have ha : 0 ≤ (y : ℝ) * y * L := by positivity
      nlinarith [sq_nonneg ((y : ℝ) * y * L - 2 * n), sq_nonneg ((y : ℝ) * y * L + 2 * n)]
    have h3 : (y : ℝ) * y ≤ 2 * ((n : ℝ) / L) := by
      rw [mul_div_assoc', le_div_iff₀ hL0]; linarith
    linarith
  -- step 5: combine
  set A : ℝ := (n : ℝ) / L with hA
  have hA0 : 0 < A := by positivity
  set c1 : ℝ := (1 - δ) * (1 - 3 * δ) / 2 with hc1
  have hc1lo : 1 / 2 - ε / 2 ≤ c1 := by rw [hc1, hδ]; nlinarith [sq_nonneg ε]
  have hc1hi : c1 ≤ 1 / 2 := by
    rw [hc1, hδ]; nlinarith [hε, hεbig]
  have hP : 0 ≤ A * LL := mul_nonneg hA0.le hLL0
  have hQ : 0 ≤ A * D := mul_nonneg hA0.le hD
  have hmain' : (1 / 2 - ε / 2) * (A * LL) - (1 / 2) * (A * D) ≤ c1 * A * (LL - D) := by
    have e : c1 * A * (LL - D) = c1 * (A * LL) - c1 * (A * D) := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_right hc1lo hP
    have := mul_le_mul_of_nonneg_right hc1hi hQ
    linarith
  have hLLε : A * D + 8 * A ≤ ε * (A * LL) := by
    have h1 : D + 8 ≤ ε * LL := by
      have := hLLn; rw [div_le_iff₀ hε] at this; linarith
    have := mul_le_mul_of_nonneg_left h1 hA0.le
    nlinarith
  have hgoal : (1 / 2 - ε) * ((n : ℝ) * LL / L) = (1 / 2 - ε) * (A * LL) := by
    rw [hA]; ring
  rw [hgoal]
  have hall : c1 * A * (LL - D) - 2 * A - 2 * A ≤ rkp 3 (Twin.coker (Mred n)) := by
    have := hstep2.trans hstep1
    linarith
  linarith

end DivGraph
