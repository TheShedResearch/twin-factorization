import Rev4Core.MultiTwin

/-!
Revision 4 CANDIDATE (experimental; not part of frozen Revision 3).

**Theorem 4.2 for all prime classes simultaneously.** For the divisor graph `D_n`, the large primes
`q` (`q² > n`, `q ≤ n`) fall into classes `m = ⌊n/q⌋`; `r_m(n)` is the number of primes in class `m`.
All classes at once:

* `DivGraph.forced_subgroup_all`: `⨁_m coker(G_m)^(r_m(n) - 1) ↪ K(D_n) = coker(M_n)`;
* `DivGraph.corank_all`: `∑_m (r_m(n) - 1) · cork_p(G_m) ≤ cork_p(M_n)` for every prime `p`,
  where `cork_p(A)` is the dimension of the kernel of `A` over `𝔽_p`.

Both are instances of `Rev4Core.MultiTwin`. Written by Claude Opus 5.5, 2026-12-07.
Lean v4.37.0-rc2, Mathlib e47bb54. Standard axioms only.
-/

open Matrix Finset

set_option linter.unusedSectionVars false

namespace DivGraph

/-- primes of class `m` for `D_n`: `q` prime, `q² > n`, `q ≤ n`, `⌊n/q⌋ = m`. -/
def classPrimes (n m : ℕ) : Finset ℕ := (Icc 1 n).filter (fun q => q.Prime ∧ n < q * q ∧ n / q = m)

/-- `r_m(n)`. -/
def rr (n m : ℕ) : ℕ := #(classPrimes n m)

/-- the classes with at least one prime. -/
def classes (n : ℕ) : Finset ℕ := (Icc 1 n).filter (fun m => 0 < rr n m)

lemma mem_classPrimes {n m q : ℕ} :
    q ∈ classPrimes n m ↔ (1 ≤ q ∧ q ≤ n) ∧ q.Prime ∧ n < q * q ∧ n / q = m := by
  simp [classPrimes]

lemma classPrimes_nonempty {n m : ℕ} (hm : m ∈ classes n) : (classPrimes n m).Nonempty := by
  rw [classes, mem_filter] at hm
  exact Finset.card_pos.mp hm.2

/-- `j ≤ n / q'` with `q'² > n` forces `j < q` for every `q` with `q² > n`. -/
lemma small_lt {n q q' j : ℕ} (hq : n < q * q) (hq' : n < q' * q') (hj : j ≤ n / q') : j < q := by
  rcases Nat.eq_zero_or_pos q' with h0 | hpos
  · subst h0; simp at hq'
  have h1 : j * q' ≤ n := (Nat.le_div_iff_mul_le hpos).mp hj
  have h2 : j ≤ q' := by
    by_contra h; push_neg at h
    have : q' * q' ≤ j * q' := Nat.mul_le_mul_right _ h.le
    omega
  have h3 : j * j ≤ j * q' := Nat.mul_le_mul_left _ h2
  exact Nat.mul_self_lt_mul_self_iff.mp (by omega)

section Fib
variable (n : ℕ)

abbrev Kc := {m // m ∈ classes n}
abbrev Rc (m : Kc n) := {q // q ∈ classPrimes n m.1}

lemma fib_mem (m : Kc n) (q : Rc n m) (s : Fin m.1) : (s.1 + 1) * q.1 ∈ Icc 2 n := by
  obtain ⟨⟨h1, h2⟩, hp, hsq, hdiv⟩ := mem_classPrimes.mp q.2
  have hm : n / q.1 * q.1 ≤ n := Nat.div_mul_le_self n q.1
  rw [hdiv] at hm
  have hle : (s.1 + 1) * q.1 ≤ m.1 * q.1 := Nat.mul_le_mul_right _ (by have := s.2; omega)
  have := hp.two_le
  simp only [mem_Icc]; constructor
  · nlinarith
  · omega

/-- fibre vertex `(s+1)·q` of class `m`. -/
def fibA : (Σ m : Kc n, Rc n m × Fin m.1) → V n :=
  fun t => ⟨(t.2.2.1 + 1) * t.2.1.1, fib_mem n t.1 t.2.1 t.2.2⟩

variable {n}

lemma not_dvd_pos {m : Kc n} (q : Rc n m) {m' : Kc n} (q' : Rc n m') (s' : Fin m'.1) :
    ¬ q.1 ∣ s'.1 + 1 := by
  obtain ⟨-, -, hsq, -⟩ := mem_classPrimes.mp q.2
  obtain ⟨-, -, hsq', hdiv'⟩ := mem_classPrimes.mp q'.2
  intro h
  have := Nat.le_of_dvd (by omega) h
  have := small_lt (j := s'.1 + 1) hsq hsq' (by rw [hdiv']; have := s'.2; omega)
  omega

lemma not_dvd_fib {m : Kc n} (q : Rc n m) (s : Fin m.1) {m' : Kc n} (q' : Rc n m') (s' : Fin m'.1)
    (hqq : q.1 ≠ q'.1) : ¬ (s.1 + 1) * q.1 ∣ (s'.1 + 1) * q'.1 := by
  intro h
  have hp := (mem_classPrimes.mp q.2).2.1
  have hp' := (mem_classPrimes.mp q'.2).2.1
  have h1 : q.1 ∣ (s'.1 + 1) * q'.1 := dvd_trans (dvd_mul_left _ _) h
  rcases (Nat.Prime.dvd_mul hp).mp h1 with h2 | h2
  · exact not_dvd_pos q q' s' h2
  · exact hqq ((Nat.prime_dvd_prime_iff_eq hp hp').mp h2)

lemma fibA_injective : Function.Injective (fibA n) := by
  rintro ⟨m, q, s⟩ ⟨m', q', s'⟩ h
  have h' : (s.1 + 1) * q.1 = (s'.1 + 1) * q'.1 := congrArg Subtype.val h
  by_cases hqq : q.1 = q'.1
  · have hmm : m = m' := by
      apply Subtype.ext
      rw [← (mem_classPrimes.mp q.2).2.2.2, ← (mem_classPrimes.mp q'.2).2.2.2, hqq]
    subst hmm
    have hq : q = q' := Subtype.ext hqq
    subst hq
    have : s.1 + 1 = s'.1 + 1 :=
      Nat.eq_of_mul_eq_mul_right (mem_classPrimes.mp q.2).2.1.pos h'
    have hs : s = s' := Fin.ext (by omega)
    subst hs; rfl
  · exact absurd (h' ▸ dvd_refl _) (not_dvd_fib q s q' s' hqq)

lemma deg_fibA (m : Kc n) (q : Rc n m) (s : Fin m.1) :
    deg n ((s.1 + 1) * q.1) = deg m.1 (s.1 + 1) + #(s.1 + 1).divisors := by
  obtain ⟨⟨h1, h2⟩, hp, hsq, hdiv⟩ := mem_classPrimes.mp q.2
  have hj1 : 1 ≤ s.1 + 1 := by omega
  have hjm : s.1 + 1 ≤ m.1 := by have := s.2; omega
  have hcop : (s.1 + 1).Coprime q.1 :=
    (Nat.coprime_comm).mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr (not_dvd_pos q q s))
  have hdq : #(q.1).divisors = 2 := by
    rw [Nat.Prime.divisors hp]; exact card_pair (Nat.Prime.one_lt hp).ne
  have hdj : #((s.1 + 1) * q.1).divisors = #(s.1 + 1).divisors * 2 := by
    rw [Nat.Coprime.card_divisors_mul hcop, hdq]
  have hnd : n / ((s.1 + 1) * q.1) = m.1 / (s.1 + 1) := by
    rw [mul_comm, ← Nat.div_div_eq_div_mul, hdiv]
  have hmem := mem_Icc.mp (fib_mem n m q s)
  have f1 := deg_formula (n := n) (k := (s.1 + 1) * q.1) (by omega) hmem.2
  have f2 := deg_formula (n := m.1) (k := s.1 + 1) hj1 hjm
  rw [hdj, hnd] at f1
  omega

lemma fibA_block (m : Kc n) (q : Rc n m) (s : Fin m.1) (q' : Rc n m) (s' : Fin m.1) :
    Mred n (fibA n ⟨m, (q, s)⟩) (fibA n ⟨m, (q', s')⟩) = if q = q' then Gm m.1 s s' else 0 := by
  by_cases hqq : q = q'
  · subst hqq
    rw [if_pos rfl]
    by_cases hss : s = s'
    · subst hss
      simp only [Mred, Gm, if_pos rfl, fibA]
      rw [deg_fibA m q s]; push_cast; ring
    · have hne : fibA n ⟨m, (q, s)⟩ ≠ fibA n ⟨m, (q, s')⟩ := fun h => by
        have := fibA_injective h
        simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, true_and] at this
        exact hss this
      simp only [Mred]; rw [if_neg hne]
      simp only [Gm, if_neg hss, fibA, Nat.mul_dvd_mul_iff_right (mem_classPrimes.mp q.2).2.1.pos]
  · have hq1 : q.1 ≠ q'.1 := fun h => hqq (Subtype.ext h)
    have hne : fibA n ⟨m, (q, s)⟩ ≠ fibA n ⟨m, (q', s')⟩ := fun h => by
      have := fibA_injective h
      simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, true_and] at this
      exact hqq this.1
    simp only [Mred]; rw [if_neg hne, if_neg hqq]
    rw [if_neg]
    rintro (h | h)
    · exact not_dvd_fib q s q' s' hq1 h
    · exact not_dvd_fib q' s' q s (Ne.symm hq1) h

lemma fibA_cross (m m' : Kc n) (t : Rc n m × Fin m.1) (t' : Rc n m' × Fin m'.1) (hmm : m ≠ m') :
    Mred n (fibA n ⟨m, t⟩) (fibA n ⟨m', t'⟩) = 0 := by
  obtain ⟨q, s⟩ := t; obtain ⟨q', s'⟩ := t'
  have hq1 : q.1 ≠ q'.1 := by
    intro h; apply hmm; apply Subtype.ext
    rw [← (mem_classPrimes.mp q.2).2.2.2, ← (mem_classPrimes.mp q'.2).2.2.2, h]
  have hne : fibA n ⟨m, (q, s)⟩ ≠ fibA n ⟨m', (q', s')⟩ := fun h => by
    have := fibA_injective h
    simp only [Sigma.mk.inj_iff] at this
    exact hmm this.1
  simp only [Mred]; rw [if_neg hne]
  rw [if_neg]
  rintro (h | h)
  · exact not_dvd_fib q s q' s' hq1 h
  · exact not_dvd_fib q' s' q s (Ne.symm hq1) h

lemma core_not_dvd (x : V n) (hx : x ∈ MultiTwin.core (fibA n)) (m : Kc n) (q : Rc n m) : ¬ q.1 ∣ x.1 := by
  rintro ⟨c, hc⟩
  obtain ⟨⟨h1, h2⟩, hp, hsq, hdiv⟩ := mem_classPrimes.mp q.2
  have hx2 := mem_Icc.mp x.2
  have hc1 : 1 ≤ c := by rcases c with _ | c; · simp at hc; omega
                         · omega
  have hcm : c ≤ m.1 := by
    rw [← hdiv, Nat.le_div_iff_mul_le hp.pos, mul_comm]; omega
  simp only [MultiTwin.core, mem_sdiff, mem_univ, mem_image, true_and, not_exists] at hx
  apply hx ⟨m, (q, ⟨c - 1, by omega⟩)⟩
  apply Subtype.ext
  simp only [fibA]; rw [hc, Nat.sub_add_cancel hc1, mul_comm]

lemma core_couple (x : V n) (hx : x ∈ MultiTwin.core (fibA n)) (m : Kc n) (q : Rc n m) (s : Fin m.1) :
    Mred n x (fibA n ⟨m, (q, s)⟩) = if x.1 ∣ s.1 + 1 then -1 else 0 := by
  have hne : x ≠ fibA n ⟨m, (q, s)⟩ := fun h => by
    simp only [MultiTwin.core, mem_sdiff, mem_univ, mem_image, true_and, not_exists] at hx
    exact hx _ h.symm
  have hnd := core_not_dvd x hx m q
  have hp := (mem_classPrimes.mp q.2).2.1
  have hcop : x.1.Coprime q.1 := (Nat.coprime_comm).mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd)
  simp only [Mred]; rw [if_neg hne]
  simp only [fibA]
  have key : (x.1 ∣ (s.1 + 1) * q.1 ∨ (s.1 + 1) * q.1 ∣ x.1) ↔ x.1 ∣ s.1 + 1 := by
    constructor
    · rintro (h | h)
      · exact hcop.dvd_of_dvd_mul_right h
      · exact absurd (dvd_trans (dvd_mul_left _ _) h) hnd
    · intro h; exact Or.inl (dvd_mul_of_dvd_left h _)
  simp only [key]

/-- base prime of each class: the smallest one. -/
noncomputable def baseQ (m : Kc n) : Rc n m :=
  ⟨(classPrimes n m.1).min' (classPrimes_nonempty m.2), min'_mem _ _⟩

lemma hE_A (x : V n) (hx : x ∈ MultiTwin.core (fibA n)) (m : Kc n) (q q' : Rc n m) (s : Fin m.1) :
    Mred n x (fibA n ⟨m, (q, s)⟩) = Mred n x (fibA n ⟨m, (q', s)⟩) := by
  rw [core_couple x hx, core_couple x hx]

lemma hF_A (x : V n) (hx : x ∈ MultiTwin.core (fibA n)) (m : Kc n) (q q' : Rc n m) (s : Fin m.1) :
    Mred n (fibA n ⟨m, (q, s)⟩) x = Mred n (fibA n ⟨m, (q', s)⟩) x := by
  rw [Mred_symm, Mred_symm n _ x, core_couple x hx, core_couple x hx]

/-- **Theorem 4.2, all classes at once (Lean form).** `⨁_m coker(G_m)^(r_m(n) - 1)` embeds in the
critical group `K(D_n) = coker(M_n)`. The copies of class `m` are indexed by the primes of the class
other than its smallest one, so there are exactly `r_m(n) - 1` of them. -/
theorem forced_subgroup_all (n : ℕ) :
    ∃ f : (∀ m : Kc n, {q : Rc n m // q ≠ baseQ m} → Twin.coker (Gm m.1)) →ₗ[ℤ] Twin.coker (Mred n),
      Function.Injective f :=
  MultiTwin.multi_twin_subgroup (fibA n) fibA_injective (Mred n) (fun m => Gm m.1) (Mred_det_ne_zero n)
    fibA_block fibA_cross hE_A hF_A baseQ

lemma card_copies (m : Kc n) : Fintype.card (Rc n m) = rr n m.1 := by
  simp [rr]

/-- `p`-corank: dimension of the kernel over `𝔽_p`. -/
noncomputable def cork (p : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ) : ℕ :=
  Module.finrank (ZMod p) (LinearMap.ker (A.map (Int.cast : ℤ → ZMod p)).mulVecLin)

/-- **Theorem 4.2, rank form, all classes at once.** `∑_m (r_m(n) - 1) · cork_p(G_m) ≤ cork_p(M_n)`. -/
theorem corank_all (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ∑ m ∈ classes n, (rr n m - 1) * cork p (Gm m) ≤ cork p (Mred n) := by
  have h := MultiTwin.corank_bound (F := ZMod p) (fibA n) fibA_injective
    ((Mred n).map (Int.cast : ℤ → ZMod p)) (fun m => (Gm m.1).map (Int.cast : ℤ → ZMod p))
    (by intro k i s i' s'; simp only [Matrix.map_apply, fibA_block]; split_ifs <;> simp)
    (by intro k k' t t' h; simp only [Matrix.map_apply, fibA_cross k k' t t' h, Int.cast_zero])
    (by intro x hx k i i' s; simp only [Matrix.map_apply, hE_A x hx k i i' s])
    (by intro x hx k i i' s; simp only [Matrix.map_apply, hF_A x hx k i i' s])
    baseQ
  simp only [card_copies] at h
  unfold cork
  rw [← Finset.sum_coe_sort (classes n)]
  exact h

end Fib

end DivGraph
