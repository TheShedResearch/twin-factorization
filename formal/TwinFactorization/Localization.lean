import Mathlib
/-
Theorem 3.7(c) of Revision 3 ("splitting away from r"), machine-checked over an arbitrary commutative
ring R in which r = n + 2 is a unit. Instantiating R = ℤ_(p) for a prime p ∤ r gives the statement in the
paper, using the standard identification coker_{ℤ_(p)}(S) = coker_ℤ(S) ⊗ ℤ_(p) (the p-primary part).
Written by Claude Opus 5.5, 2026-12-06; Lean v4.37.0-rc2, Mathlib e47bb54395afdff63598e17ec9949c29f2c26a0d.
-/
open Matrix
open scoped Kronecker

namespace TwinLoc
variable {R : Type*} [CommRing R]

lemma sum_fin2 {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Fin (n+2) → M) :
    ∑ k, f k = f 0 + f 1 + ∑ m : Fin n, f m.succ.succ := by
  simp only [Fin.sum_univ_succ, add_assoc]; rfl

@[simp] lemma ss_ne_zero {n : ℕ} (m : Fin n) : (m.succ.succ : Fin (n+2)) ≠ 0 := Fin.succ_ne_zero _
@[simp] lemma zero_ne_ss {n : ℕ} (m : Fin n) : (0 : Fin (n+2)) ≠ m.succ.succ := (ss_ne_zero m).symm
@[simp] lemma ss_ne_one {n : ℕ} (m : Fin n) : (m.succ.succ : Fin (n+2)) ≠ 1 := by
  intro h; have := congrArg Fin.val h; simp at this
@[simp] lemma one_ne_ss {n : ℕ} (m : Fin n) : (1 : Fin (n+2)) ≠ m.succ.succ := (ss_ne_one m).symm

/-- `t`: row 0 = sum of the twin coordinates, row i ≥ 1 = r·y_i - Σ y -/
def tM (n : ℕ) : Matrix (Fin (n+2)) (Fin (n+2)) R := fun i j =>
  if i = 0 then 1 else (if i = j then ((n:R)+2) else 0) - 1

/-- `t'` with `t * t' = t' * t = r • 1` -/
def tM' (n : ℕ) : Matrix (Fin (n+2)) (Fin (n+2)) R := fun i j =>
  if j = 0 then 1 else (if i = j then 1 else 0) - (if i = 0 then 1 else 0)

lemma t_mul_t' (n : ℕ) : (tM n : Matrix _ _ R) * tM' n = ((n:R)+2) • (1 : Matrix (Fin (n+2)) (Fin (n+2)) R) := by
  ext i j
  rw [Matrix.mul_apply, sum_fin2]
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;>
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j <;>
  simp [tM, tM', Matrix.one_apply, Fin.succ_inj, Finset.sum_ite_eq, Finset.sum_ite_eq', eq_comm] <;> ring

lemma t'_mul_t (n : ℕ) : (tM' n : Matrix _ _ R) * tM n = ((n:R)+2) • (1 : Matrix (Fin (n+2)) (Fin (n+2)) R) := by
  ext i j
  rw [Matrix.mul_apply, sum_fin2]
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;>
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j <;>
  simp [tM, tM', Matrix.one_apply, Fin.succ_inj, Finset.sum_ite_eq, Finset.sum_ite_eq', eq_comm] <;> ring

lemma t_rowsum (n : ℕ) (i : Fin (n+2)) : ∑ k, (tM n : Matrix _ _ R) i k = if i = 0 then (n:R)+2 else 0 := by
  rw [sum_fin2]
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;>
  simp [tM, Fin.succ_inj, eq_comm, Finset.sum_ite_eq] <;> ring

lemma t'_colsum (n : ℕ) (j : Fin (n+2)) : ∑ k, (tM' n : Matrix _ _ R) k j = if j = 0 then (n:R)+2 else 0 := by
  rw [sum_fin2]
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j <;>
  simp [tM', Fin.succ_inj, eq_comm, Finset.sum_ite_eq] <;> ring

def J (n : ℕ) : Matrix (Fin (n+2)) (Fin (n+2)) R := Matrix.of fun _ _ => 1

lemma tJt' (n : ℕ) (c : R) (hc : c * ((n:R)+2) = 1) :
    tM n * J n * (c • tM' n) = (Matrix.of fun i j => if i = 0 ∧ j = 0 then ((n:R)+2) else 0 : Matrix (Fin (n+2)) (Fin (n+2)) R) := by
  ext i j
  have h1 : ∀ k, (tM n * J n : Matrix _ _ R) i k = if i = 0 then (n:R)+2 else 0 := by
    intro k; simp [Matrix.mul_apply, J, t_rowsum]
  rw [Matrix.mul_apply]; simp only [h1, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.mul_sum, ← Finset.mul_sum, t'_colsum]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj]
  linear_combination ((n:R)+2) * hc

variable {C α : Type*} [Fintype C] [DecidableEq C] [Fintype α] [DecidableEq α]

def twinMatR (n : ℕ) (A : Matrix C C R) (E : Matrix C α R) (F : Matrix α C R) (B W : Matrix α α R) :
    Matrix (C ⊕ (Fin (n+2) × α)) (C ⊕ (Fin (n+2) × α)) R :=
  fromBlocks A (Matrix.of fun c it => E c it.2) (Matrix.of fun it c => F it.2 c)
    (Matrix.of fun it ju => if it.1 = ju.1 then B it.2 ju.2 else W it.2 ju.2)

def QmatR (n : ℕ) (A : Matrix C C R) (E : Matrix C α R) (F : Matrix α C R) (B W : Matrix α α R) :
    Matrix (C ⊕ α) (C ⊕ α) R :=
  fromBlocks A E (Matrix.of fun t c => ((n:R)+2) * F t c) (Matrix.of fun t s => B t s + ((n:R)+1) * W t s)

def Nloc (n : ℕ) (A : Matrix C C R) (E : Matrix C α R) (F : Matrix α C R) (B W : Matrix α α R) :
    Matrix (C ⊕ (Fin (n+2) × α)) (C ⊕ (Fin (n+2) × α)) R :=
  fromBlocks A (Matrix.of fun c it => if it.1 = 0 then E c it.2 else 0)
    (Matrix.of fun it c => if it.1 = 0 then ((n:R)+2) * F it.2 c else 0)
    (Matrix.of fun it ju => (if it.1 = ju.1 then (B - W) it.2 ju.2 else 0) +
      (if it.1 = 0 ∧ ju.1 = 0 then ((n:R)+2) * W it.2 ju.2 else 0))

def Tbig (n : ℕ) : Matrix (C ⊕ (Fin (n+2) × α)) (C ⊕ (Fin (n+2) × α)) R :=
  fromBlocks 1 0 0 (tM n ⊗ₖ (1 : Matrix α α R))
def Tbig' (n : ℕ) (c : R) : Matrix (C ⊕ (Fin (n+2) × α)) (C ⊕ (Fin (n+2) × α)) R :=
  fromBlocks 1 0 0 ((c • tM' n) ⊗ₖ (1 : Matrix α α R))

lemma twin_kronR (n : ℕ) (B W : Matrix α α R) :
    (Matrix.of fun it ju : Fin (n+2) × α => if it.1 = ju.1 then B it.2 ju.2 else W it.2 ju.2) =
      (1 : Matrix (Fin (n+2)) (Fin (n+2)) R) ⊗ₖ (B - W) + J n ⊗ₖ W := by
  ext ⟨i, t⟩ ⟨j, s⟩
  simp [kroneckerMap_apply, Matrix.one_apply, J]
  split_ifs <;> simp

lemma T_mul_T' (n : ℕ) (c : R) (hc : c * ((n:R)+2) = 1) :
    (Tbig n : Matrix (C ⊕ (Fin (n+2) × α)) _ R) * Tbig' n c = 1 := by
  have : (tM n : Matrix _ _ R) * (c • tM' n) = 1 := by
    rw [Matrix.mul_smul, t_mul_t', smul_smul, hc, one_smul]
  simp [Tbig, Tbig', fromBlocks_multiply, ← mul_kronecker_mul, this, ← fromBlocks_one]

lemma T'_mul_T (n : ℕ) (c : R) (hc : c * ((n:R)+2) = 1) :
    (Tbig' n c : Matrix (C ⊕ (Fin (n+2) × α)) _ R) * Tbig n = 1 := by
  have : (c • tM' n : Matrix _ _ R) * tM n = 1 := by
    rw [Matrix.smul_mul, t'_mul_t, smul_smul, hc, one_smul]
  simp [Tbig, Tbig', fromBlocks_multiply, ← mul_kronecker_mul, this, ← fromBlocks_one]

theorem loc_similarity (n : ℕ) (c : R) (hc : c * ((n:R)+2) = 1)
    (A : Matrix C C R) (E : Matrix C α R) (F : Matrix α C R) (B W : Matrix α α R) :
    Tbig n * twinMatR n A E F B W * Tbig' n c = Nloc n A E F B W := by
  unfold Tbig Tbig' twinMatR Nloc
  rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  rw [twin_kronR]
  refine ⟨trivial, ?_, ?_, ?_⟩
  · ext c' ⟨i, t⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp [kroneckerMap_apply, Matrix.one_apply, Matrix.smul_apply]
    rw [show (∑ x, E c' t * (c * tM' n x i)) = E c' t * c * ∑ x, tM' n x i by
      rw [Finset.mul_sum]; congr 1; ext; ring, t'_colsum]
    by_cases hi : i = 0 <;> simp [hi]
    linear_combination (E c' t) * hc
  · ext ⟨i, t⟩ c'
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp [kroneckerMap_apply, Matrix.one_apply]
    rw [← Finset.sum_mul, t_rowsum]
    by_cases hi : i = 0 <;> simp [hi]
  · rw [Matrix.mul_add, Matrix.add_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
      ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, t_mul_t',
      smul_smul, hc, one_smul, Matrix.one_mul, Matrix.mul_one, tJt' n c hc]
    ext ⟨i, t⟩ ⟨j, s⟩
    simp [kroneckerMap_apply, Matrix.one_apply]


/-- split off block 0 of the twins -/
def e3 (n : ℕ) : C ⊕ (Fin (n+2) × α) ≃ (C ⊕ α) ⊕ (Fin (n+1) × α) where
  toFun
    | .inl c => .inl (.inl c)
    | .inr (i, t) => Fin.cases (.inl (.inr t)) (fun i' => .inr (i', t)) i
  invFun
    | .inl (.inl c) => .inl c
    | .inl (.inr t) => .inr (0, t)
    | .inr (i, t) => .inr (i.succ, t)
  left_inv := by
    rintro (c | ⟨i, t⟩)
    · rfl
    · refine Fin.cases ?_ (fun i => ?_) i <;> rfl
  right_inv := by
    rintro ((c | t) | ⟨i, t⟩) <;> rfl

theorem loc_blockdiag (n : ℕ) (c : R) (hc : c * ((n:R)+2) = 1)
    (A : Matrix C C R) (E : Matrix C α R) (F : Matrix α C R) (B W : Matrix α α R) :
    reindex (e3 n) (e3 n) (Tbig n * twinMatR n A E F B W * Tbig' n c) =
      fromBlocks (QmatR n A E F B W) 0 0 ((1 : Matrix (Fin (n+1)) (Fin (n+1)) R) ⊗ₖ (B - W)) := by
  rw [loc_similarity n c hc]
  ext x y
  rcases x with ((c' | t) | ⟨i, t⟩) <;> rcases y with ((c'' | s) | ⟨j, s⟩) <;>
    simp [e3, Nloc, QmatR, Matrix.one_apply, kroneckerMap_apply, Fin.succ_inj, (Fin.succ_ne_zero _).symm] <;> ring

section CokerR
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- cokernel over a general commutative ring -/
abbrev cokerR (M : Matrix m m R) := (m → R) ⧸ LinearMap.range M.mulVecLin

noncomputable def cokerSimilarR (Q P M : Matrix m m R) (h : Q * P = 1) (h' : P * Q = 1) :
    cokerR (Q * M * P) ≃ₗ[R] cokerR M :=
  (Submodule.Quotient.equiv (LinearMap.range M.mulVecLin) (LinearMap.range (Q * M * P).mulVecLin)
    (LinearEquiv.ofLinear Q.mulVecLin P.mulVecLin
      (LinearMap.ext fun v => by simp [mulVec_mulVec, h]) (LinearMap.ext fun v => by simp [mulVec_mulVec, h']))
    (by
      ext y; constructor
      · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
        refine ⟨Q *ᵥ v, ?_⟩
        simp [mulVec_mulVec, Matrix.mul_assoc, h']
      · rintro ⟨v, rfl⟩
        refine ⟨M *ᵥ (P *ᵥ v), ⟨P *ᵥ v, rfl⟩, ?_⟩
        simp [mulVec_mulVec, Matrix.mul_assoc])).symm

noncomputable def cokerReindexR (e : m ≃ n) (M : Matrix m m R) :
    cokerR (reindex e e M) ≃ₗ[R] cokerR M :=
  (Submodule.Quotient.equiv (LinearMap.range M.mulVecLin) (LinearMap.range (reindex e e M).mulVecLin)
    (LinearEquiv.funCongrLeft R R e.symm : (m → R) ≃ₗ[R] (n → R))
    (by
      ext y; constructor
      · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
        refine ⟨v ∘ e.symm, ?_⟩
        ext k
        simp [reindex_apply, submatrix_mulVec_equiv, LinearEquiv.funCongrLeft_apply, Function.comp_def]
      · rintro ⟨w, rfl⟩
        refine ⟨M *ᵥ (w ∘ e), ⟨w ∘ e, rfl⟩, ?_⟩
        ext k
        simp [reindex_apply, submatrix_mulVec_equiv, LinearEquiv.funCongrLeft_apply, Function.comp_def])).symm

noncomputable def cokerCongrR {M M' : Matrix m m R} (h : M = M') : cokerR M ≃ₗ[R] cokerR M' := by
  subst h; exact LinearEquiv.refl R _

def inlLinR : (m → R) →ₗ[R] (m ⊕ n → R) where
  toFun w := Sum.elim w 0
  map_add' a b := by ext (i | i) <;> simp
  map_smul' c a := by ext (i | i) <;> simp

def inrLinR : (n → R) →ₗ[R] (m ⊕ n → R) where
  toFun w := Sum.elim 0 w
  map_add' a b := by ext (i | i) <;> simp
  map_smul' c a := by ext (i | i) <;> simp

noncomputable def cokerBlockDiagR (K : Matrix m m R) (D : Matrix n n R) :
    cokerR (fromBlocks K 0 0 D) ≃ₗ[R] cokerR K × cokerR D := by
  let L := fromBlocks K 0 0 D
  have h0 : LinearMap.range L.mulVecLin ≤ LinearMap.ker
      (LinearMap.prod ((LinearMap.range K.mulVecLin).mkQ ∘ₗ LinearMap.funLeft R R Sum.inl)
        ((LinearMap.range D.mulVecLin).mkQ ∘ₗ LinearMap.funLeft R R Sum.inr)) := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker]
    refine Prod.ext ?_ ?_
    · show Submodule.Quotient.mk _ = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨v ∘ Sum.inl, by ext i; simp [L, fromBlocks_mulVec, LinearMap.funLeft]⟩
    · show Submodule.Quotient.mk _ = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨v ∘ Sum.inr, by ext i; simp [L, fromBlocks_mulVec, LinearMap.funLeft]⟩
  have h1 : LinearMap.range K.mulVecLin ≤
      LinearMap.ker ((LinearMap.range L.mulVecLin).mkQ ∘ₗ (inlLinR (n := n))) := by
    rintro _ ⟨w, rfl⟩
    simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact ⟨Sum.elim w 0, by ext (i | i) <;> simp [L, fromBlocks_mulVec, inlLinR]⟩
  have h2 : LinearMap.range D.mulVecLin ≤
      LinearMap.ker ((LinearMap.range L.mulVecLin).mkQ ∘ₗ (inrLinR (m := m))) := by
    rintro _ ⟨w, rfl⟩
    simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact ⟨Sum.elim 0 w, by ext (i | i) <;> simp [L, fromBlocks_mulVec, inrLinR]⟩
  refine LinearEquiv.ofLinear ((LinearMap.range L.mulVecLin).liftQ _ h0)
    (LinearMap.coprod ((LinearMap.range K.mulVecLin).liftQ _ h1) ((LinearMap.range D.mulVecLin).liftQ _ h2))
    ?_ ?_
  · apply LinearMap.ext; rintro ⟨a, b⟩
    induction a using Submodule.Quotient.induction_on with | H x =>
    induction b using Submodule.Quotient.induction_on with | H y =>
    simp [inlLinR, inrLinR, LinearMap.funLeft, Function.comp_def]
    exact ⟨⟨0, by ext; simp⟩, ⟨0, by ext; simp⟩⟩
  · apply LinearMap.ext; intro c
    induction c using Submodule.Quotient.induction_on with | H v =>
    show Submodule.Quotient.mk (Sum.elim (v ∘ Sum.inl) (0 : n → R)) + Submodule.Quotient.mk (Sum.elim (0 : m → R) (v ∘ Sum.inr)) =
      (Submodule.Quotient.mk v : cokerR L)
    rw [← Submodule.Quotient.mk_add]; congr 1
    ext (i | i) <;> simp

end CokerR

lemma kron_one_mulVecR {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Matrix α α R) (v : ι × α → R) (i : ι) (t : α) :
    (((1 : Matrix ι ι R) ⊗ₖ D) *ᵥ v) (i, t) = (D *ᵥ (fun s => v (i, s))) t := by
  simp [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, Finset.sum_ite_eq]

noncomputable def cokerKronOneR {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Matrix α α R) :
    cokerR ((1 : Matrix ι ι R) ⊗ₖ D) ≃ₗ[R] (ι → cokerR D) :=
  Submodule.Quotient.equiv _ (Submodule.pi Set.univ fun _ => LinearMap.range D.mulVecLin)
    (LinearEquiv.curry R R ι α)
    (by
      ext y; constructor
      · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
        intro i _
        exact ⟨fun s => v (i, s), by ext t; simp [kron_one_mulVecR]⟩
      · intro hy
        choose w hw using fun i => hy i (Set.mem_univ i)
        refine ⟨((1 : Matrix ι ι R) ⊗ₖ D) *ᵥ (fun p => w p.1 p.2), ⟨_, rfl⟩, ?_⟩
        ext i t
        simp [kron_one_mulVecR, ← hw i]) ≪≫ₗ Submodule.quotientPi _

/-- **Theorem 3.7(c), formal form.** Over any commutative ring in which `r = n + 2` is invertible
(e.g. `ℤ_(p)` for a prime `p ∤ r`), the twin factorization splits:
`coker S ≅ coker Q × coker (B - W) ^ (r - 1)`. -/
noncomputable def splitting_away_from_r (n : ℕ) (c : R) (hc : c * ((n:R)+2) = 1)
    (A : Matrix C C R) (E : Matrix C α R) (F : Matrix α C R) (B W : Matrix α α R) :
    cokerR (twinMatR n A E F B W) ≃ₗ[R] cokerR (QmatR n A E F B W) × (Fin (n+1) → cokerR (B - W)) :=
  (cokerSimilarR (Tbig n) (Tbig' n c) (twinMatR n A E F B W) (T_mul_T' n c hc) (T'_mul_T n c hc)).symm ≪≫ₗ
    (cokerReindexR (e3 n) _).symm ≪≫ₗ cokerCongrR (loc_blockdiag n c hc A E F B W) ≪≫ₗ
    cokerBlockDiagR _ _ ≪≫ₗ LinearEquiv.prodCongr (LinearEquiv.refl R _) (cokerKronOneR (B - W))

end TwinLoc

namespace TwinLoc
/-- The hypothesis of `splitting_away_from_r` holds in `ℤ_(p)` whenever the prime `p` does not divide `r = n + 2`. -/
instance spanPrime (p : ℕ) [hp : Fact p.Prime] : (Ideal.span {(p : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (by exact_mod_cast hp.out.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hp.out)

lemma unit_in_Zp (p n : ℕ) [Fact p.Prime] (hpr : ¬ p ∣ n + 2) :
    ∃ c : Localization.AtPrime (Ideal.span {(p : ℤ)}), c * ((n : Localization.AtPrime (Ideal.span {(p : ℤ)})) + 2) = 1 := by
  have hmem : ((n : ℤ) + 2) ∉ Ideal.span {(p : ℤ)} := by
    rw [Ideal.mem_span_singleton]; intro h; apply hpr; exact_mod_cast h
  have hu := (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime (Ideal.span {(p : ℤ)}))
    (Ideal.span {(p : ℤ)}) ((n : ℤ) + 2)).mpr hmem
  obtain ⟨u, hu⟩ := hu
  refine ⟨(u⁻¹ : _ˣ), ?_⟩
  have : (algebraMap ℤ (Localization.AtPrime (Ideal.span {(p : ℤ)}))) ((n : ℤ) + 2) = (n : _) + 2 := by simp
  rw [← this, ← hu, Units.inv_mul]
end TwinLoc

#print axioms TwinLoc.splitting_away_from_r
#print axioms TwinLoc.unit_in_Zp
