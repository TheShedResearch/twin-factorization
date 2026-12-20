/-
Revision 4 CANDIDATE (experimental; not part of frozen Revision 3).
Contents: the Revision 3 core (Basic.lean, unchanged) followed by new section `DivGraph` material:
weighted gadget `Aw`, `fibW_block`, `det_step`, `every_prime_dvd_some_gm` (Thm 5.3, divisibility clause),
`eventually_prime_dvd_gm` (Thm 5.4, general clause).
Written by Claude Opus 5.5, 2026-12-06. Environment: Lean 4 v4.37.0-rc2, Mathlib commit
e47bb54395afdff63598e17ec9949c29f2c26a0d (see lake-manifest.json). No `sorry`; standard axioms only,
as printed at the end of this file and recorded in BUILD_LOG.txt / AXIOMS.txt.

Setting (paper, Lemma 3.1 / Theorem 3.3), with r = n + 2 twin blocks:
  twinMat n A E F B W   : the integer matrix S on  C ⊕ (Fin r × α)  with
                           S[C,C] = A, S[C,F_i] = E, S[F_i,C] = F, S[F_i,F_i] = B, S[F_i,F_j] = W (i ≠ j).
  Qmat n A E F B W      : Q = [[A, E], [r F, B + (r-1) W]].
  Kmat n A E F B W      : K = [[A, E, 0], [r F, B + (r-1) W, 0], [F, W, B - W]]   (paper, Theorem 3.4).

Results (matrix level):
  Twin.Q_mul_P, P_mul_Q : the change of coordinates is unimodular.
  Twin.similarity       : Qbig * S * Pbig = Nform (the reduced form; proofs of Thms 3.2-3.3).
  Twin.compression      : after reordering coordinates, Qbig * S * Pbig = K ⊕ (I_{r-2} ⊗ (B - W))  (Thm 3.4).
  Twin.det_twin         : det S = det(B - W)^(r-1) * det Q.

Results (group level; coker M := ℤ^m / M ℤ^m, the critical group when M is a reduced Laplacian):
  Twin.cokerSimilar, cokerReindex, cokerBlockDiag, cokerKronOne : general cokernel lemmas.
  Twin.lowerTri_exact   : 0 → coker Y → coker [[Q,0],[X,Y]] → coker Q → 0 exact when det Q ≠ 0.
  Twin.cokerCompression : coker S ≅ coker K × coker(I_{r-2} ⊗ (B - W))            (Thm 3.4).
  Twin.K_ses            : 0 → coker(B - W) → coker K → coker Q → 0 exact          (Thm 3.4).
  Twin.twin_factorization : 0 → coker(B - W)^(r-1) → coker S → coker Q → 0 exact  (Thms 3.2-3.3;
                            Thm 3.2 is the case W = 0).

Results (divisor graph D_n on {1,...,n}; DivGraph namespace):
  DivGraph.deg_formula      : deg(k) + 2 = d(k) + ⌊n/k⌋ for 1 ≤ k ≤ n.
  DivGraph.Mred             : the reduced Laplacian M_n of D_n (reduced at vertex 1); K(D_n) = coker M_n.
  DivGraph.Mred_det_ne_zero : M_n is nonsingular (strict diagonal dominance, Gershgorin).
  DivGraph.fib_block        : Lemma 4.1 — on each prime fibre {j q : j ≤ m} the block of M_n is G_m,
                              distinct fibres are uncoupled.
  DivGraph.fib_couple       : a vertex x outside the fibres is adjacent to j q iff x | j.
  Twin.twin_subgroup        : abstract twin detection: r uncoupled identical blocks B with identical
                              coupling force coker(B)^(r-1) ↪ coker M (M nonsingular).
  DivGraph.forced_subgroup  : Theorem 4.2 for one class — if r = k+2 distinct primes q_i with q_i² > n
                              share ⌊n/q_i⌋ = m, then coker(G_m)^(r-1) embeds in K(D_n).
  Twin.twin_det_dvd         : the same twin hypotheses force det(B)^(r-1) | det M.
  DivGraph.three_dvd_gm     : Theorem 5.4 for p = 3, conditional form — two distinct primes in (m/2, m]
                              force 3 | g_m. (That two such primes exist for all m ≥ 11 is Ramanujan's
                              theorem R_2 = 11, not formalized here.)

See also TwinFactorization/Localization.lean:
  TwinLoc.splitting_away_from_r : Theorem 3.7(c) — over any commutative ring in which r is a unit,
                              coker S ≅ coker Q × coker(B - W)^(r-1);
  TwinLoc.unit_in_Zp        : r is a unit in ℤ_(p) for every prime p ∤ r (so the splitting holds at p).

Not formalized: Thm 3.7(a),(b) (Miyata's criterion, the gcd criterion); the simultaneous direct sum
over all classes in Thm 4.2 and its automorphism statement; Ramanujan's R_2 = 11; Theorem 5.3, the
general-p case of Theorem 5.4, Theorem 5.5 and Section 6.
-/
import Mathlib
open Matrix

namespace Twin

/-- old coordinates expressed in new ones (columns = new coordinates) -/
def pM (n : ℕ) : Matrix (Fin (n+2)) (Fin (n+2)) ℤ := fun i j =>
  if i = 0 then (if j = 0 then 1 else if j = 1 then -((n:ℤ)+1) else -1)
  else if i = j then 1 else if j = 1 then 1 else 0

/-- inverse change of coordinates -/
def qM (n : ℕ) : Matrix (Fin (n+2)) (Fin (n+2)) ℤ := fun i j =>
  if i = 0 then 1 else if i = j then 1 else if (i ≠ 1 ∧ j = 1) then -1 else 0

lemma sum_fin2 {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Fin (n+2) → M) :
    ∑ k, f k = f 0 + f 1 + ∑ m : Fin n, f m.succ.succ := by
  simp only [Fin.sum_univ_succ, add_assoc]; rfl

@[simp] lemma ss_ne_one {n : ℕ} (m : Fin n) : (m.succ.succ : Fin (n+2)) ≠ 1 := by
  intro h; have := congrArg Fin.val h; simp at this

@[simp] lemma ss_ne_zero {n : ℕ} (m : Fin n) : (m.succ.succ : Fin (n+2)) ≠ 0 := Fin.succ_ne_zero _

@[simp] lemma zero_ne_ss {n : ℕ} (m : Fin n) : (0 : Fin (n+2)) ≠ m.succ.succ := (ss_ne_zero m).symm

@[simp] lemma one_ne_ss {n : ℕ} (m : Fin n) : (1 : Fin (n+2)) ≠ m.succ.succ := (ss_ne_one m).symm

@[simp] lemma one_ne_zero' (n : ℕ) : (1 : Fin (n+2)) ≠ 0 := by simp

lemma qM_mul_pM (n : ℕ) : qM n * pM n = 1 := by
  ext i j
  rw [Matrix.mul_apply, sum_fin2]
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;>
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j <;>
  simp [qM, pM, Matrix.one_apply, Fin.succ_ne_zero, Fin.succ_inj, Finset.sum_ite_eq, Finset.sum_ite_eq', eq_comm]


/-- row sums of qM -/
def u (n : ℕ) : Fin (n+2) → ℤ := fun i => if i = 0 then (n:ℤ)+2 else if i = 1 then 1 else 0

lemma qM_rowsum (n : ℕ) (i : Fin (n+2)) : ∑ k, qM n i k = u n i := by
  rw [sum_fin2]
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;>
  simp [qM, u, Fin.succ_inj, eq_comm] <;> ring

lemma pM_colsum (n : ℕ) (j : Fin (n+2)) : ∑ k, pM n k j = if j = 0 then 1 else 0 := by
  rw [sum_fin2]
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j <;>
  simp [pM, Fin.succ_inj, eq_comm] <;> ring


open scoped Kronecker

def J (n : ℕ) : Matrix (Fin (n+2)) (Fin (n+2)) ℤ := Matrix.of fun _ _ => 1
def D (n : ℕ) : Matrix (Fin (n+2)) (Fin (n+2)) ℤ := fun i j => if j = 0 then u n i else 0

lemma qJp (n : ℕ) : qM n * J n * pM n = D n := by
  ext i j
  have h1 : ∀ k, (qM n * J n) i k = u n i := by
    intro k; simp [Matrix.mul_apply, J, qM_rowsum]
  rw [Matrix.mul_apply]; simp only [h1]
  rw [← Finset.mul_sum, pM_colsum]; simp [D]

variable {C α : Type*} [Fintype C] [DecidableEq C] [Fintype α] [DecidableEq α]

/-- The matrix with `n+2` identical twin blocks `B`, common mutual coupling `W`,
core `A`, core-to-twin coupling `E` and twin-to-core coupling `F`. -/
def twinMat (n : ℕ) (A : Matrix C C ℤ) (E : Matrix C α ℤ) (F : Matrix α C ℤ) (B W : Matrix α α ℤ) :
    Matrix (C ⊕ (Fin (n+2) × α)) (C ⊕ (Fin (n+2) × α)) ℤ :=
  fromBlocks A (Matrix.of fun c it => E c it.2) (Matrix.of fun it c => F it.2 c)
    (Matrix.of fun it ju => if it.1 = ju.1 then B it.2 ju.2 else W it.2 ju.2)

def Pbig (n : ℕ) : Matrix (C ⊕ (Fin (n+2) × α)) (C ⊕ (Fin (n+2) × α)) ℤ :=
  fromBlocks 1 0 0 (pM n ⊗ₖ (1 : Matrix α α ℤ))
def Qbig (n : ℕ) : Matrix (C ⊕ (Fin (n+2) × α)) (C ⊕ (Fin (n+2) × α)) ℤ :=
  fromBlocks 1 0 0 (qM n ⊗ₖ (1 : Matrix α α ℤ))

/-- the reduced form -/
def Nform (n : ℕ) (A : Matrix C C ℤ) (E : Matrix C α ℤ) (F : Matrix α C ℤ) (B W : Matrix α α ℤ) :
    Matrix (C ⊕ (Fin (n+2) × α)) (C ⊕ (Fin (n+2) × α)) ℤ :=
  fromBlocks A (Matrix.of fun c it => if it.1 = 0 then E c it.2 else 0) (Matrix.of fun it c => u n it.1 * F it.2 c)
    (Matrix.of fun it ju => (if it.1 = ju.1 then (B - W) it.2 ju.2 else 0) + D n it.1 ju.1 * W it.2 ju.2)

lemma Q_mul_P (n : ℕ) : (Qbig n : Matrix (C ⊕ (Fin (n+2) × α)) _ ℤ) * Pbig n = 1 := by
  simp [Qbig, Pbig, fromBlocks_multiply, ← mul_kronecker_mul, qM_mul_pM, ← fromBlocks_one]

lemma twin_kron (n : ℕ) (B W : Matrix α α ℤ) :
    (Matrix.of fun it ju : Fin (n+2) × α => if it.1 = ju.1 then B it.2 ju.2 else W it.2 ju.2) =
      (1 : Matrix (Fin (n+2)) (Fin (n+2)) ℤ) ⊗ₖ (B - W) + J n ⊗ₖ W := by
  ext ⟨i, t⟩ ⟨j, s⟩
  simp [kroneckerMap_apply, Matrix.one_apply, J]
  split_ifs <;> simp

theorem similarity (n : ℕ) (A : Matrix C C ℤ) (E : Matrix C α ℤ) (F : Matrix α C ℤ) (B W : Matrix α α ℤ) :
    Qbig n * twinMat n A E F B W * Pbig n = Nform n A E F B W := by
  unfold Qbig Pbig twinMat Nform
  rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  rw [twin_kron]
  refine ⟨trivial, ?_, ?_, ?_⟩
  · ext c ⟨i, t⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp [kroneckerMap_apply, Matrix.one_apply]
    rw [← Finset.mul_sum, pM_colsum]; split_ifs <;> simp
  · ext ⟨i, t⟩ c
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp [kroneckerMap_apply, Matrix.one_apply]
    rw [← Finset.sum_mul, qM_rowsum]
  · rw [Matrix.mul_add, Matrix.add_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
      ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, qM_mul_pM, Matrix.one_mul,
      Matrix.mul_one, qJp]
    ext ⟨i, t⟩ ⟨j, s⟩
    simp [kroneckerMap_apply, Matrix.one_apply]

end Twin

namespace Twin
open scoped Kronecker
variable {C α : Type*} [Fintype C] [DecidableEq C] [Fintype α] [DecidableEq α]

/-- regroup coordinates: (core, block 0, block 1) and the remaining blocks `2..n+1` -/
def e2 (n : ℕ) : C ⊕ (Fin (n+2) × α) ≃ (C ⊕ (α ⊕ α)) ⊕ (Fin n × α) where
  toFun
    | .inl c => .inl (.inl c)
    | .inr (i, t) => Fin.cases (.inl (.inr (.inl t)))
        (fun i' => Fin.cases (.inl (.inr (.inr t))) (fun m => .inr (m, t)) i') i
  invFun
    | .inl (.inl c) => .inl c
    | .inl (.inr (.inl t)) => .inr (0, t)
    | .inl (.inr (.inr t)) => .inr (1, t)
    | .inr (m, t) => .inr (m.succ.succ, t)
  left_inv := by
    rintro (c | ⟨i, t⟩)
    · rfl
    · refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun m => ?_) i) i <;> rfl
  right_inv := by
    rintro ((c | t | t) | ⟨m, t⟩) <;> rfl

/-- the compressed core `K` of Theorem 3.4, on coordinates `(x, z, w₂)` -/
def Kmat (n : ℕ) (A : Matrix C C ℤ) (E : Matrix C α ℤ) (F : Matrix α C ℤ) (B W : Matrix α α ℤ) :
    Matrix (C ⊕ (α ⊕ α)) (C ⊕ (α ⊕ α)) ℤ :=
  fromBlocks A (fromCols E 0) (fromRows (Matrix.of fun t c => ((n:ℤ)+2) * F t c) F)
    (fromBlocks (Matrix.of fun t s => B t s + ((n:ℤ)+1) * W t s) 0 W (B - W))

/-- **Compression (Theorem 3.4).** The twin matrix is integrally similar to
`K ⊕ (I_n ⊗ (B - W))`. -/
theorem compression (n : ℕ) (A : Matrix C C ℤ) (E : Matrix C α ℤ) (F : Matrix α C ℤ) (B W : Matrix α α ℤ) :
    reindex (e2 n) (e2 n) (Qbig n * twinMat n A E F B W * Pbig n) =
      fromBlocks (Kmat n A E F B W) 0 0 ((1 : Matrix (Fin n) (Fin n) ℤ) ⊗ₖ (B - W)) := by
  rw [similarity]
  ext x y
  rcases x with ((c | t | t) | ⟨m, t⟩) <;> rcases y with ((c' | s | s) | ⟨m', s⟩) <;>
    simp [e2, Nform, Kmat, D, u, Matrix.one_apply, kroneckerMap_apply, Fin.succ_inj, Matrix.smul_apply] <;> ring


/-- the quotient matrix `Q` of Theorems 3.2/3.3, with `r = n + 2` -/
def Qmat (n : ℕ) (A : Matrix C C ℤ) (E : Matrix C α ℤ) (F : Matrix α C ℤ) (B W : Matrix α α ℤ) :
    Matrix (C ⊕ α) (C ⊕ α) ℤ :=
  fromBlocks A E (Matrix.of fun t c => ((n:ℤ)+2) * F t c) (Matrix.of fun t s => B t s + ((n:ℤ)+1) * W t s)

lemma K_reindex (n : ℕ) (A : Matrix C C ℤ) (E : Matrix C α ℤ) (F : Matrix α C ℤ) (B W : Matrix α α ℤ) :
    reindex (Equiv.sumAssoc C α α).symm (Equiv.sumAssoc C α α).symm (Kmat n A E F B W) =
      fromBlocks (Qmat n A E F B W) 0 (fromCols F W) (B - W) := by
  ext x y
  rcases x with ((c | t) | t) <;> rcases y with ((c' | s) | s) <;> simp [Kmat, Qmat]

lemma det_K (n : ℕ) (A : Matrix C C ℤ) (E : Matrix C α ℤ) (F : Matrix α C ℤ) (B W : Matrix α α ℤ) :
    (Kmat n A E F B W).det = (Qmat n A E F B W).det * (B - W).det := by
  rw [← det_reindex_self (Equiv.sumAssoc C α α).symm, K_reindex, det_fromBlocks_zero₁₂]

lemma det_PQ (n : ℕ) :
    (Qbig n : Matrix (C ⊕ (Fin (n+2) × α)) _ ℤ).det * (Pbig n : Matrix (C ⊕ (Fin (n+2) × α)) _ ℤ).det = 1 := by
  rw [← det_mul, Q_mul_P, det_one]

/-- **Determinant formula (Theorem 3.3).** `det S = det (B - W) ^ (r - 1) * det Q` with `r = n + 2`. -/
theorem det_twin (n : ℕ) (A : Matrix C C ℤ) (E : Matrix C α ℤ) (F : Matrix α C ℤ) (B W : Matrix α α ℤ) :
    (twinMat n A E F B W).det = (B - W).det ^ (n+1) * (Qmat n A E F B W).det := by
  have h := congrArg Matrix.det (compression n A E F B W)
  rw [det_reindex_self, det_fromBlocks_zero₁₂, det_kronecker, det_one, one_pow, one_mul, det_K,
    det_mul, det_mul] at h
  have hPQ := det_PQ (C := C) (α := α) n
  simp only [Fintype.card_fin] at h
  calc (twinMat n A E F B W).det
      = (Qbig n : Matrix (C ⊕ (Fin (n+2) × α)) _ ℤ).det * (twinMat n A E F B W).det *
          (Pbig n : Matrix (C ⊕ (Fin (n+2) × α)) _ ℤ).det := by
        linear_combination (-(twinMat n A E F B W).det) * hPQ
    _ = _ := by rw [h]; ring

end Twin


namespace Twin

lemma pM_mul_qM (n : ℕ) : pM n * qM n = 1 := by
  ext i j
  rw [Matrix.mul_apply, sum_fin2]
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;>
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j <;>
  simp [qM, pM, Matrix.one_apply, Fin.succ_ne_zero, Fin.succ_inj, Finset.sum_ite_eq, eq_comm] <;> ring

section Coker
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The cokernel `ℤ^m / M ℤ^m` of a square integer matrix (the critical group when `M` is a reduced Laplacian). -/
abbrev coker (M : Matrix m m ℤ) := (m → ℤ) ⧸ LinearMap.range M.mulVecLin

/-- Integrally similar matrices have isomorphic cokernels. -/
noncomputable def cokerSimilar (Q P M : Matrix m m ℤ) (h : Q * P = 1) (h' : P * Q = 1) :
    coker (Q * M * P) ≃ₗ[ℤ] coker M :=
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


/-- Reindexing rows and columns by the same bijection does not change the cokernel. -/
noncomputable def cokerReindex (e : m ≃ n) (M : Matrix m m ℤ) :
    coker (reindex e e M) ≃ₗ[ℤ] coker M :=
  (Submodule.Quotient.equiv (LinearMap.range M.mulVecLin) (LinearMap.range (reindex e e M).mulVecLin)
    (LinearEquiv.funCongrLeft ℤ ℤ e.symm : (m → ℤ) ≃ₗ[ℤ] (n → ℤ))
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

/-- inclusion of the second block of coordinates -/
def inrLin : (n → ℤ) →ₗ[ℤ] (m ⊕ n → ℤ) where
  toFun w := Sum.elim 0 w
  map_add' a b := by ext (i | i) <;> simp
  map_smul' c a := by ext (i | i) <;> simp

/-- inclusion of the first block of coordinates -/
def inlLin : (m → ℤ) →ₗ[ℤ] (m ⊕ n → ℤ) where
  toFun w := Sum.elim w 0
  map_add' a b := by ext (i | i) <;> simp
  map_smul' c a := by ext (i | i) <;> simp

/-- **Exact sequence for a block lower-triangular matrix.** If `Q` is injective (`det Q ≠ 0`), then
`0 → coker Y → coker [[Q, 0], [X, Y]] → coker Q → 0` is exact. -/
theorem lowerTri_exact (Q : Matrix m m ℤ) (X : Matrix n m ℤ) (Y : Matrix n n ℤ) (hQ : Q.det ≠ 0) :
    ∃ (f : coker Y →ₗ[ℤ] coker (fromBlocks Q 0 X Y)) (g : coker (fromBlocks Q 0 X Y) →ₗ[ℤ] coker Q),
      Function.Injective f ∧ Function.Exact f g ∧ Function.Surjective g := by
  set L := fromBlocks Q 0 X Y
  have hf : LinearMap.range Y.mulVecLin ≤
      (LinearMap.ker ((LinearMap.range L.mulVecLin).mkQ ∘ₗ (inrLin (m := m)))) := by
    rintro _ ⟨w, rfl⟩
    simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    refine ⟨Sum.elim 0 w, ?_⟩
    ext (i | i) <;> simp [L, fromBlocks_mulVec, inrLin]
  have hg : LinearMap.range L.mulVecLin ≤
      LinearMap.ker ((LinearMap.range Q.mulVecLin).mkQ ∘ₗ (LinearMap.funLeft ℤ ℤ Sum.inl)) := by
    rintro _ ⟨v, rfl⟩
    simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    refine ⟨v ∘ Sum.inl, ?_⟩
    ext i; simp [L, fromBlocks_mulVec, LinearMap.funLeft]
  refine ⟨(LinearMap.range Y.mulVecLin).liftQ _ hf, (LinearMap.range L.mulVecLin).liftQ _ hg, ?_, ?_, ?_⟩
  · -- injectivity
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro a ha
    induction a using Submodule.Quotient.induction_on with
    | H w =>
      simp only [LinearMap.mem_ker, Submodule.liftQ_apply, LinearMap.coe_comp, Function.comp_apply,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at ha
      obtain ⟨v, hv⟩ := ha
      have h1 : Q *ᵥ (v ∘ Sum.inl) = 0 := by
        have := congrFun hv; ext i; simpa [L, fromBlocks_mulVec, inrLin] using this (Sum.inl i)
      have h0 : v ∘ Sum.inl = 0 := eq_zero_of_mulVec_eq_zero hQ h1
      have h2 : Y *ᵥ (v ∘ Sum.inr) = w := by
        ext i
        have := congrFun hv (Sum.inr i)
        have h0' : X *ᵥ (v ∘ Sum.inl) = 0 := by rw [h0, mulVec_zero]
        simp [L, fromBlocks_mulVec, inrLin] at this
        have h0'' := congrFun h0' i
        simp only [Pi.zero_apply] at h0''
        linarith [this, h0'']
      simp only [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
      exact ⟨v ∘ Sum.inr, h2⟩
  · -- exactness in the middle
    intro b
    constructor
    · induction b using Submodule.Quotient.induction_on with
      | H v =>
        intro hb
        simp only [Submodule.liftQ_apply, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero] at hb
        obtain ⟨x, hx⟩ := hb
        refine ⟨Submodule.Quotient.mk (v ∘ Sum.inr - X *ᵥ x), ?_⟩
        simp only [Submodule.liftQ_apply, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply]
        rw [Submodule.Quotient.eq]
        refine ⟨Sum.elim (-x) 0, ?_⟩
        ext (i | i)
        · have := congrFun hx i
          simp [L, fromBlocks_mulVec, inrLin, LinearMap.funLeft, mulVec_neg] at this ⊢
          linarith
        · simp [L, fromBlocks_mulVec, inrLin, mulVec_neg]
    · rintro ⟨a, rfl⟩
      induction a using Submodule.Quotient.induction_on with
      | H w =>
        simp only [Submodule.liftQ_apply, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact ⟨0, by ext i; simp [inrLin, LinearMap.funLeft]⟩
  · -- surjectivity
    intro c
    induction c using Submodule.Quotient.induction_on with
    | H x =>
      exact ⟨Submodule.Quotient.mk (Sum.elim x 0), by simp [LinearMap.funLeft]⟩


/-- Equal matrices have the same cokernel (as a linear equivalence, to move along rewrites). -/
noncomputable def cokerCongr {M M' : Matrix m m ℤ} (h : M = M') : coker M ≃ₗ[ℤ] coker M' := by
  subst h; exact LinearEquiv.refl ℤ _

/-- The cokernel of a block-diagonal matrix is the product of the cokernels. -/
noncomputable def cokerBlockDiag (K : Matrix m m ℤ) (D : Matrix n n ℤ) :
    coker (fromBlocks K 0 0 D) ≃ₗ[ℤ] coker K × coker D := by
  let L := fromBlocks K 0 0 D
  have h0 : LinearMap.range L.mulVecLin ≤ LinearMap.ker
      (LinearMap.prod ((LinearMap.range K.mulVecLin).mkQ ∘ₗ LinearMap.funLeft ℤ ℤ Sum.inl)
        ((LinearMap.range D.mulVecLin).mkQ ∘ₗ LinearMap.funLeft ℤ ℤ Sum.inr)) := by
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
      LinearMap.ker ((LinearMap.range L.mulVecLin).mkQ ∘ₗ (inlLin (n := n))) := by
    rintro _ ⟨w, rfl⟩
    simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact ⟨Sum.elim w 0, by ext (i | i) <;> simp [L, fromBlocks_mulVec, inlLin]⟩
  have h2 : LinearMap.range D.mulVecLin ≤
      LinearMap.ker ((LinearMap.range L.mulVecLin).mkQ ∘ₗ (inrLin (m := m))) := by
    rintro _ ⟨w, rfl⟩
    simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact ⟨Sum.elim 0 w, by ext (i | i) <;> simp [L, fromBlocks_mulVec, inrLin]⟩
  refine LinearEquiv.ofLinear ((LinearMap.range L.mulVecLin).liftQ _ h0)
    (LinearMap.coprod ((LinearMap.range K.mulVecLin).liftQ _ h1) ((LinearMap.range D.mulVecLin).liftQ _ h2))
    ?_ ?_
  · apply LinearMap.ext; rintro ⟨a, b⟩
    induction a using Submodule.Quotient.induction_on with | H x =>
    induction b using Submodule.Quotient.induction_on with | H y =>
    simp [inlLin, inrLin, LinearMap.funLeft, Function.comp_def]
    exact ⟨⟨0, by ext; simp⟩, ⟨0, by ext; simp⟩⟩
  · apply LinearMap.ext; intro c
    induction c using Submodule.Quotient.induction_on with | H v =>
    show Submodule.Quotient.mk (Sum.elim (v ∘ Sum.inl) (0 : n → ℤ)) + Submodule.Quotient.mk (Sum.elim (0 : m → ℤ) (v ∘ Sum.inr)) =
      (Submodule.Quotient.mk v : coker L)
    rw [← Submodule.Quotient.mk_add]; congr 1
    ext (i | i) <;> simp

/-- Short exact sequences transport along a linear equivalence of the middle term. -/
lemma ses_transport {A M M' Cq : Type*} [AddCommGroup A] [AddCommGroup M] [AddCommGroup M'] [AddCommGroup Cq]
    [Module ℤ A] [Module ℤ M] [Module ℤ M'] [Module ℤ Cq]
    (f : A →ₗ[ℤ] M) (g : M →ₗ[ℤ] Cq) (e : M ≃ₗ[ℤ] M')
    (h : Function.Injective f ∧ Function.Exact f g ∧ Function.Surjective g) :
    Function.Injective (e.toLinearMap ∘ₗ f) ∧ Function.Exact (e.toLinearMap ∘ₗ f) (g ∘ₗ e.symm.toLinearMap) ∧
      Function.Surjective (g ∘ₗ e.symm.toLinearMap) := by
  obtain ⟨hi, he, hs⟩ := h
  refine ⟨e.injective.comp hi, ?_, ?_⟩
  · intro y
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap, Set.mem_range]
    rw [he (e.symm y)]
    constructor
    · rintro ⟨a, ha⟩; exact ⟨a, by rw [ha]; simp⟩
    · rintro ⟨a, ha⟩; exact ⟨a, by rw [← ha]; simp⟩
  · intro c; obtain ⟨y, rfl⟩ := hs c; exact ⟨e y, by simp⟩

end Coker
end Twin

namespace Twin
open scoped Kronecker
variable {C α : Type*} [Fintype C] [DecidableEq C] [Fintype α] [DecidableEq α]

lemma kron_one_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Matrix α α ℤ) (v : ι × α → ℤ) (i : ι) (t : α) :
    (((1 : Matrix ι ι ℤ) ⊗ₖ D) *ᵥ v) (i, t) = (D *ᵥ (fun s => v (i, s))) t := by
  simp [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, Finset.sum_ite_eq]

/-- `coker (I_ι ⊗ D) ≅ (ι → coker D)`. -/
noncomputable def cokerKronOne {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Matrix α α ℤ) :
    coker ((1 : Matrix ι ι ℤ) ⊗ₖ D) ≃ₗ[ℤ] (ι → coker D) :=
  Submodule.Quotient.equiv _ (Submodule.pi Set.univ fun _ => LinearMap.range D.mulVecLin)
    (LinearEquiv.curry ℤ ℤ ι α)
    (by
      ext y; constructor
      · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
        intro i _
        exact ⟨fun s => v (i, s), by ext t; simp [kron_one_mulVec]⟩
      · intro hy
        choose w hw using fun i => hy i (Set.mem_univ i)
        refine ⟨((1 : Matrix ι ι ℤ) ⊗ₖ D) *ᵥ (fun p => w p.1 p.2), ⟨_, rfl⟩, ?_⟩
        ext i t
        simp [kron_one_mulVec, ← hw i]) ≪≫ₗ Submodule.quotientPi _

lemma P_mul_Q (n : ℕ) : (Pbig n : Matrix (C ⊕ (Fin (n+2) × α)) _ ℤ) * Qbig n = 1 := by
  simp [Qbig, Pbig, fromBlocks_multiply, ← mul_kronecker_mul, pM_mul_qM, ← fromBlocks_one]

/-- **Theorem 3.4, group form.** `coker S ≅ coker K × coker (I_{r-2} ⊗ (B - W))`. -/
noncomputable def cokerCompression (n : ℕ) (A : Matrix C C ℤ) (E : Matrix C α ℤ) (F : Matrix α C ℤ)
    (B W : Matrix α α ℤ) :
    coker (twinMat n A E F B W) ≃ₗ[ℤ]
      coker (Kmat n A E F B W) × coker ((1 : Matrix (Fin n) (Fin n) ℤ) ⊗ₖ (B - W)) :=
  (cokerSimilar (Qbig n) (Pbig n) (twinMat n A E F B W) (Q_mul_P n) (P_mul_Q n)).symm ≪≫ₗ
    (cokerReindex (e2 n) _).symm ≪≫ₗ cokerCongr (compression n A E F B W) ≪≫ₗ cokerBlockDiag _ _

/-- The single remaining extension: `0 → coker (B - W) → coker K → coker Q → 0`. -/
theorem K_ses (n : ℕ) (A : Matrix C C ℤ) (E : Matrix C α ℤ) (F : Matrix α C ℤ) (B W : Matrix α α ℤ)
    (hQ : (Qmat n A E F B W).det ≠ 0) :
    ∃ (f : coker (B - W) →ₗ[ℤ] coker (Kmat n A E F B W)) (g : coker (Kmat n A E F B W) →ₗ[ℤ] coker (Qmat n A E F B W)),
      Function.Injective f ∧ Function.Exact f g ∧ Function.Surjective g := by
  obtain ⟨f, g, h⟩ := lowerTri_exact (Qmat n A E F B W) (fromCols F W) (B - W) hQ
  let e : coker (fromBlocks (Qmat n A E F B W) 0 (fromCols F W) (B - W)) ≃ₗ[ℤ] coker (Kmat n A E F B W) :=
    (cokerCongr (K_reindex n A E F B W)).symm ≪≫ₗ cokerReindex _ _
  exact ⟨_, _, ses_transport f g e h⟩

/-- **Theorem 3.3 (twin factorization), group form.** With `r = n + 2` twin blocks and `det Q ≠ 0`,
`0 → coker (B - W) × coker (I_{r-2} ⊗ (B - W)) → coker S → coker Q → 0` is exact. -/
theorem twin_factorization_ses (n : ℕ) (A : Matrix C C ℤ) (E : Matrix C α ℤ) (F : Matrix α C ℤ)
    (B W : Matrix α α ℤ) (hQ : (Qmat n A E F B W).det ≠ 0) :
    ∃ (f : coker (B - W) × coker ((1 : Matrix (Fin n) (Fin n) ℤ) ⊗ₖ (B - W)) →ₗ[ℤ] coker (twinMat n A E F B W))
      (g : coker (twinMat n A E F B W) →ₗ[ℤ] coker (Qmat n A E F B W)),
      Function.Injective f ∧ Function.Exact f g ∧ Function.Surjective g := by
  obtain ⟨fK, gK, hi, he, hs⟩ := K_ses n A E F B W hQ
  set Φ := cokerCompression n A E F B W
  refine ⟨Φ.symm.toLinearMap ∘ₗ LinearMap.prodMap fK LinearMap.id, gK ∘ₗ LinearMap.fst ℤ _ _ ∘ₗ Φ.toLinearMap,
    ?_, ?_, ?_⟩
  · exact Φ.symm.injective.comp (Function.Injective.prodMap hi Function.injective_id)
  · intro y
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_fst, LinearEquiv.coe_toLinearMap,
      Set.mem_range, LinearMap.prodMap_apply, LinearMap.id_coe, id_eq, Prod.exists]
    rw [he (Φ y).1]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨a, (Φ y).2, ?_⟩
      rw [LinearEquiv.symm_apply_eq]; ext <;> simp [ha]
    · rintro ⟨a, b, rfl⟩
      exact ⟨a, by simp⟩
  · intro c
    obtain ⟨k, rfl⟩ := hs c
    exact ⟨Φ.symm (k, 0), by simp⟩


/-- **Theorem 3.3 (twin factorization), final form.** With `r = n + 2` twin blocks and `det Q ≠ 0`,
`0 → coker (B - W) ^ (r - 1) → coker S → coker Q → 0` is exact. -/
theorem twin_factorization (n : ℕ) (A : Matrix C C ℤ) (E : Matrix C α ℤ) (F : Matrix α C ℤ)
    (B W : Matrix α α ℤ) (hQ : (Qmat n A E F B W).det ≠ 0) :
    ∃ (f : (Fin (n+1) → coker (B - W)) →ₗ[ℤ] coker (twinMat n A E F B W))
      (g : coker (twinMat n A E F B W) →ₗ[ℤ] coker (Qmat n A E F B W)),
      Function.Injective f ∧ Function.Exact f g ∧ Function.Surjective g := by
  obtain ⟨f, g, hi, he, hs⟩ := twin_factorization_ses n A E F B W hQ
  -- `Fin (n+1) → M ≅ M × (Fin n → M)`, then `coker (I ⊗ (B - W)) ≅ Fin n → coker (B - W)`
  let e : (Fin (n+1) → coker (B - W)) ≃ₗ[ℤ] coker (B - W) × coker ((1 : Matrix (Fin n) (Fin n) ℤ) ⊗ₖ (B - W)) :=
    (Fin.consLinearEquiv ℤ (fun _ : Fin (n+1) => coker (B - W))).symm ≪≫ₗ
      LinearEquiv.prodCongr (LinearEquiv.refl ℤ _) (cokerKronOne (B - W)).symm
  refine ⟨f ∘ₗ e.toLinearMap, g, hi.comp e.injective, ?_, hs⟩
  intro y
  rw [he y]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨e.symm a, by simp⟩
  · rintro ⟨a, rfl⟩; exact ⟨e a, rfl⟩

end Twin


namespace Twin
open scoped Kronecker

/-- **Twin detection.** If a nonsingular integer matrix `M` contains `r = n + 2` pairwise uncoupled
copies of a block `B`, each coupled identically to the rest, then `coker B ^ (r - 1)` embeds in `coker M`. -/
theorem twin_subgroup {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (M : Matrix ι ι ℤ) (n : ℕ) (fib : Fin (n+2) × α → ι) (hfib : Function.Injective fib)
    (B : Matrix α α ℤ)
    (hB : ∀ i s i' s', M (fib (i, s)) (fib (i', s')) = if i = i' then B s s' else 0)
    (hE : ∀ x, x ∉ Set.range fib → ∀ i i' s, M x (fib (i, s)) = M x (fib (i', s)))
    (hF : ∀ x, x ∉ Set.range fib → ∀ i i' s, M (fib (i, s)) x = M (fib (i', s)) x)
    (hdet : M.det ≠ 0) :
    ∃ f : (Fin (n+1) → coker B) →ₗ[ℤ] coker M, Function.Injective f := by
  classical
  let C := {x // x ∉ Set.range fib}
  let e : ι ≃ C ⊕ (Fin (n+2) × α) :=
    (Equiv.sumCompl (fun x => x ∈ Set.range fib)).symm.trans
      ((Equiv.sumComm _ _).trans (Equiv.sumCongr (Equiv.refl C) (Equiv.ofInjective fib hfib).symm))
  have he1 : ∀ c : C, e.symm (Sum.inl c) = c.1 := fun c => rfl
  have he2 : ∀ p : Fin (n+2) × α, e.symm (Sum.inr p) = fib p := by
    intro p; simp [e, Equiv.ofInjective_apply]
  let A : Matrix C C ℤ := fun c c' => M c.1 c'.1
  let E : Matrix C α ℤ := fun c s => M c.1 (fib (0, s))
  let F : Matrix α C ℤ := fun s c => M (fib (0, s)) c.1
  have hre : reindex e e M = twinMat n A E F B 0 := by
    ext (c | ⟨i, s⟩) (c' | ⟨i', s'⟩)
    · simp only [reindex_apply, submatrix_apply, he1, twinMat]; rfl
    · simp only [reindex_apply, submatrix_apply, he1, he2, twinMat, fromBlocks_apply₁₂, of_apply, E]
      exact hE _ c.2 _ _ _
    · simp only [reindex_apply, submatrix_apply, he1, he2, twinMat, fromBlocks_apply₂₁, of_apply, F]
      exact hF _ c'.2 _ _ _
    · simp only [reindex_apply, submatrix_apply, he2, twinMat, fromBlocks_apply₂₂, of_apply, hB]
      split_ifs <;> simp
  have hdetS : (twinMat n A E F B 0).det ≠ 0 := by
    rw [← hre, det_reindex_self]; exact hdet
  have hQ : (Qmat n A E F B 0).det ≠ 0 := by
    intro h; apply hdetS; rw [det_twin, h, mul_zero]
  obtain ⟨f, g, hi, -, -⟩ := twin_factorization n A E F B 0 hQ
  have hBW : B - 0 = B := sub_zero B
  let iso : coker (twinMat n A E F B 0) ≃ₗ[ℤ] coker M := (cokerCongr hre).symm ≪≫ₗ cokerReindex e M
  let pre : (Fin (n+1) → coker B) ≃ₗ[ℤ] (Fin (n+1) → coker (B - 0)) :=
    LinearEquiv.piCongrRight (fun _ => cokerCongr hBW.symm)
  exact ⟨iso.toLinearMap ∘ₗ f ∘ₗ pre.toLinearMap, iso.injective.comp (hi.comp pre.injective)⟩

end Twin

open Finset

namespace DivGraph

/-- degree of `k` in the divisor graph on `{1, …, n}` -/
def deg (n k : ℕ) : ℕ := #{y ∈ Icc 1 n | y ≠ k ∧ (y ∣ k ∨ k ∣ y)}

lemma deg_formula {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    deg n k + 2 = #k.divisors + n / k := by
  have hsplit : ({y ∈ Icc 1 n | y ≠ k ∧ (y ∣ k ∨ k ∣ y)} : Finset ℕ) =
      (k.divisors.erase k) ∪ ({y ∈ Ioc 0 n | k ∣ y}.erase k) := by
    ext y
    simp only [mem_filter, mem_Icc, mem_union, mem_erase, Nat.mem_divisors, mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hne, hd | hd⟩
      · exact Or.inl ⟨hne, hd, by omega⟩
      · exact Or.inr ⟨hne, ⟨by omega, h2⟩, hd⟩
    · rintro (⟨hne, hd, -⟩ | ⟨hne, ⟨h1, h2⟩, hd⟩)
      · have := Nat.le_of_dvd (by omega) hd
        have : 0 < y := Nat.pos_of_dvd_of_pos hd (by omega)
        exact ⟨⟨by omega, by omega⟩, hne, Or.inl hd⟩
      · exact ⟨⟨by omega, h2⟩, hne, Or.inr hd⟩
  have hdisj : Disjoint (k.divisors.erase k) ({y ∈ Ioc 0 n | k ∣ y}.erase k) := by
    rw [Finset.disjoint_left]
    intro y h1 h2
    simp only [mem_erase, Nat.mem_divisors, mem_filter, mem_Ioc] at h1 h2
    exact h1.1 (Nat.dvd_antisymm h1.2.1 h2.2.2)
  have hk1 : k ∈ k.divisors := Nat.mem_divisors_self k (by omega)
  have hk2 : k ∈ ({y ∈ Ioc 0 n | k ∣ y} : Finset ℕ) := by simp [mem_filter]; omega
  unfold deg
  rw [hsplit, card_union_of_disjoint hdisj, card_erase_of_mem hk1, card_erase_of_mem hk2,
    Nat.Ioc_filter_dvd_card_eq_div]
  have : 1 ≤ #k.divisors := card_pos.mpr ⟨k, hk1⟩
  have : 1 ≤ n / k := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  omega


abbrev V (n : ℕ) := {j : ℕ // j ∈ Icc 2 n}

/-- Reduced Laplacian of the divisor graph `D_n` on `{1,…,n}`, reduced at the vertex `1`;
its cokernel is the critical (sandpile) group `K(D_n)`. -/
def Mred (n : ℕ) : Matrix (V n) (V n) ℤ := fun x y =>
  if x = y then (deg n x.1 : ℤ) else if (x.1 ∣ y.1 ∨ y.1 ∣ x.1) then -1 else 0

/-- The gadget `G_m = L(D_m) + diag(d)` on `{1,…,m}`, indexed by `s ↦ s + 1`. -/
def Gm (m : ℕ) : Matrix (Fin m) (Fin m) ℤ := fun s s' =>
  if s = s' then (deg m (s.1+1) : ℤ) + (#(s.1+1).divisors : ℤ)
  else if ((s.1+1) ∣ (s'.1+1) ∨ (s'.1+1) ∣ (s.1+1)) then -1 else 0

lemma Mred_symm (n : ℕ) (x y : V n) : Mred n x y = Mred n y x := by
  unfold Mred
  by_cases h : x = y
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]; simp only [or_comm]


lemma offdiag_card_lt (n : ℕ) (x : V n) :
    #{y ∈ (univ : Finset (V n)).erase x | x.1 ∣ y.1 ∨ y.1 ∣ x.1} < deg n x.1 := by
  have hx := (mem_Icc.mp x.2)
  have h1 : (1 : ℕ) ∈ ({y ∈ Icc 1 n | y ≠ x.1 ∧ (y ∣ x.1 ∨ x.1 ∣ y)} : Finset ℕ) := by
    simp only [mem_filter, mem_Icc]; exact ⟨⟨le_refl _, by omega⟩, by omega, Or.inl (one_dvd _)⟩
  have hle : #{y ∈ (univ : Finset (V n)).erase x | x.1 ∣ y.1 ∨ y.1 ∣ x.1} ≤
      #(({y ∈ Icc 1 n | y ≠ x.1 ∧ (y ∣ x.1 ∨ x.1 ∣ y)} : Finset ℕ).erase 1) := by
    apply card_le_card_of_injOn (fun y => y.1)
    · intro y hy
      simp only [coe_filter, mem_erase, mem_univ, and_true, Set.mem_setOf_eq] at hy
      have hy2 := mem_Icc.mp y.2
      simp only [coe_erase, coe_filter, mem_Icc, Set.mem_diff, Set.mem_setOf_eq, Set.mem_singleton_iff]
      refine ⟨⟨⟨by omega, hy2.2⟩, fun h => hy.1 (Subtype.ext h), hy.2.symm⟩, by omega⟩
    · intro a _ b _ h; exact Subtype.ext h
  rw [card_erase_of_mem h1] at hle
  have : 0 < deg n x.1 := card_pos.mpr ⟨1, h1⟩
  unfold deg at this ⊢; omega

lemma Mred_det_ne_zero (n : ℕ) : (Mred n).det ≠ 0 := by
  have hQ : ((Mred n).map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
    apply det_ne_zero_of_sum_row_lt_diag
    intro x
    have hrow : ∑ y ∈ univ.erase x, ‖((Mred n).map (Int.cast : ℤ → ℚ)) x y‖ =
        ∑ y ∈ univ.erase x, (if (x.1 ∣ y.1 ∨ y.1 ∣ x.1) then (1 : ℝ) else 0) := by
      apply sum_congr rfl
      intro y hy
      have hne : x ≠ y := fun h => (mem_erase.mp hy).1 h.symm
      simp only [Matrix.map_apply, Mred, if_neg hne]
      split_ifs <;> simp
    rw [hrow, Finset.sum_boole]
    have hd : ‖((Mred n).map (Int.cast : ℤ → ℚ)) x x‖ = (deg n x.1 : ℝ) := by
      simp only [Matrix.map_apply, Mred, if_pos rfl, Int.cast_natCast]
      rw [← Rat.norm_cast_real, if_pos trivial, Int.cast_natCast, Rat.cast_natCast, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
    rw [hd]
    exact_mod_cast offdiag_card_lt n x
  intro h; apply hQ
  rw [show (Mred n).map (Int.cast : ℤ → ℚ) = (Int.castRingHom ℚ).mapMatrix (Mred n) from rfl,
    ← RingHom.map_det, h, map_zero]

section Fibres
variable {n m k : ℕ} {q : Fin (k+2) → ℕ}

lemma m_lt_q (hsq : ∀ i, n < q i * q i) (hdiv : ∀ i, n / q i = m) (i : Fin (k+2)) : m < q i := by
  have h1 : n / q i * q i ≤ n := Nat.div_mul_le_self n (q i)
  rw [hdiv i] at h1
  exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 (hsq i))

lemma mq_le (hdiv : ∀ i, n / q i = m) (i : Fin (k+2)) : m * q i ≤ n := by
  have h1 : n / q i * q i ≤ n := Nat.div_mul_le_self n (q i)
  rwa [hdiv i] at h1

lemma not_dvd_small (hsq : ∀ i, n < q i * q i) (hdiv : ∀ i, n / q i = m) (i : Fin (k+2))
    {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) : ¬ q i ∣ j := by
  intro h
  have := Nat.le_of_dvd (by omega) h
  have := m_lt_q hsq hdiv i
  omega

/-- the fibre vertex `(s+1)·q_i` -/
def fibv (hq : ∀ i, (q i).Prime) (hdiv : ∀ i, n / q i = m) (p : Fin (k+2) × Fin m) : V n :=
  ⟨(p.2.1 + 1) * q p.1, by
    have h2 := (hq p.1).two_le
    have hle : (p.2.1 + 1) * q p.1 ≤ m * q p.1 := Nat.mul_le_mul_right _ (by omega)
    have := mq_le hdiv p.1
    simp only [mem_Icc]; constructor
    · nlinarith
    · omega⟩

lemma cross_not_dvd (hq : ∀ i, (q i).Prime) (hinj : Function.Injective q) (hsq : ∀ i, n < q i * q i)
    (hdiv : ∀ i, n / q i = m) {i i' : Fin (k+2)} (hii : i ≠ i') {j j' : ℕ} (hj' : 1 ≤ j') (hjm' : j' ≤ m) :
    ¬ j * q i ∣ j' * q i' := by
  intro h
  have h1 : q i ∣ j' * q i' := dvd_trans (dvd_mul_left _ _) h
  rcases (Nat.Prime.dvd_mul (hq i)).mp h1 with h2 | h2
  · exact not_dvd_small hsq hdiv i hj' hjm' h2
  · have := (Nat.prime_dvd_prime_iff_eq (hq i) (hq i')).mp h2
    exact hii (hinj this)

lemma fibv_injective (hq : ∀ i, (q i).Prime) (hinj : Function.Injective q) (hsq : ∀ i, n < q i * q i)
    (hdiv : ∀ i, n / q i = m) : Function.Injective (fibv hq hdiv) := by
  rintro ⟨i, s⟩ ⟨i', s'⟩ h
  have h' : (s.1 + 1) * q i = (s'.1 + 1) * q i' := congrArg Subtype.val h
  by_cases hii : i = i'
  · subst hii
    have : s.1 + 1 = s'.1 + 1 := Nat.eq_of_mul_eq_mul_right (hq i).pos h'
    simp only [Prod.mk.injEq, true_and]; exact Fin.ext (by omega)
  · exfalso
    apply cross_not_dvd hq hinj hsq hdiv hii (j := s.1 + 1) (j' := s'.1 + 1) (by omega) (by have := s'.2; omega)
    rw [h']

lemma deg_fibre (hq : ∀ i, (q i).Prime) (hsq : ∀ i, n < q i * q i) (hdiv : ∀ i, n / q i = m)
    (i : Fin (k+2)) {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    deg n (j * q i) = deg m j + #j.divisors := by
  have hcop : j.Coprime (q i) :=
    (Nat.coprime_comm).mp ((Nat.Prime.coprime_iff_not_dvd (hq i)).mpr (not_dvd_small hsq hdiv i hj1 hjm))
  have hdq : #(q i).divisors = 2 := by
    rw [Nat.Prime.divisors (hq i)]; exact card_pair (Nat.Prime.one_lt (hq i)).ne
  have hdj : #(j * q i).divisors = #j.divisors * 2 := by rw [Nat.Coprime.card_divisors_mul hcop, hdq]
  have hnd : n / (j * q i) = m / j := by
    rw [mul_comm, ← Nat.div_div_eq_div_mul, hdiv i]
  have h2 := (hq i).two_le
  have hle : j * q i ≤ n := le_trans (Nat.mul_le_mul_right _ hjm) (mq_le hdiv i)
  have f1 := deg_formula (n := n) (k := j * q i) (by nlinarith) hle
  have f2 := deg_formula (n := m) (k := j) hj1 hjm
  rw [hdj, hnd] at f1
  omega


lemma fib_block (hq : ∀ i, (q i).Prime) (hinj : Function.Injective q) (hsq : ∀ i, n < q i * q i)
    (hdiv : ∀ i, n / q i = m) (i : Fin (k+2)) (s : Fin m) (i' : Fin (k+2)) (s' : Fin m) :
    Mred n (fibv hq hdiv (i, s)) (fibv hq hdiv (i', s')) = if i = i' then Gm m s s' else 0 := by
  have hs := s.2; have hs' := s'.2
  by_cases hii : i = i'
  · subst hii
    rw [if_pos rfl]
    by_cases hss : s = s'
    · subst hss
      simp only [Mred, Gm, if_pos rfl, fibv]
      rw [deg_fibre hq hsq hdiv i (by omega) (by omega)]; push_cast; ring
    · have hne : fibv hq hdiv (i, s) ≠ fibv hq hdiv (i, s') := fun h =>
        hss (Prod.mk.inj (fibv_injective hq hinj hsq hdiv h)).2
      simp only [Mred]; rw [if_neg hne]
      simp only [Gm, if_neg hss, fibv, Nat.mul_dvd_mul_iff_right (hq i).pos]
  · have hne : fibv hq hdiv (i, s) ≠ fibv hq hdiv (i', s') := fun h =>
      hii (Prod.mk.inj (fibv_injective hq hinj hsq hdiv h)).1
    simp only [Mred]; rw [if_neg hne, if_neg hii]
    simp only [fibv]
    have hnc : ¬ ((s.1 + 1) * q i ∣ (s'.1 + 1) * q i' ∨ (s'.1 + 1) * q i' ∣ (s.1 + 1) * q i) := by
      rintro (h | h)
      · exact cross_not_dvd hq hinj hsq hdiv hii (by omega) (by omega) h
      · exact cross_not_dvd hq hinj hsq hdiv (Ne.symm hii) (by omega) (by omega) h
    exact if_neg hnc

lemma not_dvd_outside (hq : ∀ i, (q i).Prime) (hdiv : ∀ i, n / q i = m) (x : V n)
    (hx : x ∉ Set.range (fibv hq hdiv)) (i : Fin (k+2)) : ¬ q i ∣ x.1 := by
  rintro ⟨c, hc⟩
  have hx2 := mem_Icc.mp x.2
  have hc1 : 1 ≤ c := by rcases c with _ | c; · simp at hc; omega
                         · omega
  have hcm : c ≤ m := by
    rw [← hdiv i, Nat.le_div_iff_mul_le (hq i).pos, mul_comm]; omega
  apply hx
  refine ⟨(i, ⟨c - 1, by omega⟩), Subtype.ext ?_⟩
  simp only [fibv]; rw [hc]; rw [Nat.sub_add_cancel hc1, mul_comm]

lemma fib_couple (hq : ∀ i, (q i).Prime) (hdiv : ∀ i, n / q i = m) (x : V n)
    (hx : x ∉ Set.range (fibv hq hdiv)) (i : Fin (k+2)) (s : Fin m) :
    Mred n x (fibv hq hdiv (i, s)) = if x.1 ∣ s.1 + 1 then -1 else 0 := by
  have hne : x ≠ fibv hq hdiv (i, s) := fun h => hx ⟨(i, s), h.symm⟩
  have hnd := not_dvd_outside hq hdiv x hx i
  have hcop : x.1.Coprime (q i) := (Nat.coprime_comm).mp ((Nat.Prime.coprime_iff_not_dvd (hq i)).mpr hnd)
  simp only [Mred]; rw [if_neg hne]
  simp only [fibv]
  have key : (x.1 ∣ (s.1 + 1) * q i ∨ (s.1 + 1) * q i ∣ x.1) ↔ x.1 ∣ s.1 + 1 := by
    constructor
    · rintro (h | h)
      · exact hcop.dvd_of_dvd_mul_right h
      · exact absurd (dvd_trans (dvd_mul_left _ _) h) hnd
    · intro h; exact Or.inl (dvd_mul_of_dvd_left h _)
  simp only [key]

/-- **Theorem 4.2 (forced subgroup), Lean form.** If `r = k + 2` distinct primes `q_i` with
`q_i² > n` all have `⌊n / q_i⌋ = m`, then `coker(G_m)^(r-1)` embeds in the critical group
`coker(M_n)` of the divisor graph `D_n`. -/
theorem forced_subgroup (hq : ∀ i, (q i).Prime) (hinj : Function.Injective q)
    (hsq : ∀ i, n < q i * q i) (hdiv : ∀ i, n / q i = m) :
    ∃ f : (Fin (k+1) → Twin.coker (Gm m)) →ₗ[ℤ] Twin.coker (Mred n), Function.Injective f :=
  Twin.twin_subgroup (Mred n) k (fibv hq hdiv) (fibv_injective hq hinj hsq hdiv) (Gm m)
    (fib_block hq hinj hsq hdiv)
    (fun x hx i i' s => by rw [fib_couple hq hdiv x hx i s, fib_couple hq hdiv x hx i' s])
    (fun x hx i i' s => by rw [Mred_symm, Mred_symm n _ x, fib_couple hq hdiv x hx i s,
      fib_couple hq hdiv x hx i' s])
    (Mred_det_ne_zero n)

end Fibres
end DivGraph


namespace Twin

/-- **Twin determinant divisibility.** If `M` contains `r = n + 2` pairwise uncoupled copies of a block
`B`, each coupled identically to the rest, then `det B ^ (r - 1)` divides `det M`. -/
theorem twin_det_dvd {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (M : Matrix ι ι ℤ) (n : ℕ) (fib : Fin (n+2) × α → ι) (hfib : Function.Injective fib)
    (B : Matrix α α ℤ)
    (hB : ∀ i s i' s', M (fib (i, s)) (fib (i', s')) = if i = i' then B s s' else 0)
    (hE : ∀ x, x ∉ Set.range fib → ∀ i i' s, M x (fib (i, s)) = M x (fib (i', s)))
    (hF : ∀ x, x ∉ Set.range fib → ∀ i i' s, M (fib (i, s)) x = M (fib (i', s)) x) :
    B.det ^ (n+1) ∣ M.det := by
  classical
  let C := {x // x ∉ Set.range fib}
  let e : ι ≃ C ⊕ (Fin (n+2) × α) :=
    (Equiv.sumCompl (fun x => x ∈ Set.range fib)).symm.trans
      ((Equiv.sumComm _ _).trans (Equiv.sumCongr (Equiv.refl C) (Equiv.ofInjective fib hfib).symm))
  have he1 : ∀ c : C, e.symm (Sum.inl c) = c.1 := fun c => rfl
  have he2 : ∀ p : Fin (n+2) × α, e.symm (Sum.inr p) = fib p := by
    intro p; simp [e, Equiv.ofInjective_apply]
  let A : Matrix C C ℤ := fun c c' => M c.1 c'.1
  let E : Matrix C α ℤ := fun c s => M c.1 (fib (0, s))
  let F : Matrix α C ℤ := fun s c => M (fib (0, s)) c.1
  have hre : reindex e e M = twinMat n A E F B 0 := by
    ext (c | ⟨i, s⟩) (c' | ⟨i', s'⟩)
    · simp only [reindex_apply, submatrix_apply, he1, twinMat]; rfl
    · simp only [reindex_apply, submatrix_apply, he1, he2, twinMat, fromBlocks_apply₁₂, of_apply, E]
      exact hE _ c.2 _ _ _
    · simp only [reindex_apply, submatrix_apply, he1, he2, twinMat, fromBlocks_apply₂₁, of_apply, F]
      exact hF _ c'.2 _ _ _
    · simp only [reindex_apply, submatrix_apply, he2, twinMat, fromBlocks_apply₂₂, of_apply, hB]
      split_ifs <;> simp
  have h := det_twin n A E F B 0
  rw [sub_zero, ← hre, det_reindex_self] at h
  rw [h]; exact dvd_mul_right _ _

end Twin

namespace DivGraph

/-- **Theorem 5.4 for `p = 3` (conditional form).** If two distinct primes lie in `(m/2, m]`,
then `3 ∣ g_m = det G_m`. (By Ramanujan, two such primes exist for every `m ≥ 11`.) -/
theorem three_dvd_gm (m : ℕ) (l₁ l₂ : ℕ) (h₁ : l₁.Prime) (h₂ : l₂.Prime) (hne : l₁ ≠ l₂)
    (hl₁ : l₁ ≤ m) (hl₂ : l₂ ≤ m) (hm₁ : m < 2 * l₁) (hm₂ : m < 2 * l₂) :
    (3 : ℤ) ∣ (Gm m).det := by
  let L : Fin 2 → ℕ := ![l₁, l₂]
  have hLp : ∀ i, (L i).Prime := by intro i; fin_cases i <;> simpa [L]
  have hLm : ∀ i, L i ≤ m := by intro i; fin_cases i <;> simpa [L]
  have hL2 : ∀ i, m < 2 * L i := by intro i; fin_cases i <;> simpa [L]
  have hLinj : Function.Injective L := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp_all [L]
  let fib : Fin (0+2) × Fin 1 → Fin m := fun p => ⟨L p.1 - 1, by have := hLm p.1; have := (hLp p.1).pos; omega⟩
  have hfibv : ∀ p, (fib p).1 + 1 = L p.1 := by
    intro p; simp only [fib]; have := (hLp p.1).pos; omega
  have hfib : Function.Injective fib := by
    rintro ⟨i, s⟩ ⟨j, t⟩ h
    have h' := congrArg (fun x : Fin m => x.1 + 1) h
    simp only [hfibv] at h'
    have := hLinj h'; subst this
    simp [Subsingleton.elim s t]
  have adj : ∀ i (y : ℕ), 1 ≤ y → y ≤ m → y ≠ L i → ((L i ∣ y ∨ y ∣ L i) ↔ y = 1) := by
    intro i y hy1 hym hyne
    constructor
    · rintro (h | h)
      · obtain ⟨c, rfl⟩ := h
        have hc : c ≠ 1 := by rintro rfl; simp at hyne
        have hc0 : c ≠ 0 := by rintro rfl; simp at hy1
        have : 2 * L i ≤ L i * c := by rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
        have := hL2 i; omega
      · rcases (Nat.dvd_prime (hLp i)).mp h with h | h
        · exact h
        · exact absurd h hyne
    · rintro rfl; exact Or.inr (one_dvd _)
  have hdeg : ∀ i, (deg m (L i) : ℤ) + (#(L i).divisors : ℤ) = 3 := by
    intro i
    have f := deg_formula (n := m) (k := L i) (hLp i).pos (hLm i)
    have hd : #(L i).divisors = 2 := by
      rw [Nat.Prime.divisors (hLp i)]; exact card_pair (Nat.Prime.one_lt (hLp i)).ne
    have hq : m / L i = 1 := Nat.div_eq_of_lt_le (by simpa using hLm i) (by have := hL2 i; omega)
    omega
  have hxne : ∀ x : Fin m, x ∉ Set.range fib → ∀ i, x.1 + 1 ≠ L i := by
    intro x hx i h
    apply hx; refine ⟨(i, 0), Fin.ext ?_⟩
    have := hfibv (i, 0); simp only at this; omega
  have hrow : ∀ x : Fin m, x ∉ Set.range fib → ∀ i s,
      Gm m x (fib (i, s)) = if x.1 + 1 = 1 then -1 else 0 := by
    intro x hx i s
    have hne' : x ≠ fib (i, s) := fun h => hx ⟨(i, s), h.symm⟩
    have key : (x.1 + 1 ∣ (fib (i, s)).1 + 1 ∨ (fib (i, s)).1 + 1 ∣ x.1 + 1) ↔ x.1 + 1 = 1 := by
      rw [hfibv, or_comm]; exact adj i (x.1 + 1) (by omega) (by omega) (hxne x hx i)
    simp only [Gm]; rw [if_neg hne']
    simp only [key]
  have hBlk : ∀ i s i' s', Gm m (fib (i, s)) (fib (i', s')) =
      if i = i' then (!![3] : Matrix (Fin 1) (Fin 1) ℤ) s s' else 0 := by
    intro i s i' s'
    have hs : s = 0 := Subsingleton.elim _ _
    have hs' : s' = 0 := Subsingleton.elim _ _
    subst hs; subst hs'
    by_cases hii : i = i'
    · subst hii
      have hd := hdeg i
      rw [← hfibv (i, 0)] at hd
      simp only [Gm, if_pos rfl]; simpa using hd
    · have hne' : fib (i, 0) ≠ fib (i', 0) := fun h => hii (Prod.mk.inj (hfib h)).1
      have hL1 : L i' ≠ 1 := (hLp i').one_lt.ne'
      have hneL : L i' ≠ L i := fun h => hii (hLinj h).symm
      have key : ¬ ((fib (i, 0)).1 + 1 ∣ (fib (i', 0)).1 + 1 ∨ (fib (i', 0)).1 + 1 ∣ (fib (i, 0)).1 + 1) := by
        rw [hfibv, hfibv]; dsimp only
        rw [adj i (L i') (hLp i').pos (hLm i') hneL]; exact hL1
      simp only [Gm]; rw [if_neg hne', if_neg hii, if_neg key]
  have hsym : ∀ a b : Fin m, Gm m a b = Gm m b a := by
    intro a b; unfold Gm
    by_cases hab : a = b
    · subst hab; rfl
    · rw [if_neg hab, if_neg (Ne.symm hab)]; simp only [or_comm]
  have h := Twin.twin_det_dvd (Gm m) 0 fib hfib !![3] hBlk
    (fun x hx i i' s => by rw [hrow x hx i s, hrow x hx i' s])
    (fun x hx i i' s => by rw [hsym, hsym _ x, hrow x hx i s, hrow x hx i' s])
  simpa [Matrix.det_fin_one] using h

end DivGraph


/-!
# Revision 4 candidate (experimental): Theorems 5.3 and 5.4 for all primes

Uses only Mathlib (the prime number theorem `Nat.eventually_exists_prime_mem_Ioc_sub` is in Mathlib)
and the twin machinery above. No new axioms.
-/

namespace DivGraph
open Finset

/-- The weighted gadget `A_m^{(w)} = L(D_m) + (w - 1) diag(d)` on `{1,…,m}`, indexed by `s ↦ s + 1`. -/
def Aw (m : ℕ) (w : ℤ) : Matrix (Fin m) (Fin m) ℤ := fun s s' =>
  if s = s' then (deg m (s.1+1) : ℤ) + (w - 1) * (#(s.1+1).divisors : ℤ)
  else if ((s.1+1) ∣ (s'.1+1) ∨ (s'.1+1) ∣ (s.1+1)) then -1 else 0

lemma Aw_two (m : ℕ) : Aw m 2 = Gm m := by
  ext s s'; unfold Aw Gm; split_ifs <;> ring

lemma Aw_symm (m : ℕ) (w : ℤ) (a b : Fin m) : Aw m w a b = Aw m w b a := by
  unfold Aw
  by_cases hab : a = b
  · subst hab; rfl
  · rw [if_neg hab, if_neg (Ne.symm hab)]; simp only [or_comm]

lemma det_Aw_one (w : ℤ) : (Aw 1 w).det = w - 1 := by
  rw [Matrix.det_unique]
  have h0 : deg 1 1 = 0 := by decide
  simp [Aw, h0]

section Weighted
variable {a b : ℕ} {q : Fin 2 → ℕ}

/-- the fibre vertex `(s+1)·q_i`, as an index of `Fin a` (vertex `v` ↔ index `v - 1`) -/
def fibW (hq : ∀ i, (q i).Prime) (hdiv : ∀ i, a / q i = b) (p : Fin 2 × Fin b) : Fin a :=
  ⟨(p.2.1 + 1) * q p.1 - 1, by
    have h2 := (hq p.1).two_le
    have hle : (p.2.1 + 1) * q p.1 ≤ b * q p.1 := Nat.mul_le_mul_right _ (by omega)
    have := mq_le (k := 0) hdiv p.1
    have : 1 ≤ (p.2.1 + 1) * q p.1 := by nlinarith
    omega⟩

lemma fibW_val (hq : ∀ i, (q i).Prime) (hdiv : ∀ i, a / q i = b) (p : Fin 2 × Fin b) :
    (fibW hq hdiv p).1 + 1 = (p.2.1 + 1) * q p.1 := by
  have h2 := (hq p.1).two_le
  have : 1 ≤ (p.2.1 + 1) * q p.1 := by nlinarith
  simp only [fibW]; omega

lemma fibW_injective (hq : ∀ i, (q i).Prime) (hinj : Function.Injective q) (hsq : ∀ i, a < q i * q i)
    (hdiv : ∀ i, a / q i = b) : Function.Injective (fibW hq hdiv) := by
  rintro ⟨i, s⟩ ⟨i', s'⟩ h
  have h' : (s.1 + 1) * q i = (s'.1 + 1) * q i' := by
    rw [← fibW_val hq hdiv (i, s), ← fibW_val hq hdiv (i', s'), h]
  by_cases hii : i = i'
  · subst hii
    have : s.1 + 1 = s'.1 + 1 := Nat.eq_of_mul_eq_mul_right (hq i).pos h'
    simp only [Prod.mk.injEq, true_and]; exact Fin.ext (by omega)
  · exfalso
    apply cross_not_dvd (k := 0) hq hinj hsq hdiv hii (j := s.1 + 1) (j' := s'.1 + 1) (by omega)
      (by have := s'.2; omega)
    rw [h']

lemma card_divisors_fibre (hq : ∀ i, (q i).Prime) (hsq : ∀ i, a < q i * q i) (hdiv : ∀ i, a / q i = b)
    (i : Fin 2) {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ b) : #(j * q i).divisors = #j.divisors * 2 := by
  have hcop : j.Coprime (q i) :=
    (Nat.coprime_comm).mp ((Nat.Prime.coprime_iff_not_dvd (hq i)).mpr
      (not_dvd_small (k := 0) hsq hdiv i hj1 hjm))
  have hdq : #(q i).divisors = 2 := by
    rw [Nat.Prime.divisors (hq i)]; exact card_pair (Nat.Prime.one_lt (hq i)).ne
  rw [Nat.Coprime.card_divisors_mul hcop, hdq]

lemma fibW_block (hq : ∀ i, (q i).Prime) (hinj : Function.Injective q) (hsq : ∀ i, a < q i * q i)
    (hdiv : ∀ i, a / q i = b) (w : ℤ) (i : Fin 2) (s : Fin b) (i' : Fin 2) (s' : Fin b) :
    Aw a w (fibW hq hdiv (i, s)) (fibW hq hdiv (i', s')) = if i = i' then Aw b (2 * w) s s' else 0 := by
  have hs := s.2; have hs' := s'.2
  by_cases hii : i = i'
  · subst hii
    rw [if_pos rfl]
    by_cases hss : s = s'
    · subst hss
      simp only [Aw, if_pos rfl]
      rw [fibW_val, deg_fibre (k := 0) hq hsq hdiv i (by omega) (by omega),
        card_divisors_fibre hq hsq hdiv i (by omega) (by omega)]
      push_cast; ring
    · have hne : fibW hq hdiv (i, s) ≠ fibW hq hdiv (i, s') := fun h =>
        hss (Prod.mk.inj (fibW_injective hq hinj hsq hdiv h)).2
      simp only [Aw]; rw [if_neg hne, if_neg hss, fibW_val, fibW_val]
      simp only [Nat.mul_dvd_mul_iff_right (hq i).pos]
  · have hne : fibW hq hdiv (i, s) ≠ fibW hq hdiv (i', s') := fun h =>
      hii (Prod.mk.inj (fibW_injective hq hinj hsq hdiv h)).1
    simp only [Aw]; rw [if_neg hne, if_neg hii, fibW_val, fibW_val]
    have hnc : ¬ ((s.1 + 1) * q i ∣ (s'.1 + 1) * q i' ∨ (s'.1 + 1) * q i' ∣ (s.1 + 1) * q i) := by
      rintro (h | h)
      · exact cross_not_dvd (k := 0) hq hinj hsq hdiv hii (by omega) (by omega) h
      · exact cross_not_dvd (k := 0) hq hinj hsq hdiv (Ne.symm hii) (by omega) (by omega) h
    exact if_neg hnc

lemma fibW_couple (hq : ∀ i, (q i).Prime) (hsq : ∀ i, a < q i * q i) (hdiv : ∀ i, a / q i = b)
    (w : ℤ) (x : Fin a) (hx : x ∉ Set.range (fibW hq hdiv)) (i : Fin 2) (s : Fin b) :
    Aw a w x (fibW hq hdiv (i, s)) = if x.1 + 1 ∣ s.1 + 1 then -1 else 0 := by
  have hne : x ≠ fibW hq hdiv (i, s) := fun h => hx ⟨(i, s), h.symm⟩
  have hnd : ¬ q i ∣ x.1 + 1 := by
    rintro ⟨c, hc⟩
    have hc1 : 1 ≤ c := by
      rcases c with _ | c
      · simp at hc
      · omega
    have hcm : c ≤ b := by
      rw [← hdiv i, Nat.le_div_iff_mul_le (hq i).pos, mul_comm]; have := x.2; omega
    apply hx
    refine ⟨(i, ⟨c - 1, by omega⟩), Fin.ext ?_⟩
    have := fibW_val hq hdiv (i, ⟨c - 1, by omega⟩)
    simp only at this
    rw [Nat.sub_add_cancel hc1] at this
    rw [mul_comm] at hc; omega
  have hcop : (x.1 + 1).Coprime (q i) :=
    (Nat.coprime_comm).mp ((Nat.Prime.coprime_iff_not_dvd (hq i)).mpr hnd)
  have key : (x.1 + 1 ∣ (fibW hq hdiv (i, s)).1 + 1 ∨ (fibW hq hdiv (i, s)).1 + 1 ∣ x.1 + 1) ↔
      x.1 + 1 ∣ s.1 + 1 := by
    rw [fibW_val]
    constructor
    · rintro (h | h)
      · exact hcop.dvd_of_dvd_mul_right h
      · exact absurd (dvd_trans (dvd_mul_left _ _) h) hnd
    · intro h; exact Or.inl (dvd_mul_of_dvd_left h _)
  simp only [Aw]; rw [if_neg hne]
  simp only [key]

/-- **Nesting step (Lemma 4.1 with weights).** Two primes `q > √a` with `⌊a/q⌋ = b` force
`det A_b^{(2w)} ∣ det A_a^{(w)}`. -/
theorem det_step (hq : ∀ i, (q i).Prime) (hinj : Function.Injective q) (hsq : ∀ i, a < q i * q i)
    (hdiv : ∀ i, a / q i = b) (w : ℤ) : (Aw b (2 * w)).det ∣ (Aw a w).det := by
  have h := Twin.twin_det_dvd (Aw a w) 0 (fibW hq hdiv) (fibW_injective hq hinj hsq hdiv) (Aw b (2 * w))
    (fibW_block hq hinj hsq hdiv w)
    (fun x hx i i' s => by rw [fibW_couple hq hsq hdiv w x hx i s, fibW_couple hq hsq hdiv w x hx i' s])
    (fun x hx i i' s => by
      rw [Aw_symm, Aw_symm a w _ x, fibW_couple hq hsq hdiv w x hx i s, fibW_couple hq hsq hdiv w x hx i' s])
  simpa using h

end Weighted

/-- From the prime number theorem: for every `b ≥ 1`, all large `a` admit two distinct primes
`ℓ > √a` with `⌊a/ℓ⌋ = b`. -/
theorem eventually_two_primes_class (b : ℕ) (hb : 1 ≤ b) :
    ∃ M : ℕ, ∀ a ≥ M, ∃ q : Fin 2 → ℕ, (∀ i, (q i).Prime) ∧ Function.Injective q ∧
      (∀ i, a < q i * q i) ∧ (∀ i, a / q i = b) := by
  set ε : ℝ := 1 / (4 * (b : ℝ) + 4) with hε
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hε1 : ε < 1 := by rw [hε, div_lt_one (by positivity)]; linarith
  have h1 := Nat.eventually_exists_prime_mem_Ioc_sub hε0
  have h2 : ∀ᶠ y : ℝ in Filter.atTop, ∃ p : ℕ, p.Prime ∧ (p : ℝ) ∈ Set.Ioc ((1 - ε) * ((1 - ε) * y)) ((1 - ε) * y) :=
    (Filter.tendsto_id.const_mul_atTop (by linarith : 0 < 1 - ε)).eventually h1
  have hT : Filter.Tendsto (fun a : ℕ => (a : ℝ) / b) Filter.atTop Filter.atTop :=
    (tendsto_natCast_atTop_atTop).atTop_div_const (by linarith)
  have hev := (hT.eventually (h1.and h2)).and
    (Filter.eventually_gt_atTop ((b + 1) * (b + 1) * 4 : ℕ))
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
  refine ⟨M, fun a ha => ?_⟩
  obtain ⟨⟨⟨p1, hp1, hp1m⟩, ⟨p2, hp2, hp2m⟩⟩, hbig⟩ := hM a ha
  have hp1l := hp1m.1; have hp1u := hp1m.2; have hp2l := hp2m.1; have hp2u := hp2m.2
  set y : ℝ := (a : ℝ) / b with hy
  have ha0 : (0 : ℝ) < a := by
    have : ((b + 1) * (b + 1) * 4 : ℕ) < a := hbig
    exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) this)
  have hy0 : 0 < y := by rw [hy]; positivity
  have hyb : (b : ℝ) * y = a := by rw [hy]; field_simp
  -- both primes lie in ((1-ε)^2 y, y] ⊆ (a/(b+1), a/b]
  have hlow : (a : ℝ) / (b + 1) < (1 - ε) * ((1 - ε) * y) := by
    have hsq : (1 - ε) * (1 - ε) ≥ 1 - 2 * ε := by nlinarith
    have : (1 - 2 * ε) * y > (a : ℝ) / (b + 1) := by
      rw [hε, hy]; field_simp; ring_nf; nlinarith
    nlinarith
  have hne : p1 ≠ p2 := by
    rintro rfl; linarith [hp1l, hp2u]
  let q : Fin 2 → ℕ := ![p1, p2]
  have hmem : ∀ i, (a : ℝ) / (b + 1) < (q i : ℝ) ∧ (q i : ℝ) ≤ y := by
    intro i; fin_cases i
    · refine ⟨?_, by simpa [q] using hp1u⟩
      show (a : ℝ) / (b + 1) < (p1 : ℝ)
      have : (1 - ε) * ((1 - ε) * y) ≤ (1 - ε) * y := by nlinarith
      linarith
    · refine ⟨by simpa [q] using hlow.trans hp2l, ?_⟩
      show (p2 : ℝ) ≤ y
      have : (1 - ε) * y ≤ y := by nlinarith
      linarith
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simpa [q]
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp [q] at h; exact hne h) | (exfalso; simp [q] at h; exact hne h.symm)
  · intro i
    obtain ⟨hl, -⟩ := hmem i
    have hbig' : (((b + 1) * (b + 1) * 4 : ℕ) : ℝ) < a := by exact_mod_cast hbig
    push_cast at hbig'
    have hq0 : (0 : ℝ) < q i := lt_of_le_of_lt (by positivity) hl
    have : (a : ℝ) < (q i : ℝ) * (q i : ℝ) := by
      have h3 : (a : ℝ) / (b + 1) * ((a : ℝ) / (b + 1)) > a := by
        rw [gt_iff_lt, div_mul_div_comm, lt_div_iff₀ (by positivity)]; nlinarith
      have hl0 : (0 : ℝ) < (a : ℝ) / (b + 1) := by positivity
      have h4 : (a : ℝ) / (b + 1) * ((a : ℝ) / (b + 1)) < (q i : ℝ) * (q i : ℝ) :=
        mul_lt_mul'' hl hl hl0.le hl0.le
      linarith
    exact_mod_cast this
  · intro i
    obtain ⟨hl, hu⟩ := hmem i
    have hq0 : (0 : ℝ) < q i := lt_of_le_of_lt (by positivity) hl
    have hqpos : 0 < q i := by exact_mod_cast hq0
    apply Nat.div_eq_of_lt_le
    · have : (b : ℝ) * q i ≤ a := by rw [← hyb]; nlinarith
      have : ((b * q i : ℕ) : ℝ) ≤ a := by push_cast; linarith
      exact_mod_cast this
    · have : (a : ℝ) < (b + 1) * q i := by rw [div_lt_iff₀ (by positivity)] at hl; linarith
      have : (a : ℝ) < (((b + 1) * q i : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this

/-- The divisibility recursion behind Theorem 5.2 for divisibility (`t = 2`). -/
theorem exists_dvd_det_Aw (p : ℕ) : ∀ k : ℕ, ∀ w : ℤ, (p : ℤ) ∣ 2 ^ k * w - 1 →
    ∃ a, 1 ≤ a ∧ (p : ℤ) ∣ (Aw a w).det := by
  intro k
  induction k with
  | zero => intro w h; exact ⟨1, le_rfl, by rw [det_Aw_one]; simpa using h⟩
  | succ k ih =>
    intro w h
    obtain ⟨b, hb, hpb⟩ := ih (2 * w) (by rw [pow_succ] at h; ring_nf at h ⊢; exact h)
    obtain ⟨M, hM⟩ := eventually_two_primes_class b hb
    obtain ⟨q, hq, hinj, hsq, hdiv⟩ := hM (max M b) (le_max_left _ _)
    refine ⟨max M b, le_trans hb (le_max_right _ _), dvd_trans hpb (det_step hq hinj hsq hdiv w)⟩

lemma Aw_four_two : Aw 4 2 = !![4, -1, -1, -1; -1, 4, 0, -1; -1, 0, 3, 0; -1, -1, 0, 5] := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

lemma Aw_four_four : Aw 4 4 = !![6, -1, -1, -1; -1, 8, 0, -1; -1, 0, 7, 0; -1, -1, 0, 11] := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

lemma det_Aw_four_two : (Aw 4 2).det = 176 := by
  rw [Aw_four_two, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_succ_row_zero, Matrix.submatrix_apply, Fin.succAbove]

lemma det_Aw_four_four : (Aw 4 4).det = 3420 := by
  rw [Aw_four_four, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_succ_row_zero, Matrix.submatrix_apply, Fin.succAbove]

lemma fermat_two (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) : (p : ℤ) ∣ 2 ^ (p - 1) - 1 := by
  haveI := Fact.mk hp
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 p).mp h')
    omega
  have := ZMod.pow_card_sub_one_eq_one h2
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast; rw [this, sub_self]

/-- **Theorem 5.3.** Every prime divides some gadget determinant `g_m = det G_m`. -/
theorem every_prime_dvd_some_gm (p : ℕ) (hp : p.Prime) : ∃ m, 1 ≤ m ∧ (p : ℤ) ∣ (Gm m).det := by
  by_cases h2 : p = 2
  · subst h2
    exact ⟨4, by norm_num, by rw [← Aw_two, det_Aw_four_two]; norm_num⟩
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    obtain ⟨a, ha, hpa⟩ := exists_dvd_det_Aw p (p - 2) 2 (by
      have : (2 : ℤ) ^ (p - 2) * 2 = 2 ^ (p - 1) := by
        rw [← pow_succ]; congr 1; omega
      rw [this]; exact fermat_two p hp hp3)
    exact ⟨a, ha, by rw [← Aw_two]; exact hpa⟩

/-- **Theorem 5.4 (eventual divisibility).** For every prime `p`, `p ∣ g_m` for all large `m`. -/
theorem eventually_prime_dvd_gm (p : ℕ) (hp : p.Prime) : ∃ M, ∀ m ≥ M, (p : ℤ) ∣ (Gm m).det := by
  -- a block `A_b^{(4)}` with `p ∣ det`
  obtain ⟨b, hb, hpb⟩ : ∃ b, 1 ≤ b ∧ (p : ℤ) ∣ (Aw b 4).det := by
    by_cases h2 : p = 2
    · subst h2; exact ⟨4, by norm_num, by rw [det_Aw_four_four]; norm_num⟩
    · have hp3 : 3 ≤ p := by have := hp.two_le; omega
      exact exists_dvd_det_Aw p (p - 3) 4 (by
        have : (2 : ℤ) ^ (p - 3) * 4 = 2 ^ (p - 1) := by
          rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
        rw [this]; exact fermat_two p hp hp3)
  obtain ⟨M, hM⟩ := eventually_two_primes_class b hb
  refine ⟨M, fun m hm => ?_⟩
  obtain ⟨q, hq, hinj, hsq, hdiv⟩ := hM m hm
  rw [← Aw_two]
  exact dvd_trans hpb (by simpa [show (2 : ℤ) * 2 = 4 by norm_num] using det_step hq hinj hsq hdiv 2)

end DivGraph

#print axioms DivGraph.every_prime_dvd_some_gm
#print axioms DivGraph.eventually_prime_dvd_gm
