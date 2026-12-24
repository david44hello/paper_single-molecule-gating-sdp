-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Proofs.Dwell
public import GatingSDP.Proofs.Covariance
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Theorem 2.9: the reversible open-channel pore blocker

Uniqueness of a positive detailed-balance vector (up to scaling) under irreducibility forces the
stationary vector of the blocked chain; from it follow the uniform spectral shift of `S_OO`, the
flux and mean-dwell laws, the rank-one gateway update, and the vanishing of `C_OO` when the open
boundary flux is parallel to `Π_O^{1/2} 𝟙_O`. -/

open Matrix
namespace GatingSDP.Blocker
noncomputable section

variable {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C]

/-! ## The augmented generator restricted to apo states -/

/-- The apo embedding `O ⊕ C → O ⊕ (C ⊕ Unit)`. -/
def emb : O ⊕ C → O ⊕ (C ⊕ Unit) := Sum.map id Sum.inl

theorem blockerQ_emb (Q0 : Matrix (O ⊕ C) (O ⊕ C) ℝ) (kon : ℝ) (koff : O → ℝ) (a b : O ⊕ C)
    (hab : a ≠ b) : blockerQ Q0 kon koff (emb a) (emb b) = Q0 a b := by
  rcases a with o | c <;> rcases b with o' | c' <;>
    simp only [emb, Sum.map_inl, Sum.map_inr, id_eq, blockerQ, of_apply]
  rw [if_neg (fun h => hab (congrArg Sum.inl h)), sub_zero]

/-- A positive-rate apo path lifts to the augmented chain. -/
theorem blocker_lift (X0 : ReversibleCTMC O C) (kon : ℝ) (koff : O → ℝ) (a b : O ⊕ C) :
    Relation.ReflTransGen (fun x y => 0 < blockerQ X0.Q kon koff x y) (emb a) (emb b) := by
  induction X0.irreducible a b with
  | refl => exact .refl
  | @tail x y _ hxy ih =>
    by_cases h : x = y
    · subst h
      exact ih
    · have h2 : 0 < blockerQ X0.Q kon koff (emb x) (emb y) := by
        rw [blockerQ_emb _ _ _ _ _ h]
        exact hxy
      exact ih.tail h2

theorem blocker_irreducible [Nonempty O] (X0 : ReversibleCTMC O C) (kon : ℝ) (hkon : 0 < kon)
    (koff : O → ℝ) (hkoff : ∀ o, 0 < koff o) (i j : O ⊕ (C ⊕ Unit)) :
    Relation.ReflTransGen (fun x y => 0 < blockerQ X0.Q kon koff x y) i j := by
  let o0 := Classical.arbitrary O
  have toHub : ∀ i, Relation.ReflTransGen (fun x y => 0 < blockerQ X0.Q kon koff x y) i
      (Sum.inl o0) := by
    intro i
    rcases i with o | c | u
    · exact blocker_lift X0 kon koff (Sum.inl o) (Sum.inl o0)
    · exact blocker_lift X0 kon koff (Sum.inr c) (Sum.inl o0)
    · exact .single (by simp only [blockerQ, of_apply]; exact hkoff o0)
  have fromHub : ∀ j, Relation.ReflTransGen (fun x y => 0 < blockerQ X0.Q kon koff x y)
      (Sum.inl o0) j := by
    intro j
    rcases j with o | c | u
    · exact blocker_lift X0 kon koff (Sum.inl o0) (Sum.inl o)
    · exact blocker_lift X0 kon koff (Sum.inl o0) (Sum.inr c)
    · exact .single (by simp only [blockerQ, of_apply]; exact hkon)
  exact (toHub i).trans (fromHub j)

theorem blockerQ_offDiag (X0 : ReversibleCTMC O C) (kon : ℝ) (hkon : 0 ≤ kon) (koff : O → ℝ)
    (hkoff : ∀ o, 0 ≤ koff o) (i j : O ⊕ (C ⊕ Unit)) (hij : i ≠ j) :
    0 ≤ blockerQ X0.Q kon koff i j := by
  rcases i with o | c | u <;> rcases j with o' | c' | u'
  · have ho : o ≠ o' := fun h => hij (congrArg Sum.inl h)
    simp only [blockerQ, of_apply]
    rw [if_neg ho, sub_zero]
    exact X0.offDiag_nonneg _ _ (fun h => ho (Sum.inl.inj h))
  · exact X0.offDiag_nonneg _ _ Sum.inl_ne_inr
  · exact hkon
  · exact X0.offDiag_nonneg _ _ Sum.inr_ne_inl
  · have hc : c ≠ c' := fun h => hij (congrArg (Sum.inr ∘ Sum.inl) h)
    exact X0.offDiag_nonneg _ _ (fun h => hc (Sum.inr.inj h))
  · exact le_refl 0
  · exact hkoff o'
  · exact le_refl 0
  · exact absurd rfl hij

theorem blockerQ_rowSum (Q0 : Matrix (O ⊕ C) (O ⊕ C) ℝ) (hrow : ∀ i, ∑ j, Q0 i j = 0) (kon : ℝ)
    (koff : O → ℝ) (i : O ⊕ (C ⊕ Unit)) : ∑ j, blockerQ Q0 kon koff i j = 0 := by
  rcases i with o | c | u
  · have h := hrow (Sum.inl o)
    rw [Fintype.sum_sum_type] at h
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [blockerQ, of_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, Finset.univ_unique, Finset.sum_singleton]
    linarith
  · have h := hrow (Sum.inr c)
    rw [Fintype.sum_sum_type] at h
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [blockerQ, of_apply, Finset.univ_unique, Finset.sum_singleton]
    linarith
  · rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [blockerQ, of_apply, Finset.sum_const_zero, Finset.univ_unique, Finset.sum_singleton]
    ring

/-! ## The reversible stationary vector `(π⁰ on apo, k_on/c on B)` -/

/-- Unnormalized stationary vector of the reversible blocker. -/
def bvec (X0 : ReversibleCTMC O C) (kon c : ℝ) : O ⊕ (C ⊕ Unit) → ℝ
  | Sum.inl o => X0.pi (Sum.inl o)
  | Sum.inr (Sum.inl c') => X0.pi (Sum.inr c')
  | Sum.inr (Sum.inr _) => kon / c

theorem bvec_pos (X0 : ReversibleCTMC O C) (kon c : ℝ) (hkon : 0 < kon) (hc : 0 < c)
    (i : O ⊕ (C ⊕ Unit)) : 0 < bvec X0 kon c i := by
  rcases i with o | c' | u
  · exact X0.pi_pos _
  · exact X0.pi_pos _
  · exact div_pos hkon hc

theorem bvec_sum (X0 : ReversibleCTMC O C) (kon c : ℝ) : ∑ i, bvec X0 kon c i = 1 + kon / c := by
  have h := X0.pi_sum_one
  rw [Fintype.sum_sum_type] at h
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [bvec, Finset.univ_unique, Finset.sum_singleton]
  linarith

theorem bvec_db (X0 : ReversibleCTMC O C) (kon c : ℝ) (hc : c ≠ 0) (i j : O ⊕ (C ⊕ Unit)) :
    bvec X0 kon c i * blockerQ X0.Q kon (fun o => c * X0.pi (Sum.inl o)) i j =
      bvec X0 kon c j * blockerQ X0.Q kon (fun o => c * X0.pi (Sum.inl o)) j i := by
  rcases i with o | c' | u <;> rcases j with o' | c'' | u'
  · simp only [bvec, blockerQ, of_apply]
    by_cases h : o = o'
    · subst h
      rfl
    · rw [if_neg h, if_neg (Ne.symm h), sub_zero, sub_zero]
      exact X0.detailedBalance _ _
  · exact X0.detailedBalance _ _
  · simp only [bvec, blockerQ, of_apply]
    rw [div_mul_eq_mul_div, eq_div_iff hc]
    ring
  · exact X0.detailedBalance _ _
  · exact X0.detailedBalance _ _
  · simp only [bvec, blockerQ, of_apply, mul_zero]
  · simp only [bvec, blockerQ, of_apply]
    rw [div_mul_eq_mul_div, div_eq_iff hc]
    ring
  · simp only [bvec, blockerQ, of_apply, mul_zero]
  · rfl

theorem one_add_pos {kon c : ℝ} (hkon : 0 < kon) (hc : 0 < c) : 0 < 1 + kon / c := by
  have := div_pos hkon hc
  linarith

/-- The reversible blocker as a reversible CTMC on `O ⊕ (C ⊕ Unit)`. -/
def blockerCTMC [Nonempty O] (X0 : ReversibleCTMC O C) (kon c : ℝ) (hkon : 0 < kon)
    (hc : 0 < c) : ReversibleCTMC O (C ⊕ Unit) where
  Q := blockerQ X0.Q kon (fun o => c * X0.pi (Sum.inl o))
  pi := fun i => bvec X0 kon c i / (1 + kon / c)
  offDiag_nonneg := blockerQ_offDiag X0 kon hkon.le _ (fun _ => (mul_pos hc (X0.pi_pos _)).le)
  rowSum_zero := blockerQ_rowSum X0.Q X0.rowSum_zero kon _
  pi_pos := fun i => div_pos (bvec_pos X0 kon c hkon hc i) (one_add_pos hkon hc)
  pi_sum_one := by rw [← Finset.sum_div, bvec_sum, div_self (one_add_pos hkon hc).ne']
  detailedBalance := fun i j => by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, bvec_db X0 kon c hc.ne' i j]
  irreducible := blocker_irreducible X0 kon hkon _ (fun _ => mul_pos hc (X0.pi_pos _))

/-! ## Uniqueness of a detailed-balance vector -/

/-- If `p` satisfies detailed balance for an irreducible reversible `Q`, then `p ∝ π`. -/
theorem db_unique (X0 : ReversibleCTMC O C) (p : O ⊕ C → ℝ)
    (hdb : ∀ i j, i ≠ j → p i * X0.Q i j = p j * X0.Q j i) (z j : O ⊕ C) :
    p j * X0.pi z = p z * X0.pi j := by
  induction X0.irreducible z j with
  | refl => ring
  | @tail b k _ hedge ih =>
    by_cases hbk : b = k
    · subst hbk
      exact ih
    · have he : (p b * X0.pi k - p k * X0.pi b) * X0.Q b k = 0 := by
        linear_combination X0.pi k * hdb b k hbk - p k * X0.detailedBalance b k
      have he' := (mul_eq_zero.mp he).resolve_right hedge.ne'
      have hf : X0.pi b * (p k * X0.pi z - p z * X0.pi k) = 0 := by
        linear_combination X0.pi k * ih - X0.pi z * he'
      exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left (X0.pi_pos b).ne')

/-- Reversibility forces `koff ∝ π_O^apo`. -/
theorem koff_prop [Nonempty O] (X0 : ReversibleCTMC O C) (kon : ℝ) (hkon : 0 < kon)
    (koff : O → ℝ) (p : O ⊕ (C ⊕ Unit) → ℝ) (hp : ∀ i, 0 < p i)
    (hdb : ∀ i j, p i * blockerQ X0.Q kon koff i j = p j * blockerQ X0.Q kon koff j i) :
    ∃ c : ℝ, 0 < c ∧ ∀ o, koff o = c * X0.pi (Sum.inl o) := by
  let o0 := Classical.arbitrary O
  have hdb' : ∀ i j, i ≠ j → p (emb i) * X0.Q i j = p (emb j) * X0.Q j i := by
    intro i j h
    have := hdb (emb i) (emb j)
    rwa [blockerQ_emb _ _ _ _ _ h, blockerQ_emb _ _ _ _ _ (Ne.symm h)] at this
  have hu : ∀ o, p (Sum.inl o) * X0.pi (Sum.inl o0) = p (Sum.inl o0) * X0.pi (Sum.inl o) :=
    fun o => db_unique X0 (fun i => p (emb i)) hdb' (Sum.inl o0) (Sum.inl o)
  have hB : ∀ o, p (Sum.inl o) * kon = p (Sum.inr (Sum.inr ())) * koff o := by
    intro o
    have := hdb (Sum.inl o) (Sum.inr (Sum.inr ()))
    simpa only [blockerQ, of_apply] using this
  have hden : 0 < X0.pi (Sum.inl o0) * p (Sum.inr (Sum.inr ())) := mul_pos (X0.pi_pos _) (hp _)
  refine ⟨p (Sum.inl o0) * kon / (X0.pi (Sum.inl o0) * p (Sum.inr (Sum.inr ()))),
    div_pos (mul_pos (hp _) hkon) hden, fun o => ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff hden.ne']
  linear_combination (-X0.pi (Sum.inl o0)) * hB o + kon * hu o

/-- Any reversible chain with the blocker generator has stationary vector `ρ · bvec`,
`ρ (1 + k_on/c) = 1`. -/
theorem blocker_pi [Nonempty O] (X0 : ReversibleCTMC O C) (kon c : ℝ) (hc : 0 < c)
    (XL : ReversibleCTMC O (C ⊕ Unit))
    (hQ : XL.Q = blockerQ X0.Q kon (fun o => c * X0.pi (Sum.inl o))) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ * (1 + kon / c) = 1 ∧ ∀ i, XL.pi i = ρ * bvec X0 kon c i := by
  let o0 := Classical.arbitrary O
  have hdb : ∀ i j, XL.pi i * blockerQ X0.Q kon (fun o => c * X0.pi (Sum.inl o)) i j =
      XL.pi j * blockerQ X0.Q kon (fun o => c * X0.pi (Sum.inl o)) j i := by
    intro i j
    rw [← hQ]
    exact XL.detailedBalance i j
  have hdb' : ∀ i j, i ≠ j → XL.pi (emb i) * X0.Q i j = XL.pi (emb j) * X0.Q j i := by
    intro i j h
    have := hdb (emb i) (emb j)
    rwa [blockerQ_emb _ _ _ _ _ h, blockerQ_emb _ _ _ _ _ (Ne.symm h)] at this
  have hu : ∀ j, XL.pi (emb j) * X0.pi (Sum.inl o0) = XL.pi (Sum.inl o0) * X0.pi j :=
    fun j => db_unique X0 (fun i => XL.pi (emb i)) hdb' (Sum.inl o0) j
  have hz := X0.pi_pos (Sum.inl o0)
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = XL.pi (Sum.inl o0) / X0.pi (Sum.inl o0) := ⟨_, rfl⟩
  have hρpos : 0 < ρ := by
    rw [hρ]
    exact div_pos (XL.pi_pos _) hz
  have hall : ∀ i, XL.pi i = ρ * bvec X0 kon c i := by
    intro i
    rcases i with o | c' | u
    · rw [hρ, div_mul_eq_mul_div, eq_div_iff hz.ne']
      exact hu (Sum.inl o)
    · rw [hρ, div_mul_eq_mul_div, eq_div_iff hz.ne']
      exact hu (Sum.inr c')
    · have hB := hdb (Sum.inl o0) (Sum.inr (Sum.inr u))
      simp only [blockerQ, of_apply] at hB
      rw [hρ]
      simp only [bvec]
      rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hz.ne' hc.ne')]
      linear_combination -hB
  have hs := XL.pi_sum_one
  rw [Finset.sum_congr rfl fun i _ => hall i, ← Finset.mul_sum, bvec_sum] at hs
  exact ⟨ρ, hρpos, hs, hall⟩

/-! ## Consequences of the forced stationary vector -/

theorem SOO_shift (X0 : ReversibleCTMC O C) (kon c : ℝ) (XL : ReversibleCTMC O (C ⊕ Unit))
    (hQ : XL.Q = blockerQ X0.Q kon (fun o => c * X0.pi (Sum.inl o))) (ρ : ℝ) (hρ : 0 < ρ)
    (hpi : ∀ i, XL.pi i = ρ * bvec X0 kon c i) :
    XL.SOO = X0.SOO - kon • (1 : Matrix O O ℝ) := by
  ext o o'
  have ha : 0 < Real.sqrt (X0.pi (Sum.inl o)) := Real.sqrt_pos.2 (X0.pi_pos _)
  have hb : 0 < Real.sqrt (X0.pi (Sum.inl o')) := Real.sqrt_pos.2 (X0.pi_pos _)
  have hr : 0 < Real.sqrt ρ := Real.sqrt_pos.2 hρ
  simp only [ReversibleCTMC.SOO, ReversibleCTMC.S, ReversibleCTMC.sqrtPi, toBlocks₁₁, of_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hQ, hpi, bvec, blockerQ,
    Real.sqrt_mul hρ.le]
  split_ifs with h
  · subst h
    field_simp
  · rw [sub_zero, mul_zero, sub_zero, mul_assoc, mul_div_mul_left _ _ hr.ne']

theorem J_blocker (X0 : ReversibleCTMC O C) (kon c : ℝ) (XL : ReversibleCTMC O (C ⊕ Unit))
    (hQ : XL.Q = blockerQ X0.Q kon (fun o => c * X0.pi (Sum.inl o))) (ρ : ℝ)
    (hpi : ∀ i, XL.pi i = ρ * bvec X0 kon c i) :
    XL.J = ρ * (X0.J + kon * X0.piOtot) := by
  have hrow : ∀ o, ∑ c' : C ⊕ Unit, XL.pi (Sum.inl o) * XL.Q (Sum.inl o) (Sum.inr c') =
      ρ * ∑ c', X0.pi (Sum.inl o) * X0.Q (Sum.inl o) (Sum.inr c') +
        ρ * kon * X0.pi (Sum.inl o) := by
    intro o
    rw [Fintype.sum_sum_type, Finset.mul_sum]
    simp only [hQ, hpi, bvec, blockerQ, of_apply, Finset.univ_unique, Finset.sum_singleton]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => by ring
    · ring
  unfold ReversibleCTMC.J ReversibleCTMC.piOtot
  rw [Finset.sum_congr rfl fun o _ => hrow o, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum]
  ring

theorem piOtot_blocker (X0 : ReversibleCTMC O C) (kon c : ℝ) (XL : ReversibleCTMC O (C ⊕ Unit))
    (ρ : ℝ) (hpi : ∀ i, XL.pi i = ρ * bvec X0 kon c i) :
    XL.piOtot = ρ * X0.piOtot := by
  simp only [ReversibleCTMC.piOtot, hpi, bvec, Finset.mul_sum]

theorem aO_blocker (X0 : ReversibleCTMC O C) (kon c : ℝ) (XL : ReversibleCTMC O (C ⊕ Unit))
    (ρ : ℝ) (hρ : 0 < ρ) (hpi : ∀ i, XL.pi i = ρ * bvec X0 kon c i) :
    XL.aO = Real.sqrt ρ • X0.aO := by
  ext o
  simp only [ReversibleCTMC.aO, ReversibleCTMC.sqrtPi, hpi, bvec, Pi.smul_apply, smul_eq_mul,
    Real.sqrt_mul hρ.le]

theorem QOC_blocker (X0 : ReversibleCTMC O C) (kon : ℝ) (koff : O → ℝ)
    (XL : ReversibleCTMC O (C ⊕ Unit)) (hQ : XL.Q = blockerQ X0.Q kon koff) :
    XL.QOC = Matrix.fromCols X0.QOC (fun _ _ => kon) := by
  ext o j
  rcases j with c' | u
  · simp [ReversibleCTMC.QOC, toBlocks₁₂, hQ, blockerQ, Matrix.fromCols]
  · simp [ReversibleCTMC.QOC, toBlocks₁₂, hQ, blockerQ, Matrix.fromCols]

/-! ## Spectra and ranks -/

theorem spectrum_neg {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (hA : (-A).PosDef) {μ : ℝ} (hμ : μ ∈ spectrum ℝ A) : μ < 0 := by
  by_contra hneg
  have h : 0 ≤ μ := not_lt.mp hneg
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hμ
  apply hμ
  have he : μ • (1 : Matrix n n ℝ) - A = -A + μ • 1 := by abel
  rw [he]
  exact (hA.add_posSemidef (PosSemidef.one.smul h)).isUnit

theorem spectrum_shift {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℝ) (kon : ℝ)
    (h : B = A - kon • (1 : Matrix n n ℝ)) (μ : ℝ) :
    μ ∈ spectrum ℝ B ↔ μ + kon ∈ spectrum ℝ A := by
  rw [h, spectrum.mem_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one]
  have he : μ • (1 : Matrix n n ℝ) - (A - kon • 1) = (μ + kon) • 1 - A := by
    rw [add_smul]
    abel
  rw [he]

theorem rank_add_le' {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem rank_fromCols_le {m n k : Type*} [Fintype m] [Fintype n] [Fintype k] [DecidableEq n]
    [DecidableEq k] (A : Matrix m n ℝ) (B : Matrix m k ℝ) :
    (Matrix.fromCols A B).rank ≤ A.rank + B.rank := by
  have hsplit : Matrix.fromCols A B =
      A * Matrix.fromCols (1 : Matrix n n ℝ) 0 + B * Matrix.fromCols (0 : Matrix k n ℝ) 1 := by
    ext i j
    rcases j with j | j <;> simp [Matrix.mul_fromCols]
  rw [hsplit]
  exact (rank_add_le' _ _).trans (add_le_add (rank_mul_le_left _ _) (rank_mul_le_left _ _))

/-! ## Vanishing covariance when `u_O ∥ Π_O^{1/2} 𝟙_O` -/

theorem cov_zero_of_parallel [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) (κ : ℝ)
    (hκ : X.uO = κ • X.aO) {m : ℕ} (s : Fin m → ℝ) : X.covOO (X.VO s) = 0 := by
  have hsymm : X.SOOᵀ = X.SOO := by
    ext o o'
    exact congrFun (congrFun X.S_symmetric (Sum.inl o)) (Sum.inl o')
  have h2 : X.SOO *ᵥ X.aO = -(κ • X.aO) := by rw [← hκ, X.uO_eq, neg_neg]
  have hvec : ∀ a, X.aO ᵥ* (s a • (1 : Matrix O O ℝ) - X.SOO) = (s a + κ) • X.aO := by
    intro a
    rw [vecMul_sub, vecMul_smul, vecMul_one, ← mulVec_transpose, hsymm, h2, sub_neg_eq_add,
      add_smul]
  have hrow : ∀ a, ∃ b : ℝ, X.VO s a = b • X.aO := by
    intro a
    have hV : X.VO s a = X.uO ᵥ* (s a • (1 : Matrix O O ℝ) - X.SOO)⁻¹ := rfl
    by_cases hM : IsUnit (s a • (1 : Matrix O O ℝ) - X.SOO).det
    · have hkey : (s a + κ) • (X.aO ᵥ* (s a • (1 : Matrix O O ℝ) - X.SOO)⁻¹) = X.aO := by
        rw [← smul_vecMul, ← hvec a, vecMul_vecMul, mul_nonsing_inv _ hM, vecMul_one]
      have hz : s a + κ ≠ 0 := by
        intro hz
        rw [hz, zero_smul] at hkey
        exact X.aO_ne hkey.symm
      have hv : X.aO ᵥ* (s a • (1 : Matrix O O ℝ) - X.SOO)⁻¹ = (s a + κ)⁻¹ • X.aO := by
        calc _ = (s a + κ)⁻¹ • ((s a + κ) • (X.aO ᵥ* (s a • (1 : Matrix O O ℝ) - X.SOO)⁻¹)) := by
              rw [smul_smul, inv_mul_cancel₀ hz, one_smul]
          _ = _ := by rw [hkey]
      exact ⟨κ * (s a + κ)⁻¹, by rw [hV, hκ, smul_vecMul, hv, smul_smul]⟩
    · exact ⟨0, by rw [hV, nonsing_inv_apply_not_isUnit _ hM, vecMul_zero, zero_smul]⟩
  choose β hβ using hrow
  have hV : X.VO s = vecMulVec β X.aO := by
    ext a o
    rw [hβ a, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  obtain ⟨he, -, -⟩ := X.covariance_bounds (X.VO s)
  have hKc : (X.KOO - X.J⁻¹ • vecMulVec (X.KOO *ᵥ X.aO) (X.KOO *ᵥ X.aO)) *ᵥ X.aO = 0 := by
    rw [sub_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, X.KOO_flux, dotProduct_comm,
      ← X.J_eq, smul_smul, inv_mul_cancel₀ X.J_pos.ne', one_smul, sub_self]
  rw [he, hV, transpose_vecMulVec, mul_vecMulVec, ← mulVec_mulVec, hKc, mulVec_zero,
    zero_vecMulVec, smul_zero]

/-! ## The explicit rank-raising example -/

/-- Apo generator: open states `0, 1`, one closed state; exit rates `1` and `2`. -/
def raiseQ0 : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks !![-1, 0; 0, -2] !![1; 2] !![1, 2] !![-3]

/-- The apo chain of the example (symmetric generator, uniform `π = 1/3`). -/
def raiseX0 : ReversibleCTMC (Fin 2) (Fin 1) where
  Q := raiseQ0
  pi := fun _ => 1 / 3
  offDiag_nonneg := by
    intro i j hij
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp_all [raiseQ0]
  rowSum_zero := by
    intro i
    rcases i with i | i <;> fin_cases i <;>
      simp [raiseQ0, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one] <;> norm_num
  pi_pos := fun _ => by norm_num
  pi_sum_one := by
    simp <;> norm_num
  detailedBalance := by
    intro i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [raiseQ0]
  irreducible := by
    have hub : ∀ i : Fin 2 ⊕ Fin 1,
        Relation.ReflTransGen (fun a b => 0 < raiseQ0 a b) i (Sum.inr 0) ∧
        Relation.ReflTransGen (fun a b => 0 < raiseQ0 a b) (Sum.inr 0) i := by
      intro i
      rcases i with i | i <;> fin_cases i
      · exact ⟨.single (by norm_num [raiseQ0]), .single (by norm_num [raiseQ0])⟩
      · exact ⟨.single (by norm_num [raiseQ0]), .single (by norm_num [raiseQ0])⟩
      · exact ⟨.refl, .refl⟩
    intro i j
    exact (hub i).1.trans (hub j).2

theorem raiseX0_rank : raiseX0.gatewayRank = 1 := by
  unfold ReversibleCTMC.gatewayRank
  have hm : (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ) * raiseX0.QOC = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [ReversibleCTMC.QOC, toBlocks₁₂, raiseX0, raiseQ0, Matrix.mul_apply, Fin.sum_univ_two]
  have h1 := rank_mul_le_right (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ) raiseX0.QOC
  rw [hm, rank_one, Fintype.card_fin] at h1
  exact le_antisymm ((rank_le_card_width _).trans (by simp)) h1

theorem raiseXL_rank (XL : ReversibleCTMC (Fin 2) (Fin 1 ⊕ Unit))
    (hQ : XL.Q = blockerQ raiseX0.Q 1 (fun o => 3 * raiseX0.pi (Sum.inl o))) :
    XL.gatewayRank = 2 := by
  unfold ReversibleCTMC.gatewayRank
  rw [QOC_blocker raiseX0 1 _ XL hQ]
  let A : Matrix (Fin 2) (Fin 1 ⊕ Unit) ℝ :=
    Matrix.fromCols raiseX0.QOC (fun _ _ => (1 : ℝ) : Matrix (Fin 2) Unit ℝ)
  let B : Matrix (Fin 1 ⊕ Unit) (Fin 2) ℝ :=
    Matrix.of fun r j => Sum.elim (fun _ : Fin 1 => ![-1, 1] j) (fun _ : Unit => ![2, -1] j) r
  have hm : A * B = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, B, ReversibleCTMC.QOC, toBlocks₁₂, raiseX0, raiseQ0, Matrix.mul_apply,
        Fintype.sum_sum_type, Matrix.fromCols] <;> norm_num
  have h2 := rank_mul_le_left A B
  rw [hm, rank_one, Fintype.card_fin] at h2
  exact le_antisymm ((rank_le_card_width _).trans (by simp)) h2

end
end GatingSDP.Blocker

/-! ## The target rows -/

open Matrix
namespace GatingSDP.ReversibleCTMC
noncomputable section

variable {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C]

public theorem thm_2_9_1_proof [Nonempty O] (X0 : ReversibleCTMC O C) (kon : ℝ) (hkon : 0 < kon)
    (koff : O → ℝ) :
    (∃ p : O ⊕ (C ⊕ Unit) → ℝ, (∀ i, 0 < p i) ∧
      ∀ i j, p i * blockerQ X0.Q kon koff i j = p j * blockerQ X0.Q kon koff j i) ↔
    ∃ c : ℝ, 0 < c ∧ ∀ o, koff o = c * X0.pi (Sum.inl o) := by
  constructor
  · rintro ⟨p, hp, hdb⟩
    exact Blocker.koff_prop X0 kon hkon koff p hp hdb
  · rintro ⟨c, hc, hk⟩
    obtain rfl : koff = fun o => c * X0.pi (Sum.inl o) := funext hk
    exact ⟨Blocker.bvec X0 kon c, Blocker.bvec_pos X0 kon c hkon hc,
      Blocker.bvec_db X0 kon c hc.ne'⟩

public theorem thm_2_9_2_proof [Nonempty O] [Nonempty C] (X0 : ReversibleCTMC O C) (kon c : ℝ)
    (hkon : 0 < kon)
    (hc : 0 < c) (XL : ReversibleCTMC O (C ⊕ Unit))
    (hQ : XL.Q = blockerQ X0.Q kon (fun o => c * X0.pi (Sum.inl o))) :
    XL.SOO = X0.SOO - kon • (1 : Matrix O O ℝ) ∧
    (∀ μ : ℝ, μ ∈ spectrum ℝ XL.SOO ↔ μ + kon ∈ spectrum ℝ X0.SOO) ∧
    (∃ lam w : O → ℝ, (∀ a, 0 < lam a) ∧ (∀ a, 0 ≤ w a) ∧
      ∀ t : ℝ, Real.exp (kon * t) * XL.fO t = ∑ a, w a * Real.exp (-lam a * t)) ∧
    XL.J = (X0.J + kon * X0.piOtot) / (1 + kon / c) ∧
    XL.piOtot / XL.J = 1 / ((X0.piOtot / X0.J)⁻¹ + kon) ∧
    XL.piOtot / XL.J < X0.piOtot / X0.J := by
  obtain ⟨ρ, hρ, hρ1, hpi⟩ := Blocker.blocker_pi X0 kon c hc XL hQ
  have hSOO := Blocker.SOO_shift X0 kon c XL hQ ρ hρ hpi
  have hspec := Blocker.spectrum_shift X0.SOO XL.SOO kon hSOO
  have hJ0 := X0.J_pos
  have hP0 : 0 < X0.piOtot := Finset.sum_pos (fun o _ => X0.pi_pos _) Finset.univ_nonempty
  have hJL := Blocker.J_blocker X0 kon c XL hQ ρ hpi
  have hPL := Blocker.piOtot_blocker X0 kon c XL ρ hpi
  have hd := Blocker.one_add_pos hkon hc
  have hden : 0 < X0.J + kon * X0.piOtot := add_pos hJ0 (mul_pos hkon hP0)
  have hratio : XL.piOtot / XL.J = X0.piOtot / (X0.J + kon * X0.piOtot) := by
    rw [hPL, hJL, mul_div_mul_left _ _ hρ.ne']
  refine ⟨hSOO, hspec, ?_, ?_, ?_, ?_⟩
  · obtain ⟨lam, w, hl, hsp, hw, -, hf⟩ := XL.thm_2_2_1_open_proof
    refine ⟨fun a => lam a - kon, w, fun a => ?_, hw, fun t => ?_⟩
    · dsimp only
      have h1 := (hspec (-lam a)).mp (hsp a)
      have h2 := Blocker.spectrum_neg X0.SOO X0.open_pd h1
      linarith
    · dsimp only
      rw [hf t, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring
  · rw [hJL, eq_div_iff hd.ne']
    linear_combination (X0.J + kon * X0.piOtot) * hρ1
  · rw [hratio, inv_div, div_add' _ _ _ hP0.ne', one_div_div]
  · rw [hratio, div_lt_div_iff₀ hden hJ0]
    nlinarith [mul_pos (mul_pos hP0 hkon) hP0]

public theorem thm_2_9_3_proof [Nonempty O] [Nonempty C] (X0 : ReversibleCTMC O C) (kon c : ℝ)
    (hkon : 0 < kon)
    (hc : 0 < c) (XL : ReversibleCTMC O (C ⊕ Unit))
    (hQ : XL.Q = blockerQ X0.Q kon (fun o => c * X0.pi (Sum.inl o))) :
    XL.QOC = Matrix.fromCols X0.QOC (fun _ _ => kon) ∧
    XL.gatewayRank ≤ X0.gatewayRank + 1 ∧
    ((Fintype.card O = 1 ∨ ∃ κ : ℝ, X0.uO = κ • X0.aO) →
      ∀ (m : ℕ) (s : Fin m → ℝ), (∀ a, 0 ≤ s a) → XL.covOO (XL.VO s) = 0) := by
  have hQOC := Blocker.QOC_blocker X0 kon _ XL hQ
  refine ⟨hQOC, ?_, ?_⟩
  · unfold gatewayRank
    rw [hQOC]
    exact (Blocker.rank_fromCols_le _ _).trans
      (Nat.add_le_add_left ((rank_le_card_width _).trans (by simp)) _)
  · intro hcase m s _
    have hpar : ∃ κ' : ℝ, XL.uO = κ' • XL.aO := by
      rcases hcase with h1 | ⟨κ, hκ⟩
      · obtain ⟨o0, ho0⟩ := Fintype.card_eq_one_iff.mp h1
        have hne : XL.aO o0 ≠ 0 := (XL.sqrt_pos (Sum.inl o0)).ne'
        refine ⟨XL.uO o0 / XL.aO o0, ?_⟩
        ext o
        rw [ho0 o, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hne]
      · obtain ⟨ρ, hρ, -, hpi⟩ := Blocker.blocker_pi X0 kon c hc XL hQ
        have hSOO := Blocker.SOO_shift X0 kon c XL hQ ρ hρ hpi
        have haO := Blocker.aO_blocker X0 kon c XL ρ hρ hpi
        refine ⟨κ + kon, ?_⟩
        have h0 : X0.SOO *ᵥ X0.aO = -(κ • X0.aO) := by rw [← hκ, X0.uO_eq, neg_neg]
        rw [XL.uO_eq, hSOO, haO, sub_mulVec, smul_mulVec, one_mulVec, mulVec_smul, h0]
        ext o
        simp only [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
    obtain ⟨κ', hκ'⟩ := hpar
    exact Blocker.cov_zero_of_parallel XL κ' hκ' s

end
end GatingSDP.ReversibleCTMC

namespace GatingSDP

public theorem thm_2_9_3_raise_proof :
    ∃ (X0 : ReversibleCTMC (Fin 2) (Fin 1)) (XL : ReversibleCTMC (Fin 2) (Fin 1 ⊕ Unit))
      (kon c : ℝ), 0 < kon ∧ 0 < c ∧
      XL.Q = blockerQ X0.Q kon (fun o => c * X0.pi (Sum.inl o)) ∧
      X0.gatewayRank = 1 ∧ XL.gatewayRank = 2 :=
  ⟨Blocker.raiseX0, Blocker.blockerCTMC Blocker.raiseX0 1 3 one_pos (by norm_num), 1, 3, one_pos,
    by norm_num, rfl, Blocker.raiseX0_rank, Blocker.raiseXL_rank _ rfl⟩

end GatingSDP
