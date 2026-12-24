-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Defs.Formulas
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! # Reversibility, the Dirichlet form and the two killed blocks -/

open Matrix
namespace GatingSDP.ReversibleCTMC
noncomputable section

variable {O C : Type*} [Fintype O] [Fintype C] (X : ReversibleCTMC O C)

public theorem sqrt_pos (i : O ⊕ C) : 0 < X.sqrtPi i := Real.sqrt_pos.2 (X.pi_pos i)
public theorem sqrt_sq (i : O ⊕ C) : X.sqrtPi i ^ 2 = X.pi i :=
  Real.sq_sqrt (X.pi_pos i).le

public theorem weighted_S (i j : O ⊕ C) :
    X.sqrtPi i * X.S i j * X.sqrtPi j = X.pi i * X.Q i j := by
  rw [S, of_apply, ← X.sqrt_sq]
  have hj := (X.sqrt_pos j).ne'
  field_simp

public theorem S_symmetric : X.Sᵀ = X.S := by
  ext i j
  rw [transpose_apply]
  apply mul_left_cancel₀ (X.sqrt_pos i).ne'
  apply mul_right_cancel₀ (X.sqrt_pos j).ne'
  rw [X.weighted_S i j, X.detailedBalance]
  exact (show X.sqrtPi i * X.S j i * X.sqrtPi j = X.sqrtPi j * X.S j i * X.sqrtPi i by ring).trans
    (X.weighted_S j i)

public theorem S_stationary : X.S *ᵥ X.sqrtPi = 0 := by
  ext i
  rw [mulVec, dotProduct, Pi.zero_apply]
  simp only [S, of_apply, div_mul_cancel₀ _ (X.sqrt_pos _).ne',
    ← Finset.mul_sum, X.rowSum_zero, mul_zero]

private theorem form_identity (v : O ⊕ C → ℝ) :
    (∑ i, ∑ j, X.pi i * X.Q i j * (v i / X.sqrtPi i - v j / X.sqrtPi j) ^ 2)
      = 2 * (v ⬝ᵥ ((-X.S) *ᵥ v)) := by
  let f (i j : O ⊕ C) := X.pi i * X.Q i j * (v i / X.sqrtPi i) ^ 2
  have hz : (∑ i, ∑ j, f i j) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp only [f, ← Finset.sum_mul, ← Finset.mul_sum, X.rowSum_zero, mul_zero, zero_mul]
  have hs (i j : O ⊕ C) :
      X.pi i * X.Q i j * (v i / X.sqrtPi i - v j / X.sqrtPi j) ^ 2 =
      f i j + f j i + 2 * (v i * ((-X.S) i j * v j)) := by
    dsimp only [f]
    rw [← X.detailedBalance i j, ← X.weighted_S, neg_apply]
    have hi := (X.sqrt_pos i).ne'
    have hj := (X.sqrt_pos j).ne'
    field_simp
    ring
  have hz' : (∑ i, ∑ j, f j i) = 0 := (Finset.sum_comm).trans hz
  simp_rw [hs, Finset.sum_add_distrib]
  rw [hz, hz', zero_add, zero_add]
  simp only [dotProduct, mulVec, Finset.mul_sum]

private theorem form_nonneg (v : O ⊕ C → ℝ) (i j : O ⊕ C) :
    0 ≤ X.pi i * X.Q i j * (v i / X.sqrtPi i - v j / X.sqrtPi j) ^ 2 := by
  by_cases h : i = j
  · simp [h]
  exact mul_nonneg (mul_nonneg (X.pi_pos i).le (X.offDiag_nonneg i j h)) (sq_nonneg _)

public theorem generator_psd : (-X.S).PosSemidef := by
  apply posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_neg, X.S_symmetric]
  · intro v
    rw [star_trivial]
    have h := X.form_identity v
    exact nonneg_of_mul_nonneg_right
      (h ▸ (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => X.form_nonneg v i j))
      (by norm_num : (0 : ℝ) < 2)

/-- If one coordinate vanishes, zero energy forces all coordinates to vanish. -/
public theorem zero_of_grounded (v : O ⊕ C → ℝ) (z : O ⊕ C) (hz : v z = 0)
    (he : v ⬝ᵥ ((-X.S) *ᵥ v) = 0) : v = 0 := by
  have h := X.form_identity v
  rw [he, mul_zero, Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg fun j _ => X.form_nonneg v i j)] at h
  have propagation (i j : O ⊕ C) (hij : 0 < X.Q i j) (hi : v i = 0) : v j = 0 := by
    have ht := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => X.form_nonneg v i j)).mp
      (h i (Finset.mem_univ _)) j (Finset.mem_univ _)
    have hsq := (mul_eq_zero.mp ht).resolve_left (mul_pos (X.pi_pos i) hij).ne'
    have heq := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    rw [hi, zero_div] at heq
    exact (div_eq_zero_iff.mp heq.symm).resolve_right (X.sqrt_pos j).ne'
  ext j
  change v j = 0
  induction X.irreducible z j with
  | refl => exact hz
  | tail _ hedge ih => exact propagation _ _ hedge ih

public theorem open_pd [Nonempty C] : (-X.SOO).PosDef := by
  apply posDef_iff_dotProduct_mulVec.mpr
  refine ⟨X.generator_psd.isHermitian.submatrix Sum.inl, ?_⟩
  intro v hv
  let w : O ⊕ C → ℝ := Sum.elim v 0
  have he : w ⬝ᵥ ((-X.S) *ᵥ w) = v ⬝ᵥ ((-X.SOO) *ᵥ v) := by
    simp [w, dotProduct, mulVec, Fintype.sum_sum_type, SOO, Matrix.toBlocks₁₁]
  have hn := X.generator_psd.dotProduct_mulVec_nonneg w
  rw [star_trivial, he] at hn
  rw [star_trivial]
  refine lt_of_le_of_ne' hn fun hz => hv ?_
  have hw := X.zero_of_grounded w (Sum.inr (Classical.arbitrary C)) rfl (he.trans hz)
  exact funext fun i => congrFun hw (Sum.inl i)

public theorem closed_pd [Nonempty O] : (-X.SCC).PosDef := by
  apply posDef_iff_dotProduct_mulVec.mpr
  refine ⟨X.generator_psd.isHermitian.submatrix Sum.inr, ?_⟩
  intro v hv
  let w : O ⊕ C → ℝ := Sum.elim 0 v
  have he : w ⬝ᵥ ((-X.S) *ᵥ w) = v ⬝ᵥ ((-X.SCC) *ᵥ v) := by
    simp [w, dotProduct, mulVec, Fintype.sum_sum_type, SCC, Matrix.toBlocks₂₂]
  have hn := X.generator_psd.dotProduct_mulVec_nonneg w
  rw [star_trivial, he] at hn
  rw [star_trivial]
  refine lt_of_le_of_ne' hn fun hz => hv ?_
  have hw := X.zero_of_grounded w (Sum.inl (Classical.arbitrary O)) rfl (he.trans hz)
  exact funext fun i => congrFun hw (Sum.inr i)

end
end GatingSDP.ReversibleCTMC
