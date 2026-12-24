-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Tactic.Ring

/-! # Discrete dwell distributions from a strict positive contraction -/

open Matrix Unitary
namespace GatingSDP
noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

public theorem diagonal_contraction (M : Matrix n n ℝ)
    (hM : M.PosDef) (hI : (1 - M).PosDef) :
    ∃ (U : Matrix n n ℝ) (r : n → ℝ),
      Uᵀ * U = 1 ∧ M = U * diagonal r * Uᵀ ∧ (∀ i, 0 < r i ∧ r i < 1) := by
  let u := hM.1.eigenvectorUnitary
  let r := hM.1.eigenvalues
  have hdiag : M = conjStarAlgAut ℝ _ u (diagonal r) := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using hM.1.spectral_theorem
  refine ⟨u.val, r, ?_, ?_, ?_⟩
  · simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      coe_star_mul_self u
  · simpa only [conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hdiag
  · have hd : (diagonal (fun i => 1 - r i)).PosDef := by
      rw [hdiag, ← map_one (conjStarAlgAut ℝ _ u), ← map_sub,
        ← diagonal_one, diagonal_sub] at hI
      simpa only [conjStarAlgAut_apply, isUnit_coe.posDef_star_right_conjugate_iff] using hI
    exact fun i => ⟨hM.eigenvalues_pos i, sub_pos.mp (posDef_diagonal_iff.mp hd i)⟩

public theorem quad_power (M U : Matrix n n ℝ) (r v : n → ℝ)
    (hu : Uᵀ * U = 1) (hm : M = U * diagonal r * Uᵀ) (k : ℕ) :
    v ⬝ᵥ ((M ^ k) *ᵥ v) = ∑ i, (Uᵀ *ᵥ v) i ^ 2 * r i ^ k := by
  have hleft : U * Uᵀ = 1 := mul_eq_one_comm.mp hu
  have hpow : M ^ k = U * diagonal (r ^ k) * Uᵀ := by
    rw [← diagonal_pow]
    induction k with
    | zero => rw [pow_zero, pow_zero, Matrix.mul_one, hleft]
    | succ k ih =>
      rw [pow_succ, ih, hm, pow_succ]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ Uᵀ U, hu,
        Matrix.mul_one, Matrix.mul_assoc U]
  rw [hpow, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  simp only [dotProduct, mulVec_diagonal, Pi.pow_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The boundary flux fixes the normalization of the geometric mixture. -/
public theorem dwell_mixture (M : Matrix n n ℝ) (a u : n → ℝ) (J : ℝ)
    (hM : M.PosDef) (hI : (1 - M).PosDef)
    (hu : (1 - M) *ᵥ a = u) (hflux : a ⬝ᵥ u = J) (hJ : 0 < J) :
    ∃ r w : n → ℝ, (∀ i, 0 < r i ∧ r i < 1) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∀ k : ℕ, (u ⬝ᵥ ((M ^ k) *ᵥ u)) / J = ∑ i, w i * (1 - r i) * r i ^ k := by
  obtain ⟨U, r, hU, hm, hr⟩ := diagonal_contraction M hM hI
  have hleft : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  have hu' (i : n) : (Uᵀ *ᵥ u) i = (1 - r i) * (Uᵀ *ᵥ a) i := by
    rw [← hu, sub_mulVec, one_mulVec, mulVec_sub, hm, mulVec_mulVec a, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hU, Matrix.one_mul, ← mulVec_mulVec, Pi.sub_apply, mulVec_diagonal]
    ring
  refine ⟨r, fun i => (Uᵀ *ᵥ a) i ^ 2 * (1 - r i) / J, hr, ?_, ?_, ?_⟩
  · exact fun i => div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hr i).2.le)) hJ.le
  · rw [← Finset.sum_div, div_eq_one_iff_eq hJ.ne', ← hflux]
    have hp : (Uᵀ *ᵥ a) ⬝ᵥ (Uᵀ *ᵥ u) = a ⬝ᵥ u := by
      rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hleft, one_mulVec]
    rw [← hp, dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    rw [hu']
    ring
  · intro k
    rw [quad_power M U r u hU hm, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [hu']
    ring

end
end GatingSDP
