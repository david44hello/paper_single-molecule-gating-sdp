-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Proofs.Schur
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Tactic.NormNum

/-! # Resolvents and equal marginal densities under orthogonal rotation -/

open Matrix
namespace GatingSDP
noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

public theorem rotate_density (A R : Matrix n n ℝ) (u : n → ℝ) (t : ℝ)
    (hR : Rᵀ * R = 1) :
    (R *ᵥ u) ⬝ᵥ (NormedSpace.exp (t • (R * A * Rᵀ)) *ᵥ (R *ᵥ u)) =
      u ⬝ᵥ (NormedSpace.exp (t • A) *ᵥ u) := by
  have hinv : R⁻¹ = Rᵀ := Matrix.inv_eq_left_inv hR
  have hunit : IsUnit R := ⟨⟨R, Rᵀ, mul_eq_one_comm.mp hR, hR⟩, rfl⟩
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← hinv, Matrix.exp_conj _ _ hunit, hinv,
    ← mulVec_mulVec, mulVec_mulVec u Rᵀ R, hR, one_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hR, one_mulVec]

/-- The one-dimensional and full-rank cases share the same centered kernel. -/
public theorem kernel_rank_exact (K V : Matrix n n ℝ) (a u : n → ℝ)
    (J : ℝ) (hJ : J ≠ 0) (hf : a ⬝ᵥ u = J) (hu : K *ᵥ a = u) (hs : Kᵀ = K)
    (hv : V.det ≠ 0) :
    (J⁻¹ • (V * K * Vᵀ) - vecMulVec (J⁻¹ • V *ᵥ u) (J⁻¹ • V *ᵥ u)).rank + 1 = K.rank := by
  have hc := cross_identity K V V a a J
  rw [hs, hu] at hc
  have ha := center_drop K a a J hJ (by rw [hu, hf])
  rw [hs, hu] at ha
  rw [hc, scaled_rank _ (inv_ne_zero hJ), rank_mul_eq_left_of_det_ne_zero _ _
    (by rw [det_transpose]; exact hv), rank_mul_eq_right_of_det_ne_zero _ _ hv, ha]

omit [DecidableEq n] in
/-- Zero inter-dwell covariance for a rank-one integrated kernel. -/
public theorem rank_one_kernel {p : Type*} [Fintype p] (K : Matrix n n ℝ)
    (V : Matrix p n ℝ) (a u : n → ℝ) (J : ℝ) (hJ : J ≠ 0) (hf : a ⬝ᵥ u = J)
    (hu : K *ᵥ a = u) (hs : Kᵀ = K) (hr : K.rank ≤ 1) :
    J⁻¹ • (V * K * Vᵀ) - vecMulVec (J⁻¹ • V *ᵥ u) (J⁻¹ • V *ᵥ u) = 0 := by
  have h := (cross_bound K V V a a J hJ (by rw [hu, hf])).trans hr
  rw [hs, hu] at h
  exact matrix_zero_of_rank_zero _ (Nat.eq_zero_of_le_zero (Nat.le_of_add_le_add_right h))

/-- The determinant has a linear zero at coinciding rates. -/
public theorem resolvent_det (A : Matrix (Fin 2) (Fin 2) ℝ) (u s : Fin 2 → ℝ) :
    (Matrix.of fun i => u ᵥ* (s i • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A)⁻¹).det =
      (s 0 - s 1) *
        (u 0 ^ 2 * A 0 1 - u 1 ^ 2 * A 1 0 + u 0 * u 1 * (A 1 1 - A 0 0)) *
        ((s 0 • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A).det)⁻¹ *
        ((s 1 • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A).det)⁻¹ := by
  rw [det_fin_two]
  simp only [of_apply, inv_def, Ring.inverse_eq_inv, vecMul_smul, Pi.smul_apply,
    smul_eq_mul, vecMul, dotProduct, Fin.sum_univ_two, adjugate_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.sub_apply, Matrix.smul_apply,
    one_apply, Fin.zero_ne_one, one_ne_zero, ↓reduceIte]
  ring

end
end GatingSDP
