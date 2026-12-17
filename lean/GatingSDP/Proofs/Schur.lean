-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Proofs.Centering

/-! # Gram and cross-covariance bounds for arbitrary finite probe families -/

open Matrix
namespace GatingSDP
noncomputable section

variable {m n p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]

omit [Fintype p] in
public theorem scaled_rank (X : Matrix p q ℝ) {c : ℝ} (hc : c ≠ 0) :
    (c • X).rank = X.rank :=
  rank_smul_of_mem_nonZeroDivisors X (mem_nonZeroDivisors_of_ne_zero hc)

omit [Fintype p] [Fintype q] in
public theorem cross_identity (A : Matrix m n ℝ) (V : Matrix p m ℝ) (W : Matrix q n ℝ)
    (a : m → ℝ) (b : n → ℝ) (J : ℝ) :
    J⁻¹ • (V * A * Wᵀ) -
      vecMulVec (J⁻¹ • (V *ᵥ (A *ᵥ b))) (J⁻¹ • (W *ᵥ (Aᵀ *ᵥ a))) =
    J⁻¹ • (V * (A - J⁻¹ • vecMulVec (A *ᵥ b) (Aᵀ *ᵥ a)) * Wᵀ) := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    mul_vecMulVec, vecMulVec_mul, vecMul_transpose, smul_sub, smul_vecMulVec,
    vecMulVec_smul]

omit [Fintype p] in
public theorem cross_bound (A : Matrix m n ℝ) (V : Matrix p m ℝ) (W : Matrix q n ℝ)
    (a : m → ℝ) (b : n → ℝ) (J : ℝ) (hJ : J ≠ 0) (h : a ⬝ᵥ (A *ᵥ b) = J) :
    (J⁻¹ • (V * A * Wᵀ) -
      vecMulVec (J⁻¹ • (V *ᵥ (A *ᵥ b))) (J⁻¹ • (W *ᵥ (Aᵀ *ᵥ a)))).rank + 1 ≤ A.rank := by
  rw [cross_identity, scaled_rank _ (inv_ne_zero hJ)]
  exact (Nat.add_le_add_right ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)) 1).trans
    (center_drop A a b J hJ h).le

public theorem compress_rank [DecidableEq q] (C : Matrix p p ℝ) (U : Matrix p q ℝ)
    (h : (Uᵀ * C * U).PosDef) : Fintype.card q ≤ C.rank := by
  rw [← rank_of_isUnit _ h.isUnit]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

variable [DecidableEq n]

omit [Fintype p] in
public theorem gram_identity (B : Matrix m n ℝ) (V : Matrix p m ℝ) (x : n → ℝ) (J : ℝ) :
    J⁻¹ • (V * B * Bᵀ * Vᵀ) -
      vecMulVec (J⁻¹ • (V *ᵥ (B *ᵥ x))) (J⁻¹ • (V *ᵥ (B *ᵥ x))) =
    J⁻¹ • (V * B * (1 - J⁻¹ • vecMulVec x x) * Bᵀ * Vᵀ) := by
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, mul_vecMulVec, Matrix.sub_mul,
    Matrix.smul_mul, vecMulVec_mul, vecMul_transpose, Matrix.sub_mul, Matrix.smul_mul,
    vecMulVec_mul, vecMul_transpose, smul_sub, smul_vecMulVec, vecMulVec_smul,
    mulVec_mulVec]

public theorem gram_bound (B : Matrix m n ℝ) (V : Matrix p m ℝ) (x : n → ℝ) (J : ℝ)
    (hJ : 0 < J) (hx : x ⬝ᵥ x = J) (hrow : ∃ a, Bᵀ *ᵥ a = x) :
    (J⁻¹ • (V * B * (1 - J⁻¹ • vecMulVec x x) * Bᵀ * Vᵀ)).PosSemidef ∧
    (J⁻¹ • (V * B * (1 - J⁻¹ • vecMulVec x x) * Bᵀ * Vᵀ)).rank + 1 ≤ B.rank := by
  constructor
  · have hp := (projected_psd x J hJ.ne' hx).mul_mul_conjTranspose_same (V * B)
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, ← Matrix.mul_assoc _ Bᵀ Vᵀ] at hp
    exact hp.smul (inv_nonneg.mpr hJ.le)
  · rw [scaled_rank _ (inv_ne_zero hJ.ne'), Matrix.mul_assoc V B]
    exact (Nat.add_le_add_right ((rank_mul_le_left _ _).trans
      ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))) 1).trans
      (projected_rank B x J hJ.ne' hx hrow).le

end
end GatingSDP
