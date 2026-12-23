-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Proofs.Schur

/-! # Centering a positive kernel without taking a matrix square root -/

open Matrix
namespace GatingSDP
noncomputable section

variable {n p m : Type*} [Fintype n] [Fintype p] [Fintype m]

public theorem sandwich_rank (A : Matrix n m ℝ) (D : Matrix m m ℝ) (hD : D.PosDef) :
    (A * D * Aᵀ).rank = A.rank := by
  have hk : (A * D * Aᵀ).mulVecLin.ker = Aᵀ.mulVecLin.ker := by
    ext x
    simp only [LinearMap.mem_ker, mulVecLin_apply, ← mulVec_mulVec]
    constructor
    · intro he
      by_contra hn
      have hp := hD.dotProduct_mulVec_pos hn
      rw [star_trivial, mulVec_transpose, ← dotProduct_mulVec, ← mulVec_transpose A x, he,
        dotProduct_zero] at hp
      exact lt_irrefl _ hp
    · intro he
      rw [he, mulVec_zero, mulVec_zero]
  have h1 := (A * D * Aᵀ).mulVecLin.finrank_range_add_finrank_ker
  have h2 := Aᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [hk] at h1
  exact (Nat.add_right_cancel (h1.trans h2.symm)).trans (rank_transpose A)

public theorem sandwich_psd (A : Matrix n m ℝ) (D : Matrix m m ℝ) (hD : D.PosSemidef) :
    (A * D * Aᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using hD.mul_mul_conjTranspose_same A

omit [Fintype n] in
public theorem real_symm {K : Matrix n n ℝ} (hk : K.PosSemidef) : Kᵀ = K := by
  simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hk.isHermitian

public theorem centered_psd (K : Matrix n n ℝ) (x : n → ℝ) (J : ℝ) (hk : K.PosSemidef)
    (hj : 0 < J) (hx : x ⬝ᵥ (K *ᵥ x) = J) :
    (K - J⁻¹ • vecMulVec (K *ᵥ x) (K *ᵥ x)).PosSemidef := by
  apply posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_smul,
      transpose_vecMulVec, real_symm hk]
  intro v
  let c := (v ⬝ᵥ (K *ᵥ x)) / J
  have h := hk.dotProduct_mulVec_nonneg (v - c • x)
  have he : x ⬝ᵥ K *ᵥ v = v ⬝ᵥ K *ᵥ x := by
    rw [dotProduct_mulVec, ← mulVec_transpose, real_symm hk, dotProduct_comm]
  rw [star_trivial, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub,
    smul_dotProduct, dotProduct_sub, dotProduct_smul, dotProduct_smul, he, hx,
    smul_eq_mul, smul_eq_mul, smul_eq_mul] at h
  rw [star_trivial, sub_mulVec, smul_mulVec, outer_apply, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, dotProduct_comm (K *ᵥ x), smul_eq_mul, smul_eq_mul]
  apply le_of_le_of_eq h
  dsimp only [c]
  field_simp
  ring

public theorem kernel_center (K : Matrix n n ℝ) (V : Matrix p n ℝ) (a u : n → ℝ) (J : ℝ)
    (hk : K.PosSemidef) (hj : 0 < J) (hu : K *ᵥ a = u) (ha : a ⬝ᵥ u = J) :
    J⁻¹ • (V * K * Vᵀ) - vecMulVec (J⁻¹ • V *ᵥ u) (J⁻¹ • V *ᵥ u) =
      J⁻¹ • (V * (K - J⁻¹ • vecMulVec (K *ᵥ a) (K *ᵥ a)) * Vᵀ) ∧
    (J⁻¹ • (V * K * Vᵀ) - vecMulVec (J⁻¹ • V *ᵥ u) (J⁻¹ • V *ᵥ u)).PosSemidef ∧
    (J⁻¹ • (V * K * Vᵀ) - vecMulVec (J⁻¹ • V *ᵥ u) (J⁻¹ • V *ᵥ u)).rank + 1 ≤ K.rank := by
  subst u
  have he := cross_identity K V V a a J
  have hr := cross_bound K V V a a J hj.ne' ha
  rw [real_symm hk] at he hr
  refine ⟨he, ?_, hr⟩
  rw [he]
  exact (sandwich_psd _ _ (centered_psd K a J hk hj ha)).smul (inv_nonneg.mpr hj.le)

end
end GatingSDP
