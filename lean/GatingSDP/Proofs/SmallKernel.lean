-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Proofs.SmallCross

/-! # The fourth-order centered kernel -/

open Matrix Filter Topology NormedSpace Asymptotics
namespace GatingSDP.SmallStep
noncomputable section

variable {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C]

omit [DecidableEq C] in
private theorem sandwich_center (K : Matrix O O ℝ) (a u : O → ℝ) (J : ℝ)
    (hk : K.PosSemidef) (hu : K *ᵥ a = u) (hj : a ⬝ᵥ u = J) (hp : J ≠ 0) :
    let L := (1 : Matrix O O ℝ) - J⁻¹ • vecMulVec u a
    K - J⁻¹ • vecMulVec u u = L * K * Lᵀ := by
  intro L
  have hL : L * K = K - J⁻¹ • vecMulVec u u := by
    dsimp only [L]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, vecMulVec_mul, ← mulVec_transpose,
      real_symm hk, hu]
  have hz : (L * K) *ᵥ a = 0 := by
    rw [← mulVec_mulVec, hu]
    dsimp only [L]
    rw [sub_mulVec, one_mulVec, smul_mulVec, outer_apply, hj, inv_smul_smul₀ hp, sub_self]
  rw [← hL, show Lᵀ = 1 - J⁻¹ • vecMulVec a u by
        simp only [L, transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec],
    Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, mul_vecMulVec, hz, zero_vecMulVec,
    smul_zero, sub_zero]

public theorem scale_inv {n : Type*} [Fintype n] [DecidableEq n]
    (D : Matrix n n ℝ) (h : ℝ) (hd : IsUnit D.det) (hh : h ≠ 0) :
    (h • D)⁻¹ = h⁻¹ • D⁻¹ := by
  let _ := invertibleOfNonzero hh
  rw [Matrix.inv_smul _ _ hd, invOf_eq_inv]

variable [Nonempty O] [Nonempty C]

private theorem scaled_kernel (X : ReversibleCTMC O C) (h : ℝ) (hh : 0 < h)
    (B T : Matrix O C ℝ) (D : Matrix C C ℝ)
    (hB : X.MOC h = h • B) (hD : 1 - X.MCC h = h • D) (hd : IsUnit D.det)
    (ht : B - (X.aO ⬝ᵥ B *ᵥ X.aC)⁻¹ • vecMulVec (B *ᵥ X.aC) (Bᵀ *ᵥ X.aO) = h ^ 2 • T) :
    (X.JDT h)⁻¹ • (X.KDT h - (X.JDT h)⁻¹ • vecMulVec (X.uODT h) (X.uODT h)) =
    h ^ 4 • ((X.aO ⬝ᵥ B *ᵥ X.aC)⁻¹ • (T * D⁻¹ * Tᵀ)) := by
  let j := X.aO ⬝ᵥ B *ᵥ X.aC
  have hj : X.JDT h = h * j := by
    rw [X.JDT_eq, ReversibleCTMC.uODT, hB, smul_mulVec, dotProduct_smul, smul_eq_mul]
  let L := (1 : Matrix O O ℝ) - (X.JDT h)⁻¹ • vecMulVec (X.uODT h) X.aO
  have hLB : L * B = h ^ 2 • T := by
    dsimp only [L]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, vecMulVec_mul, ← mulVec_transpose,
      ReversibleCTMC.uODT, hB, smul_mulVec, smul_vecMulVec, hj, mul_inv, mul_comm h⁻¹,
      mul_smul, inv_smul_smul₀ hh.ne']
    exact ht
  have ht' : L * X.MOC h = h ^ 3 • T := by
    rw [hB, Matrix.mul_smul, hLB, smul_smul, ← pow_succ']
  have hk : L * X.KDT h * Lᵀ = h ^ 5 • (T * D⁻¹ * Tᵀ) := by
    rw [ReversibleCTMC.KDT, X.MCO_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ (X.MOC h)ᵀ Lᵀ, ← transpose_mul, ht', hD, scale_inv D h hd hh.ne',
      transpose_smul]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    congr 1
    field_simp
  rw [sandwich_center _ _ _ _ (X.KDT_psd h hh) (X.KDT_flux h hh)
    (X.JDT_eq h).symm (X.JDT_pos h hh).ne']
  change (X.JDT h)⁻¹ • (L * X.KDT h * Lᵀ) = _
  rw [hk, hj, mul_inv, smul_smul, smul_smul]
  change (h⁻¹ * j⁻¹ * h ^ 5) • _ = (h ^ 4 * j⁻¹) • _
  rw [show h⁻¹ * j⁻¹ * h ^ 5 = h ^ 4 * j⁻¹ by field_simp]

public theorem fourth_order (X : ReversibleCTMC O C) (hr : X.gatewayRank = 1)
    (R : ℝ → Matrix (O ⊕ C) (O ⊕ C) ℝ) (hR : ContinuousAt R 0)
    (D : ℝ → Matrix (O ⊕ C) (O ⊕ C) ℝ) (hd : ContinuousAt D 0) (hd0 : D 0 = X.S)
    (he : ∀ h, D h = X.S + h • ((2 : ℝ)⁻¹ • (X.S * X.S)) + h ^ 2 • R h)
    (hM : ∀ h, X.M h = 1 + h • D h) :
    ∃ Y : ℝ → Matrix O O ℝ, ContinuousAt Y 0 ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ∀ {m : ℕ} (V : Matrix (Fin m) O ℝ), X.covOODT h V = h ^ 4 • (V * Y h * Vᵀ) := by
  let B (h : ℝ) := (D h).toBlocks₁₂
  let N (h : ℝ) := -(D h).toBlocks₂₂
  have hb : ContinuousAt B 0 := ca_matrix fun i j => ca_entry hd (.inl i) (.inr j)
  have hn : ContinuousAt N 0 := (ca_matrix (A := fun h => (D h).toBlocks₂₂)
    fun i j => ca_entry hd (.inr i) (.inr j)).neg
  have hn0 : (N 0).det ≠ 0 := by
    dsimp only [N]
    rw [hd0]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp X.closed_pd.isUnit).ne_zero
  have hj : X.aO ⬝ᵥ B 0 *ᵥ X.aC ≠ 0 := by
    dsimp only [B]
    rw [hd0]
    exact X.J_eq ▸ X.J_pos.ne'
  obtain ⟨G,W,hg,hw,hr',he'⟩ := interface_expansion X hr R hR D he
  obtain ⟨T,ht,heT⟩ := center_expansion X.aO X.aC B G W hb hg hw hj hr' he'
  let Y (h : ℝ) := (X.aO ⬝ᵥ B h *ᵥ X.aC)⁻¹ • (T h * (N h)⁻¹ * (T h)ᵀ)
  refine ⟨Y, ?_, ?_⟩
  · exact ((ca_dot continuousAt_const (ca_mv hb continuousAt_const)).inv₀ hj).smul
      (ca_mm (ca_mm ht (ca_inv hn hn0)) (ca_tr ht))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds heT,
    mem_nhdsWithin_of_mem_nhds (evt_unit hn hn0)] with h hh hT hunit
  intro m V
  have hB : X.MOC h = h • B h := by
    rw [ReversibleCTMC.MOC, hM]
    ext i j
    change (1 + h • D h : Matrix (O ⊕ C) (O ⊕ C) ℝ) (Sum.inl i) (Sum.inr j) = _
    simp only [Matrix.add_apply, one_apply, reduceCtorEq, ↓reduceIte, zero_add]
    rfl
  have hN : 1 - X.MCC h = h • N h := by
    rw [ReversibleCTMC.MCC, hM]
    change 1 - ((1 : Matrix (O ⊕ C) (O ⊕ C) ℝ).submatrix Sum.inr Sum.inr +
      h • (D h).toBlocks₂₂) = _
    rw [submatrix_one _ Sum.inr_injective, sub_add_cancel_left, ← smul_neg]
  have hY := scaled_kernel X h hh (B h) (T h) (N h) hB hN hunit hT
  have hcov := (kernel_center _ V _ _ _ (X.KDT_psd h hh) (X.JDT_pos h hh)
    (X.KDT_flux h hh) (X.JDT_eq h).symm).1
  rw [X.KDT_flux h hh] at hcov
  refine hcov.trans ?_
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, hY, Matrix.mul_smul, Matrix.smul_mul]

end
end GatingSDP.SmallStep
