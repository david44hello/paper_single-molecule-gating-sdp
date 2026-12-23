-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Proofs.SmallRegular

/-! # Centering annihilates a rank-one interface through second order -/

open Matrix Filter Topology NormedSpace Asymptotics
namespace GatingSDP.SmallStep
noncomputable section

variable {O C : Type*} [Fintype O] [Fintype C]

private theorem tangent_exact (G : Matrix O C ℝ) (a : O → ℝ) (b : C → ℝ)
    (hr : G.rank ≤ 1) (hg : a ⬝ᵥ G *ᵥ b ≠ 0) :
    (a ⬝ᵥ G *ᵥ b) • G = vecMulVec (G *ᵥ b) (Gᵀ *ᵥ a) := by
  have he := center_drop G a b _ hg rfl
  have hz := matrix_zero_of_rank_zero
    (G - (a ⬝ᵥ G *ᵥ b)⁻¹ • vecMulVec (G *ᵥ b) (Gᵀ *ᵥ a)) (by omega)
  exact (congrArg ((a ⬝ᵥ G *ᵥ b) • ·) (sub_eq_zero.mp hz)).trans (smul_inv_smul₀ hg _)

private theorem centered_residual (G W B : Matrix O C ℝ) (a : O → ℝ) (b : C → ℝ) (t : ℝ)
    (hr : G.rank ≤ 1) (hg : a ⬝ᵥ G *ᵥ b ≠ 0) (hb : B = G + t • W) :
    (a ⬝ᵥ B *ᵥ b) • B - vecMulVec (B *ᵥ b) (Bᵀ *ᵥ a) = t •
      ((a ⬝ᵥ W *ᵥ b) • B + (a ⬝ᵥ G *ᵥ b) • W -
        vecMulVec (W *ᵥ b) (Bᵀ *ᵥ a) - vecMulVec (G *ᵥ b) (Wᵀ *ᵥ a)) := by
  have he := tangent_exact G a b hr hg
  subst B
  simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, transpose_add, transpose_smul, add_vecMulVec, vecMulVec_add,
    smul_vecMulVec, vecMulVec_smul, ← he]
  module

public theorem center_expansion (a : O → ℝ) (b : C → ℝ)
    (B G W : ℝ → Matrix O C ℝ) (hB : ContinuousAt B 0) (hG : ContinuousAt G 0)
    (hW : ContinuousAt W 0) (hf : a ⬝ᵥ B 0 *ᵥ b ≠ 0)
    (hr : ∀ h, (G h).rank ≤ 1) (he : ∀ h, B h = G h + h ^ 2 • W h) :
    ∃ T : ℝ → Matrix O C ℝ, ContinuousAt T 0 ∧ ∀ᶠ h in 𝓝 0,
      B h - (a ⬝ᵥ B h *ᵥ b)⁻¹ • vecMulVec (B h *ᵥ b) ((B h)ᵀ *ᵥ a) = h ^ 2 • T h := by
  let j (A : Matrix O C ℝ) := a ⬝ᵥ A *ᵥ b
  have hj (A : ℝ → Matrix O C ℝ) (ha : ContinuousAt A 0) :
      ContinuousAt (fun h => j (A h)) 0 :=
    ca_dot continuousAt_const (ca_mv ha continuousAt_const)
  have hg0 : j (G 0) ≠ 0 := by
    have h0 : B 0 = G 0 := by simpa using he 0
    rwa [← h0]
  let T (h : ℝ) := (j (B h))⁻¹ •
    (j (W h) • B h + j (G h) • W h -
      vecMulVec (W h *ᵥ b) ((B h)ᵀ *ᵥ a) - vecMulVec (G h *ᵥ b) ((W h)ᵀ *ᵥ a))
  refine ⟨T, ?_, ?_⟩
  · exact ((hj B hB).inv₀ hf).smul (((((hj W hW).smul hB).add ((hj G hG).smul hW)).sub
      (ca_outer (ca_mv hW continuousAt_const) (ca_mv (ca_tr hB) continuousAt_const))).sub
      (ca_outer (ca_mv hG continuousAt_const) (ca_mv (ca_tr hW) continuousAt_const)))
  filter_upwards [(hj G hG).eventually_ne hg0, (hj B hB).eventually_ne hf] with h hg hb
  dsimp only [T, j]
  rw [smul_comm (h ^ 2), ← centered_residual _ _ _ a b _ (hr h) hg (he h), smul_sub,
    inv_smul_smul₀ hb]

variable [DecidableEq O] [DecidableEq C]

public theorem interface_expansion (X : ReversibleCTMC O C) (hr : X.gatewayRank = 1)
    (R : ℝ → Matrix (O ⊕ C) (O ⊕ C) ℝ) (hR : ContinuousAt R 0)
    (D : ℝ → Matrix (O ⊕ C) (O ⊕ C) ℝ)
    (he : ∀ h, D h = X.S + h • ((2 : ℝ)⁻¹ • (X.S * X.S)) + h ^ 2 • R h) :
    ∃ G W : ℝ → Matrix O C ℝ, ContinuousAt G 0 ∧ ContinuousAt W 0 ∧
      (∀ h, (G h).rank ≤ 1) ∧ ∀ h, (D h).toBlocks₁₂ = G h + h ^ 2 • W h := by
  let G (h : ℝ) := (1 + (h / 2) • X.SOO) * X.SOC * (1 + (h / 2) • X.SCC)
  let W (h : ℝ) := (R h).toBlocks₁₂ - (4 : ℝ)⁻¹ • (X.SOO * X.SOC * X.SCC)
  refine ⟨G, W, ?_, ?_, ?_, ?_⟩
  · have hg : Continuous G := by unfold G; fun_prop
    exact hg.continuousAt
  · apply ContinuousAt.sub _ continuousAt_const
    exact ca_matrix fun i j => ca_entry hR (Sum.inl i) (Sum.inr j)
  · intro h
    exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans (X.SOC_rank.trans hr).le)
  intro h
  have hs : (X.S * X.S).toBlocks₁₂ = X.SOO * X.SOC + X.SOC * X.SCC := by
    ext i j
    change (X.S * X.S) (Sum.inl i) (Sum.inr j) = _
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    rfl
  rw [he]
  change X.SOC + h • ((2 : ℝ)⁻¹ • (X.S * X.S).toBlocks₁₂) +
    h ^ 2 • (R h).toBlocks₁₂ = _
  rw [hs]
  dsimp only [G, W]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul]
  module

end
end GatingSDP.SmallStep
