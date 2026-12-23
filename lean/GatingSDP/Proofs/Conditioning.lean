-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Proofs.Laplace
public import GatingSDP.Proofs.Discrete

/-! # Joint retention and conditioning on both open dwells -/

open MeasureTheory
open Matrix
namespace GatingSDP.ReversibleCTMC
noncomputable section

variable {O C : Type*} [Fintype O] [Fintype C] (X : ReversibleCTMC O C)

variable [DecidableEq O] [DecidableEq C] [Nonempty O] [Nonempty C]

omit [DecidableEq C] [Nonempty O] in
public theorem survival_ret (t₀ : ℝ) :
    X.survO t₀ = X.J⁻¹ * (X.retO t₀ ⬝ᵥ X.uO) := by
  have he := probe_integral X.SOO X.open_pd X.uO X.uO t₀ 0 le_rfl
  have ht : X.SOOᵀ = X.SOO := neg_injective
    (by rw [← transpose_neg, real_symm X.open_pd.posSemidef])
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, zero_smul, zero_sub] at he
  rw [← mulVec_transpose, transpose_nonsing_inv, real_symm X.open_pd.posSemidef,
    ← mulVec_transpose, ← Matrix.exp_transpose, transpose_smul, ht] at he
  simp only [survO, fO, integral_const_mul, he, retO]

public theorem joint_bound (t₀ : ℝ) : X.survO t₀ ^ 2 ≤ X.pJoint t₀ := by
  have he := centered_psd X.KOO X.aO X.J X.KOO_psd X.J_pos
    (by rw [X.KOO_flux, ← X.J_eq])
  rw [X.KOO_flux] at he
  have h := he.dotProduct_mulVec_nonneg (X.retO t₀)
  rw [star_trivial, sub_mulVec, smul_mulVec, outer_apply, dotProduct_sub, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_comm X.uO] at h
  rw [X.survival_ret, pJoint]
  have hp := mul_nonneg (inv_nonneg.mpr X.J_pos.le) h
  linarith

public theorem thm_2_4_2_joint_proof (X : ReversibleCTMC O C) (t0 : ℝ) (ht0 : 0 ≤ t0)
    {m : ℕ} (s : Fin m → ℝ) (_hs : ∀ a, 0 ≤ s a) :
    0 < X.pJoint t0 ∧ X.survO t0 ^ 2 ≤ X.pJoint t0 ∧
    X.covOOcond t0 (X.VOt t0 s) = (X.pJoint t0 * X.J)⁻¹ • (X.VOt t0 s *
      (X.KOO - (X.retO t0 ⬝ᵥ (X.KOO *ᵥ X.retO t0))⁻¹ •
        vecMulVec (X.KOO *ᵥ X.retO t0) (X.KOO *ᵥ X.retO t0)) * (X.VOt t0 s)ᵀ) ∧
    (X.covOOcond t0 (X.VOt t0 s)).PosSemidef ∧
    (X.covOOcond t0 (X.VOt t0 s)).rank ≤ X.gatewayRank - 1 := by
  obtain ⟨_, _, _, _, _, _, hsurv, _⟩ := X.thm_2_2_2_proof t0 ht0
  have hbound := X.joint_bound t0
  have hp := lt_of_lt_of_le (pow_pos hsurv 2) hbound
  obtain ⟨he, hk, hr⟩ := conditional_kernel X.KOO (X.VOt t0 s) (X.retO t0) _ _
    X.KOO_psd X.J_pos hp rfl
  rw [X.KOO_rank] at hr
  exact ⟨hp, hbound, he, hk, Nat.le_sub_one_of_lt hr⟩


end
end GatingSDP.ReversibleCTMC
