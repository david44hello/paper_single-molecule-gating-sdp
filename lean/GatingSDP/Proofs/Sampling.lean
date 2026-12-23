-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Proofs.Transition

/-! # Similarity, stochasticity, strict contractions and discrete boundary flux -/

open Matrix
namespace GatingSDP.ReversibleCTMC
noncomputable section

variable {O C : Type*} [Fintype O] [Fintype C] (X : ReversibleCTMC O C)

variable [DecidableEq O] [DecidableEq C]

public theorem M_sym (h : ℝ) : (X.M h)ᵀ = X.M h := by
  rw [M, ← Matrix.exp_transpose, transpose_smul, X.S_symmetric]

public theorem MCO_eq (h : ℝ) : X.MCO h = (X.MOC h)ᵀ := by
  ext c o
  exact (congrFun (congrFun (X.M_sym h) (Sum.inr c)) (Sum.inl o)).symm

public theorem M_fix (h : ℝ) : X.M h *ᵥ X.sqrtPi = X.sqrtPi := by
  exact exp_fixes _ _ (by rw [smul_mulVec, X.S_stationary, smul_zero])

public theorem M_eq_P (h : ℝ) (i j : O ⊕ C) :
    X.M h i j = X.sqrtPi i * X.P h i j / X.sqrtPi j := by
  let D := diagonal X.sqrtPi
  have hi : D⁻¹ = diagonal (fun k => (X.sqrtPi k)⁻¹) := by
    refine Matrix.inv_eq_left_inv ?_
    dsimp only [D]
    rw [diagonal_mul_diagonal]
    simp only [inv_mul_cancel₀ (X.sqrt_pos _).ne', diagonal_one]
  have hd : IsUnit D := (Matrix.isUnit_iff_isUnit_det _).mpr <| isUnit_iff_ne_zero.mpr <| by
    rw [show D = diagonal X.sqrtPi from rfl, det_diagonal]
    exact (Finset.prod_pos fun i _ => X.sqrt_pos i).ne'
  have hs : X.S = D * X.Q * D⁻¹ := by
    ext a b
    rw [S, of_apply, hi, mul_diagonal, div_eq_mul_inv, diagonal_mul]
  rw [M, hs, ← Matrix.smul_mul, ← Matrix.mul_smul, Matrix.exp_conj _ _ hd, hi, mul_diagonal,
    diagonal_mul, P, div_eq_mul_inv]

public theorem P_eq_M (h : ℝ) (i j : O ⊕ C) :
    X.P h i j = X.M h i j * X.sqrtPi j / X.sqrtPi i := by
  rw [X.M_eq_P, div_mul_cancel₀ _ (X.sqrt_pos j).ne', mul_div_cancel_left₀ _ (X.sqrt_pos i).ne']

public theorem P_balance (h : ℝ) (i j : O ⊕ C) :
    X.pi i * X.P h i j = X.pi j * X.P h j i := by
  have hs : X.M h j i = X.M h i j := congrFun (congrFun (X.M_sym h) i) j
  rw [X.P_eq_M, X.P_eq_M h j i, hs, ← X.sqrt_sq, ← X.sqrt_sq j]
  have hi := (X.sqrt_pos i).ne'
  have hj := (X.sqrt_pos j).ne'
  field_simp

public theorem M_strict (h : ℝ) (hh : 0 < h) :
    (X.M h).PosDef ∧ (1 - X.M h).PosSemidef := by
  obtain ⟨hm, c, hc, hbound⟩ := exp_spectral_gap _ X.generator_psd h hh
  have hs := hbound.add (X.generator_psd.smul hc.le)
  rw [sub_add_cancel] at hs
  simpa only [M, smul_neg, neg_smul, neg_neg] using And.intro hm hs

public theorem MOO_strict [Nonempty C] (h : ℝ) (hh : 0 < h) :
    (X.MOO h).PosDef ∧ (1 - X.MOO h).PosDef := by
  have he := sampled_block _ X.generator_psd Sum.inl Sum.inl_injective X.open_pd h hh
  rw [smul_neg, neg_smul, neg_neg] at he
  exact he

public theorem MCC_strict [Nonempty O] (h : ℝ) (hh : 0 < h) :
    (X.MCC h).PosDef ∧ (1 - X.MCC h).PosDef := by
  have he := sampled_block _ X.generator_psd Sum.inr Sum.inr_injective X.closed_pd h hh
  rw [smul_neg, neg_smul, neg_neg] at he
  exact he

public theorem thm_2_3_1_proof [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) (h : ℝ) (hh : 0 < h) :
    (∀ i, ∑ j, X.P h i j = 1) ∧ (∀ i j, X.pi i * X.P h i j = X.pi j * X.P h j i) ∧
    (∀ i j, X.P h i j = X.M h i j * X.sqrtPi j / X.sqrtPi i) ∧
    (X.M h).IsSymm ∧ (X.M h).PosDef ∧ (1 - X.M h).PosSemidef ∧
    (X.MOO h).PosDef ∧ (1 - X.MOO h).PosDef ∧ (X.MCC h).PosDef ∧ (1 - X.MCC h).PosDef := by
  obtain ⟨hM, hI⟩ := X.M_strict h hh
  obtain ⟨hO, hO'⟩ := X.MOO_strict h hh
  refine ⟨?_, X.P_balance h, X.P_eq_M h, X.M_sym h, hM, hI, hO, hO', X.MCC_strict h hh⟩
  intro i
  have he := congrFun (X.M_fix h) i
  rw [mulVec, dotProduct] at he
  simp_rw [X.P_eq_M, ← Finset.sum_div, he, div_self (X.sqrt_pos i).ne']


public theorem uODT_eq (h : ℝ) : X.uODT h = (1 - X.MOO h) *ᵥ X.aO := by
  rw [sub_mulVec, one_mulVec]
  ext i
  have he := congrFun (X.M_fix h) (Sum.inl i)
  rw [mulVec, dotProduct, Fintype.sum_sum_type] at he
  exact eq_sub_of_add_eq' he

public theorem uCDT_eq (h : ℝ) : X.uCDT h = (1 - X.MCC h) *ᵥ X.aC := by
  rw [sub_mulVec, one_mulVec]
  ext i
  have he := congrFun (X.M_fix h) (Sum.inr i)
  rw [mulVec, dotProduct, Fintype.sum_sum_type] at he
  exact eq_sub_of_add_eq he

public theorem JDT_eq (h : ℝ) : X.JDT h = X.aO ⬝ᵥ X.uODT h := by
  rw [JDT, Finset.sum_comm]
  simp only [uODT, dotProduct, mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro o _
  apply Finset.sum_congr rfl
  intro c _
  let i : O ⊕ C := Sum.inl o
  let j : O ⊕ C := Sum.inr c
  change X.pi j * X.P h j i = X.sqrtPi i * (X.M h i j * X.sqrtPi j)
  rw [X.P_balance, X.M_eq_P, div_mul_cancel₀ _ (X.sqrt_pos j).ne',
    ← mul_assoc, ← sq, X.sqrt_sq]

public theorem JDT_pos [Nonempty O] [Nonempty C] (h : ℝ) (hh : 0 < h) :
    0 < X.JDT h := by
  rw [X.JDT_eq, X.uODT_eq]
  simpa only [star_trivial] using (X.MOO_strict h hh).2.dotProduct_mulVec_pos X.aO_ne

public theorem rank_DT (h : ℝ) : X.gatewayRankDT h = (X.POC h).rank := by
  have he : X.MOC h = Matrix.of (fun i j => X.aO i * X.POC h i j / X.aC j) := by
    ext i j
    exact X.M_eq_P h (.inl i) (.inr j)
  rw [gatewayRankDT, he]
  exact rank_scale _ _ _ (fun i => X.sqrt_pos (.inl i)) (fun j => X.sqrt_pos (.inr j))

end
end GatingSDP.ReversibleCTMC
