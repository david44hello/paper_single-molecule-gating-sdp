-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Proofs.Generator

/-! # Flux identities and invariance of gateway rank -/

open Matrix
namespace GatingSDP.ReversibleCTMC
noncomputable section

variable {O C : Type*} [Fintype O] [Fintype C] (X : ReversibleCTMC O C)

public theorem SCO_eq : X.SCO = X.SOCᵀ := by
  ext c o
  exact (congrFun (congrFun X.S_symmetric (Sum.inr c)) (Sum.inl o)).symm

public theorem uO_eq : X.uO = -(X.SOO *ᵥ X.aO) := by
  ext o
  have h := congrFun X.S_stationary (Sum.inl o)
  rw [mulVec, dotProduct, Fintype.sum_sum_type, Pi.zero_apply] at h
  exact eq_neg_of_add_eq_zero_right h

public theorem uC_eq : X.uC = -(X.SCC *ᵥ X.aC) := by
  ext c
  have h := congrFun X.S_stationary (Sum.inr c)
  rw [mulVec, dotProduct, Fintype.sum_sum_type, Pi.zero_apply] at h
  exact eq_neg_of_add_eq_zero_left h

public theorem uO_flux : (-X.SOO) *ᵥ X.aO = X.uO := by rw [neg_mulVec, X.uO_eq]
public theorem uC_flux : (-X.SCC) *ᵥ X.aC = X.uC := by rw [neg_mulVec, X.uC_eq]

public theorem J_eq : X.J = X.aO ⬝ᵥ X.uO := by
  simp only [J, uO, dotProduct, mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro o _
  apply Finset.sum_congr rfl
  intro c _
  rw [← mul_assoc]
  exact (X.weighted_S (Sum.inl o) (Sum.inr c)).symm

public theorem J_eq_C : X.J = X.aC ⬝ᵥ X.uC := by
  rw [X.J_eq, uO, uC, X.SCO_eq, mulVec_transpose, dotProduct_mulVec, dotProduct_comm]

public theorem aO_ne [Nonempty O] : X.aO ≠ 0 := by
  intro h
  let i := Classical.arbitrary O
  exact (X.sqrt_pos (Sum.inl i)).ne' (congrFun h i)

public theorem J_pos [Nonempty O] [Nonempty C] : 0 < X.J := by
  rw [X.J_eq, ← X.uO_flux]
  simpa only [star_trivial] using X.open_pd.dotProduct_mulVec_pos X.aO_ne

variable [DecidableEq O] [DecidableEq C]

public theorem rank_scale {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Matrix α β ℝ) (x : α → ℝ) (y : β → ℝ)
    (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j) :
    (Matrix.of fun i j => x i * A i j / y j).rank = A.rank := by
  have he : (Matrix.of fun i j => x i * A i j / y j) =
      diagonal x * A * diagonal (fun j => (y j)⁻¹) := by
    ext i j
    rw [of_apply, mul_diagonal, diagonal_mul, div_eq_mul_inv]
  rw [he, rank_mul_eq_left_of_det_ne_zero, rank_mul_eq_right_of_det_ne_zero]
  · rw [det_diagonal]
    exact (Finset.prod_pos fun i _ => hx i).ne'
  · rw [det_diagonal]
    exact (Finset.prod_pos fun i _ => inv_pos.mpr (hy i)).ne'

public theorem SOC_rank : X.SOC.rank = X.gatewayRank :=
  rank_scale X.QOC X.aO X.aC (fun i => X.sqrt_pos (.inl i)) (fun j => X.sqrt_pos (.inr j))

public theorem QCO_rank : X.QCO.rank = X.gatewayRank := by
  have h : X.SCO.rank = X.QCO.rank :=
    rank_scale X.QCO X.aC X.aO (fun i => X.sqrt_pos (.inr i)) (fun j => X.sqrt_pos (.inl j))
  rw [← h, X.SCO_eq, rank_transpose, X.SOC_rank]

omit [DecidableEq O] in
public theorem inv_closed [Nonempty O] : (-X.SCC)⁻¹ *ᵥ X.uC = X.aC := by
  rw [← X.uC_flux, mulVec_mulVec, Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp X.closed_pd.isUnit), one_mulVec]

omit [DecidableEq C] in
public theorem inv_open [Nonempty C] : (-X.SOO)⁻¹ *ᵥ X.uO = X.aO := by
  rw [← X.uO_flux, mulVec_mulVec, Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp X.open_pd.isUnit), one_mulVec]

public theorem def_2_1_proof [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) :
    X.S.IsSymm ∧ X.SCO = X.SOCᵀ ∧
    X.QCO.rank = X.gatewayRank ∧ X.SOC.rank = X.gatewayRank ∧
    X.gatewayRank ≤ min (Fintype.card O) (Fintype.card C) ∧
    (-X.SOO).PosDef ∧ (-X.SCC).PosDef ∧
    X.uO = -(X.SOO *ᵥ X.aO) ∧ X.uC = -(X.SCC *ᵥ X.aC) ∧
    X.J = ∑ c, ∑ o, X.pi (Sum.inr c) * X.Q (Sum.inr c) (Sum.inl o) ∧
    X.J = X.aO ⬝ᵥ X.uO ∧ X.J = X.uO ⬝ᵥ ((-X.SOO)⁻¹ *ᵥ X.uO) ∧
    X.J = X.uC ⬝ᵥ ((-X.SCC)⁻¹ *ᵥ X.uC) ∧ 0 < X.J := by
  refine ⟨X.S_symmetric, X.SCO_eq, X.QCO_rank, X.SOC_rank,
    le_min X.QOC.rank_le_card_height X.QOC.rank_le_card_width, X.open_pd, X.closed_pd,
    X.uO_eq, X.uC_eq, ?_, X.J_eq, ?_, ?_, X.J_pos⟩
  · unfold J
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => X.detailedBalance _ _
  · rw [X.inv_open, dotProduct_comm, X.J_eq]
  · rw [X.inv_closed, dotProduct_comm, X.J_eq_C]


end
end GatingSDP.ReversibleCTMC
