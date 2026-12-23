-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Proofs.Sampling
public import GatingSDP.Proofs.Covariance
public import Mathlib.Algebra.Ring.GeomSum

/-! # Discrete and box-conditioned covariance kernels -/

open Matrix
namespace GatingSDP

public theorem conditional_kernel {n p : Type*} [Fintype n] [Fintype p]
    (K : Matrix n n ℝ) (V : Matrix p n ℝ) (w : n → ℝ) (P J : ℝ) (hk : K.PosSemidef)
    (hj : 0 < J) (hp : 0 < P) (he : P = J⁻¹ * (w ⬝ᵥ K *ᵥ w)) :
    let H := P⁻¹ • J⁻¹ • (V * K * Vᵀ)
    let v := P⁻¹ • J⁻¹ • (V *ᵥ (K *ᵥ w))
    H - vecMulVec v v = (P * J)⁻¹ • (V *
      (K - (w ⬝ᵥ K *ᵥ w)⁻¹ • vecMulVec (K *ᵥ w) (K *ᵥ w)) * Vᵀ) ∧
    (H - vecMulVec v v).PosSemidef ∧ (H - vecMulVec v v).rank + 1 ≤ K.rank := by
  have hnorm : w ⬝ᵥ K *ᵥ w = P * J := by
    rw [he, mul_comm, ← mul_assoc, mul_inv_cancel₀ hj.ne', one_mul]
  dsimp only
  simp only [smul_smul, ← mul_inv, hnorm]
  exact kernel_center _ _ _ _ _ hk (mul_pos hp hj) rfl hnorm

namespace ReversibleCTMC
variable {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C]
    [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C)

omit [Nonempty C] in
public theorem KDT_psd (h : ℝ) (hh : 0 < h) : (X.KDT h).PosSemidef := by
  rw [KDT, X.MCO_eq]
  exact sandwich_psd _ _ (X.MCC_strict h hh).2.inv.posSemidef

omit [Nonempty C] in
public theorem KDT_flux (h : ℝ) (hh : 0 < h) : X.KDT h *ᵥ X.aO = X.uODT h := by
  rw [KDT, ← mulVec_mulVec, ← mulVec_mulVec, ← uCDT, X.uCDT_eq, mulVec_mulVec X.aC,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (X.MCC_strict h hh).2.isUnit),
    one_mulVec]
  rfl

public theorem dt_bounds {m : ℕ} (h : ℝ) (hh : 0 < h) (V : Matrix (Fin m) O ℝ) :
    (X.covOODT h V).PosSemidef ∧ (X.covOODT h V).rank + 1 ≤ X.gatewayRankDT h := by
  obtain ⟨_, hs, hr⟩ := kernel_center _ V _ _ _ (X.KDT_psd h hh) (X.JDT_pos h hh)
    (X.KDT_flux h hh) (X.JDT_eq h).symm
  exact ⟨hs, hr.trans ((rank_mul_le_left _ _).trans (rank_mul_le_left _ _))⟩

omit [Nonempty O] [Nonempty C] in
public theorem dt_size (h : ℝ) : X.gatewayRankDT h ≤ min (Fintype.card O) (Fintype.card C) :=
  le_min (X.MOC h).rank_le_card_height (X.MOC h).rank_le_card_width

public theorem thm_2_4_3_proof (X : ReversibleCTMC O C) (h : ℝ) (hh : 0 < h)
    (n0 : ℕ) (_hn0 : 1 ≤ n0) {m : ℕ} (z : Fin m → ℝ) (_hz : ∀ a, 0 < z a ∧ z a ≤ 1) :
    X.KDT h *ᵥ X.aO = X.uODT h ∧ X.aO ⬝ᵥ (X.KDT h *ᵥ X.aO) = X.JDT h ∧
    (X.covOODT h (X.VODT h n0 z)).PosSemidef ∧
    (X.covOODT h (X.VODT h n0 z)).rank ≤ X.gatewayRankDT h - 1 ∧
    X.gatewayRankDT h = (X.POC h).rank ∧
    X.gatewayRankDT h ≤ min (Fintype.card O) (Fintype.card C) := by
  obtain ⟨hs, hr⟩ := X.dt_bounds h hh (X.VODT h n0 z)
  exact ⟨X.KDT_flux h hh, by rw [X.KDT_flux h hh, ← X.JDT_eq], hs,
    by omega, X.rank_DT h, X.dt_size h⟩

omit [Nonempty C] in
public theorem box_psd (h : ℝ) (hh : 0 < h) (LC : ℕ) : (X.KBox h LC).PosSemidef := by
  have hinv := (Matrix.isUnit_iff_isUnit_det _).mp (X.MCC_strict h hh).2.isUnit
  rw [KBox, X.MCO_eq, ← geom_sum_mul_neg, Matrix.mul_assoc _ (1 - _) _,
    Matrix.mul_nonsing_inv _ hinv, Matrix.mul_one]
  apply sandwich_psd
  exact posSemidef_sum _ fun i _ => (X.MCC_strict h hh).1.posSemidef.pow i

public theorem thm_2_4_4_proof (X : ReversibleCTMC O C) (h : ℝ) (hh : 0 < h)
    (n0 LO LC : ℕ) (_hn0 : 1 ≤ n0) {m : ℕ} (z : Fin m → ℝ) (_hz : ∀ a, 0 < z a ∧ z a ≤ 1)
    (hp : 0 < X.pBox h LO LC) :
    (X.KBox h LC).PosSemidef ∧
    X.covBox h n0 LO LC z = (X.pBox h LO LC * X.JDT h)⁻¹ • (X.VBox h n0 LO z *
      (X.KBox h LC - (X.wBox h LO ⬝ᵥ (X.KBox h LC *ᵥ X.wBox h LO))⁻¹ •
        vecMulVec (X.KBox h LC *ᵥ X.wBox h LO) (X.KBox h LC *ᵥ X.wBox h LO)) *
      (X.VBox h n0 LO z)ᵀ) ∧
    (X.covBox h n0 LO LC z).PosSemidef ∧
    (X.covBox h n0 LO LC z).rank ≤ X.gatewayRankDT h - 1 := by
  have hK := X.box_psd h hh LC
  obtain ⟨he, hs, hr⟩ := conditional_kernel _ (X.VBox h n0 LO z) (X.wBox h LO) _ _
    hK (X.JDT_pos h hh) hp rfl
  have hb : (X.KBox h LC).rank ≤ X.gatewayRankDT h :=
    (rank_mul_le_left _ _).trans (rank_mul_le_left _ _)
  exact ⟨hK, he, hs, Nat.le_sub_one_of_lt (hr.trans hb)⟩


public theorem thm_2_6_1_proof (X : ReversibleCTMC O C) (h : ℝ) (hh : 0 < h)
    {m : ℕ} (V : Matrix (Fin m) O ℝ) :
    1 + (X.covOODT h V).rank ≤ X.gatewayRankDT h ∧
    X.gatewayRankDT h ≤ min (Fintype.card O) (Fintype.card C) := by
  rw [Nat.add_comm]
  exact ⟨(X.dt_bounds h hh V).2, X.dt_size h⟩

end ReversibleCTMC
end GatingSDP
