-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Proofs.TwinRank
public import GatingSDP.Proofs.TwinChains
public import GatingSDP.Proofs.Covariance
public import GatingSDP.Proofs.Laplace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Identical dwell densities and different consecutive-dwell ranks -/

open Matrix
namespace GatingSDP
noncomputable section

private theorem first_rank : twinE1.rank = 1 := by
  have he : twinE1 = vecMulVec ![(1 : ℝ), 0] ![(1 : ℝ), 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [twinE1, vecMulVec_apply]
  have hr : twinE1.rank ≤ 1 := by rw [he]; exact rank_vecMulVec_le _ _
  have hn : twinE1.rank ≠ 0 := by
    intro hz
    have h := congrFun (congrFun (matrix_zero_of_rank_zero _ hz) 0) 0
    norm_num [twinE1] at h
  omega

private theorem second_rank : twinE2.rank = 2 := by
  have hd : twinE2.det ≠ 0 := by norm_num [twinE2, det_fin_two]
  rw [rank_of_det_ne_zero hd, Fintype.card_fin]

private theorem second_probes (X : ReversibleCTMC (Fin 2) (Fin 2))
    (hA : X.SOO = twinA') (hu : X.uO = twinR *ᵥ (twinE1 *ᵥ twinVecA))
    (s : Fin 2 → ℝ) (hs : ∀ i, 0 < s i) (hne : s 0 ≠ s 1) :
    (X.VO s).det ≠ 0 := by
  have hd (i : Fin 2) : ((s i • (1 : Matrix (Fin 2) (Fin 2) ℝ) - X.SOO).det)⁻¹ ≠ 0 :=
    inv_ne_zero (probe_invertible _ X.open_pd _ (hs i).le).ne_zero
  rw [ReversibleCTMC.VO, resolvent_det]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hne) ?_) (hd 0)) (hd 1)
  rw [hA, hu, Twins.rotated.1]
  norm_num [twinR, twinE1, twinVecA, mulVec, dotProduct, Fin.sum_univ_two]

public theorem thm_2_7_proof :
    twinA' 0 1 = 59 / 169 ∧ twinA' 1 0 = 59 / 169 ∧
    twinR *ᵥ twinVecA = ![7 / 26, 17 / 26] ∧
    twinE2 *ᵥ (twinR *ᵥ twinVecA) = twinR *ᵥ (twinE1 *ᵥ twinVecA) ∧
    ∃ X1 X2 : ReversibleCTMC (Fin 2) (Fin 2),
      X1.Q = unsymmetrize twinS1 twinSqrtPi1 ∧ X2.Q = unsymmetrize twinS2 twinSqrtPi2 ∧
      (∀ i, X1.pi i = twinSqrtPi1 i ^ 2) ∧ (∀ i, X2.pi i = twinSqrtPi2 i ^ 2) ∧
      X1.S = twinS1 ∧ X2.S = twinS2 ∧
      X1.gatewayRank = 1 ∧ X2.gatewayRank = 2 ∧
      (∀ t : ℝ, 0 < t → X1.fO t = X2.fO t) ∧ (∀ t : ℝ, 0 < t → X1.fC t = X2.fC t) ∧
      ∀ s : Fin 2 → ℝ, (∀ a, 0 < s a) → s 0 ≠ s 1 →
        X1.covOO (X1.VO s) = 0 ∧ (X2.covOO (X2.VO s)).rank = 1 := by
  obtain ⟨ha, hv, hu, hR⟩ := Twins.rotated
  obtain ⟨X, hxq, hxp, hxs, hxr⟩ := Twins.first
  obtain ⟨Y, hyq, hyp, hys, hyr⟩ := Twins.second
  have hxo : X.SOO = twinA := by rw [ReversibleCTMC.SOO, hxs]; rfl
  have hxc : X.SCC = twinA := by rw [ReversibleCTMC.SCC, hxs]; rfl
  have hyo : Y.SOO = twinA' := by rw [ReversibleCTMC.SOO, hys]; rfl
  have hyc : Y.SCC = twinA' := by rw [ReversibleCTMC.SCC, hys]; rfl
  have hxe : X.SOC = twinE1 := by rw [ReversibleCTMC.SOC, hxs]; rfl
  have hye : Y.SOC = twinE2 := by rw [ReversibleCTMC.SOC, hys]; rfl
  have xa : X.aO = twinVecA := funext fun i => congrFun hxr (Sum.inl i)
  have xb : X.aC = twinVecA := funext fun i => congrFun hxr (Sum.inr i)
  have ya : Y.aO = twinR *ᵥ twinVecA := funext fun i => congrFun hyr (Sum.inl i)
  have yb : Y.aC = twinR *ᵥ twinVecA := funext fun i => congrFun hyr (Sum.inr i)
  have hxu : X.uO = twinE1 *ᵥ twinVecA := by
    rw [ReversibleCTMC.uO, hxe, xb]
  have hyu : Y.uO = twinR *ᵥ (twinE1 *ᵥ twinVecA) := by
    rw [ReversibleCTMC.uO, hye, yb, hu]
  have hxu' : X.uC = X.uO := by
    rw [ReversibleCTMC.uC, ReversibleCTMC.SCO, hxs, hxu]
    rw [xa]
    rfl
  have hyu' : Y.uC = Y.uO := by
    rw [ReversibleCTMC.uC, ReversibleCTMC.SCO, hys, hyu, ← hu]
    rw [ya]
    rfl
  have hj : Y.J = X.J := by
    rw [X.J_eq, Y.J_eq, hxu, hyu]
    rw [xa, ya]
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec twinVecA, hR, one_mulVec]
  have rx : X.gatewayRank = 1 := by rw [← X.SOC_rank, hxe, first_rank]
  have ry : Y.gatewayRank = 2 := by rw [← Y.SOC_rank, hye, second_rank]
  refine ⟨by rw [ha]; rfl, by rw [ha]; rfl, hv, hu, X, Y, hxq, hyq, hxp, hyp, hxs, hys,
    rx, ry, ?_, ?_, ?_⟩
  · intro t _
    rw [ReversibleCTMC.fO, ReversibleCTMC.fO, hj, hxo, hyo, hxu, hyu, twinA',
      rotate_density _ _ _ _ hR]
  · intro t _
    rw [ReversibleCTMC.fC, ReversibleCTMC.fC, hj, hxc, hyc, hxu', hyu', hxu, hyu, twinA',
      rotate_density _ _ _ _ hR]
  · intro s hs hne
    constructor
    · exact rank_one_kernel X.KOO _ _ _ _ X.J_pos.ne' X.J_eq.symm X.KOO_flux
        (real_symm X.KOO_psd) (by rw [X.KOO_rank, rx])
    · have he : (Y.covOO (Y.VO s)).rank + 1 = Y.KOO.rank :=
        kernel_rank_exact Y.KOO _ _ _ _ Y.J_pos.ne' Y.J_eq.symm Y.KOO_flux
          (real_symm Y.KOO_psd) (second_probes Y hyo hyu s hs hne)
      rw [Y.KOO_rank, ry] at he
      omega

end
end GatingSDP
