-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Proofs.Discrete

/-! # Time reversal, cross rank, dual witnesses and compression -/

open Matrix
namespace GatingSDP

public theorem positive_trace_product {n : Type*} [Fintype n] [DecidableEq n]
    (Y K : Matrix n n ℝ) (hy : Y.PosSemidef) (hk : K.PosSemidef) : 0 ≤ (Y * K).trace := by
  let U := hy.1.eigenvectorUnitary.val
  have hd : Y = U * diagonal hy.1.eigenvalues * Uᵀ := by
    simpa only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using
      hy.1.spectral_theorem
  have hp := sandwich_psd Uᵀ K hk
  rw [transpose_transpose] at hp
  rw [hd, Matrix.mul_assoc _ Uᵀ K, Matrix.mul_assoc, trace_mul_comm,
      Matrix.mul_assoc (diagonal _) (Uᵀ * K) U]
  exact Finset.sum_nonneg fun i _ => by
    rw [diag_apply, diagonal_mul]
    exact mul_nonneg (hy.eigenvalues_nonneg i) hp.diag_nonneg

namespace ReversibleCTMC
variable {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C]

public theorem thm_2_5_1_symm_proof (X : ReversibleCTMC O C) {m k : ℕ} (V : Matrix (Fin m) O ℝ)
    (W : Matrix (Fin k) C ℝ) (h : ℝ) :
    X.GOC V W = (X.GCO W V)ᵀ ∧ X.covOC V W = (X.covCO W V)ᵀ ∧
    X.GOCDT h V W = (X.GCODT h W V)ᵀ ∧ X.covOCDT h V W = (X.covCODT h W V)ᵀ := by
  have hc : X.GOC V W = (X.GCO W V)ᵀ := by
    rw [GCO, GOC, X.SCO_eq, transpose_smul, transpose_mul, transpose_mul, transpose_transpose,
      transpose_transpose, Matrix.mul_assoc]
  have hd : X.GOCDT h V W = (X.GCODT h W V)ᵀ := by
    rw [GCODT, GOCDT, X.MCO_eq, transpose_smul, transpose_mul, transpose_mul, transpose_transpose,
      transpose_transpose, Matrix.mul_assoc]
  exact ⟨hc, by rw [covOC, covCO, transpose_sub, transpose_vecMulVec, hc],
    hd, by rw [covOCDT, covCODT, transpose_sub, transpose_vecMulVec, hd]⟩


public theorem cross_ct [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) {m k : ℕ}
    (V : Matrix (Fin m) O ℝ) (W : Matrix (Fin k) C ℝ) :
    (X.covOC V W).rank + 1 ≤ X.gatewayRank := by
  rw [covOC, GOC, muO, muC, uO, uC, X.SCO_eq, ← X.SOC_rank]
  exact cross_bound _ _ _ _ _ _ X.J_pos.ne' X.J_eq.symm

public theorem thm_2_5_1_rank_proof [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) {m k : ℕ}
    (V : Matrix (Fin m) O ℝ) (W : Matrix (Fin k) C ℝ) (h : ℝ) (hh : 0 < h) :
    (X.covOC V W).rank ≤ X.gatewayRank - 1 ∧ (X.covOCDT h V W).rank ≤ (X.POC h).rank - 1 := by
  refine ⟨Nat.le_sub_one_of_lt (X.cross_ct V W), ?_⟩
  rw [covOCDT, GOCDT, muODT, muCDT, uODT, uCDT, X.MCO_eq, ← X.rank_DT]
  exact Nat.le_sub_one_of_lt (cross_bound _ _ _ _ _ _ (X.JDT_pos h hh).ne' (X.JDT_eq h).symm)


public theorem thm_2_5_1_oneway_proof [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) {m k : ℕ}
    (s : Fin m → ℝ) (_hs : ∀ a, 0 ≤ s a) (s' : Fin k → ℝ) (_hs' : ∀ b, 0 ≤ s' b) :
    (X.gatewayRank = 1 → X.covOO (X.VO s) = 0 ∧ X.covCC (X.VC s') = 0 ∧
      X.covOC (X.VO s) (X.VC s') = 0) ∧
    ∀ r : ℕ, X.gatewayRank ≤ r → (X.covOO (X.VO s)).rank ≤ r - 1 := by
  have hr := (X.covariance_bounds (X.VO s)).2.2
  constructor
  · intro h
    have hoc := X.cross_ct (X.VO s) (X.VC s')
    have hka : X.KCC *ᵥ X.aC = X.uC := by
      rw [KCC, ← mulVec_mulVec, ← mulVec_mulVec, ← uO, X.inv_open]
      rfl
    have hkr : X.KCC.rank = X.gatewayRank := by
      rw [KCC, ← show X.SCOᵀ = X.SOC by rw [X.SCO_eq, transpose_transpose],
        sandwich_rank _ _ X.open_pd.inv, X.SCO_eq, rank_transpose, X.SOC_rank]
    have hkp : X.KCC.PosSemidef := by
      rw [KCC, ← show X.SCOᵀ = X.SOC by rw [X.SCO_eq, transpose_transpose]]
      exact sandwich_psd _ _ X.open_pd.inv.posSemidef
    have hcc : (X.covCC (X.VC s')).rank + 1 ≤ X.KCC.rank :=
      (kernel_center _ (X.VC s') _ _ _ hkp X.J_pos hka X.J_eq_C.symm).2.2
    exact ⟨matrix_zero_of_rank_zero _ (by omega), matrix_zero_of_rank_zero _ (by omega),
      matrix_zero_of_rank_zero _ (by omega)⟩
  · intro r h
    omega


public theorem thm_2_5_2_proof [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) {m : ℕ}
    (Y : Matrix (Fin m) (Fin m) ℝ) (hY : Y.PosSemidef) (V : Matrix (Fin m) O ℝ) (h : ℝ)
    (hh : 0 < h) :
    0 ≤ (Y * X.covOO V).trace ∧ 0 ≤ (Y * X.covOODT h V).trace := by
  exact ⟨positive_trace_product _ _ hY (X.covariance_bounds V).2.1,
    positive_trace_product _ _ hY (X.dt_bounds h hh V).1⟩


end ReversibleCTMC

public theorem thm_2_5_3_compress_proof {m k : ℕ} (hk : 1 ≤ k) (U : Matrix (Fin m) (Fin k) ℝ)
    (_hU : Uᵀ * U = 1) (Cm : Matrix (Fin m) (Fin m) ℝ) (hC : Cm.PosSemidef) (hr : Cm.rank ≤ k - 1) :
    (Uᵀ * Cm * U).PosSemidef ∧ ∃ v : Fin k → ℝ, v ≠ 0 ∧ (Uᵀ * Cm * U) *ᵥ v = 0 := by
  have hp := sandwich_psd Uᵀ Cm hC
  rw [transpose_transpose] at hp
  refine ⟨hp, ?_⟩
  by_contra! hn
  have hpd : (Uᵀ * Cm * U).PosDef := by
    refine hp.posDef_iff_mulVec_injective.mpr ?_
    intro x y he
    by_contra hne
    exact hn (x - y) (sub_ne_zero.mpr hne) (by rw [mulVec_sub, he, sub_self])
  have hh := compress_rank Cm U hpd
  rw [Fintype.card_fin] at hh
  omega


namespace ReversibleCTMC
variable {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C]

public theorem thm_2_5_3_certificate_proof [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) {m k : ℕ}
    (U : Matrix (Fin m) (Fin k) ℝ) (_hU : Uᵀ * U = 1) (V : Matrix (Fin m) O ℝ) (h : ℝ)
    (hh : 0 < h) :
    ((Uᵀ * X.covOO V * U).PosDef → k + 1 ≤ X.gatewayRank) ∧
    ((Uᵀ * X.covOODT h V * U).PosDef →
      k + 1 ≤ X.gatewayRankDT h ∧ k + 1 ≤ min (Fintype.card O) (Fintype.card C)) := by
  constructor
  · intro hp
    have hh' := compress_rank _ _ hp
    rw [Fintype.card_fin] at hh'
    exact (Nat.add_le_add_right hh' 1).trans (X.covariance_bounds V).2.2
  · intro hp
    have hh' := compress_rank _ _ hp
    rw [Fintype.card_fin] at hh'
    have h1 := (Nat.add_le_add_right hh' 1).trans (X.dt_bounds h hh V).2
    exact ⟨h1, h1.trans (X.dt_size h)⟩

end ReversibleCTMC
end GatingSDP
