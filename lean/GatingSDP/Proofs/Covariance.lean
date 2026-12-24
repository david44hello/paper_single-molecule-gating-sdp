-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Proofs.Flux
public import GatingSDP.Proofs.Kernel

/-! # Consecutive dwell covariances and unconditional masking -/

open Matrix
namespace GatingSDP.ReversibleCTMC
noncomputable section

variable {O C : Type*} [Fintype O] [Fintype C] (X : ReversibleCTMC O C)

variable [DecidableEq C] [Nonempty O]

public theorem KOO_psd : X.KOO.PosSemidef := by
  rw [KOO, X.SCO_eq]
  exact sandwich_psd _ _ X.closed_pd.inv.posSemidef

variable [DecidableEq O]

public theorem KOO_rank : X.KOO.rank = X.gatewayRank := by
  rw [KOO, X.SCO_eq, sandwich_rank _ _ X.closed_pd.inv, X.SOC_rank]

omit [DecidableEq O] in
public theorem KOO_flux : X.KOO *ᵥ X.aO = X.uO := by
  rw [KOO, ← mulVec_mulVec, ← mulVec_mulVec, ← uC, X.inv_closed]
  rfl

variable [Nonempty C]

public theorem covariance_bounds {m : ℕ} (V : Matrix (Fin m) O ℝ) :
    X.covOO V = X.J⁻¹ • (V * (X.KOO - X.J⁻¹ • vecMulVec (X.KOO *ᵥ X.aO)
      (X.KOO *ᵥ X.aO)) * Vᵀ) ∧
    (X.covOO V).PosSemidef ∧ (X.covOO V).rank + 1 ≤ X.gatewayRank := by
  rw [← X.KOO_rank]
  exact kernel_center _ _ _ _ _ X.KOO_psd X.J_pos X.KOO_flux X.J_eq.symm

public theorem thm_2_4_1_proof (X : ReversibleCTMC O C) {m : ℕ} (s : Fin m → ℝ)
    (_hs : ∀ a, 0 ≤ s a) :
    X.KOO *ᵥ X.aO = X.uO ∧ X.aO ⬝ᵥ (X.KOO *ᵥ X.aO) = X.J ∧ X.KOO.rank = X.gatewayRank ∧
    X.covOO (X.VO s) = X.J⁻¹ • (X.VO s * (X.KOO - X.J⁻¹ • vecMulVec (X.KOO *ᵥ X.aO)
      (X.KOO *ᵥ X.aO)) * (X.VO s)ᵀ) ∧
    (X.covOO (X.VO s)).PosSemidef ∧ (X.covOO (X.VO s)).rank ≤ X.gatewayRank - 1 := by
  obtain ⟨he, hp, hr⟩ := X.covariance_bounds (X.VO s)
  exact ⟨X.KOO_flux, by rw [X.KOO_flux, ← X.J_eq], X.KOO_rank, he, hp, by omega⟩

public theorem thm_2_4_2_masked_proof (X : ReversibleCTMC O C) (t0 : ℝ) (_ht0 : 0 ≤ t0)
    {m : ℕ} (s : Fin m → ℝ) (_hs : ∀ a, 0 ≤ s a) :
    X.covOO (X.VOt t0 s) = X.J⁻¹ • (X.VOt t0 s * (X.KOO - X.J⁻¹ • vecMulVec (X.KOO *ᵥ X.aO)
      (X.KOO *ᵥ X.aO)) * (X.VOt t0 s)ᵀ) ∧
    (X.covOO (X.VOt t0 s)).PosSemidef ∧ (X.covOO (X.VOt t0 s)).rank ≤ X.gatewayRank - 1 := by
  obtain ⟨he, hp, hr⟩ := X.covariance_bounds (X.VOt t0 s)
  exact ⟨he, hp, by omega⟩


end
end GatingSDP.ReversibleCTMC
