-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Defs.Formulas
public import GatingSDP.Proofs.DensityLinks
public import GatingSDP.Proofs.RunLaw
public import GatingSDP.Proofs.BoxLaw
import all GatingSDP.Proofs.DensityLinks

/-!
# Means and covariances of dwells and runs as matrix formulas

The integrals of the masked probes against the densities, and the covariances of the frames, are the
matrix expressions `muO`, `GOO`, `covOO`, `GOC`, `covCC`, `covOODT`, `covBox`.
-/

@[expose] public section

namespace GatingSDP

open Matrix MeasureTheory ProbabilityTheory

/-! ### Removing the mask -/

/-- The mask `𝟙{t ≥ t₀}` moves the lower limit of an integral from `0` to `t₀`. -/
private theorem integral_mask (t0 : ℝ) (ht0 : 0 ≤ t0) (s : ℝ) (g : ℝ → ℝ) :
    (∫ t in Set.Ioi 0, expProbe t0 s t * g t) =
      ∫ t in Set.Ici t0, Real.exp (-s * (t - t0)) * g t := by
  have hi : (fun t => expProbe t0 s t * g t) =
      (Set.Ici t0).indicator fun t => Real.exp (-s * (t - t0)) * g t := by
    funext t
    by_cases ht : t0 ≤ t
    · simp [expProbe, ht]
    · simp [expProbe, ht]
  have hset : (Set.Ioi 0 ∩ Set.Ici t0 : Set ℝ) =ᵐ[volume] Set.Ici t0 := by
    have hc : (Set.Ioi 0 ∩ Set.Ici t0 : Set ℝ) =ᵐ[volume] (Set.Ici 0 ∩ Set.Ici t0 : Set ℝ) :=
      Ioi_ae_eq_Ici.inter (ae_eq_refl _)
    rwa [Set.inter_eq_right.mpr (Set.Ici_subset_Ici.mpr ht0)] at hc
  rw [hi, setIntegral_indicator measurableSet_Ici, setIntegral_congr_set hset]

/-- Without a mask the probe is the exponential `e^{−s t}`. -/
private theorem integral_no_mask (s : ℝ) (g : ℝ → ℝ) :
    (∫ t in Set.Ioi 0, expProbe 0 s t * g t) = ∫ t in Set.Ioi 0, Real.exp (-s * t) * g t := by
  rw [integral_mask 0 le_rfl, integral_Ici_eq_integral_Ioi]
  simp only [sub_zero]

namespace ReversibleCTMC

variable {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C] [Nonempty O]
  [Nonempty C] {Ω : Type*} [MeasurableSpace Ω]

/-- Means of the masked probes of an open dwell. -/
theorem meanOf_fO (X : ReversibleCTMC O C) (t0 : ℝ) (ht0 : 0 ≤ t0) {m : ℕ} (s : Fin m → ℝ)
    (hs : ∀ a, 0 ≤ s a) : meanOf X.fO (fun a => expProbe t0 (s a)) = X.muO (X.VOt t0 s) := by
  funext a
  rw [meanOf, integral_mask t0 ht0]
  exact (X.masked_mean t0 s hs a).symm

/-- Second moments of the masked probes of two successive open dwells, with two probe grids. -/
theorem gramTriple_fOCO (X : ReversibleCTMC O C) (t0 : ℝ) (ht0 : 0 ≤ t0) {m k : ℕ} (s : Fin m → ℝ)
    (hs : ∀ a, 0 ≤ s a) (r : Fin k → ℝ) (hr : ∀ b, 0 ≤ r b) :
    gramTriple X.fOCO (fun a => expProbe t0 (s a)) (fun b => expProbe t0 (r b)) =
      X.J⁻¹ • (X.VOt t0 s * X.KOO * (X.VOt t0 r)ᵀ) := by
  ext a b
  have hg := X.pair_gram t0 (s a) (r b) (hs a) (hr b)
  simp only [mul_assoc, integral_const_mul] at hg
  simp only [gramTriple, Matrix.of_apply, mul_assoc, integral_const_mul, integral_mask t0 ht0]
  rw [hg, dotProduct_mulVec]
  rfl

/-- Covariance of the masked probes of two successive open dwells. For `t₀ = 0` the probe matrix is
`VO s`. -/
theorem covTriple_open (X : ReversibleCTMC O C) (t0 : ℝ) (ht0 : 0 ≤ t0) {m : ℕ} (s : Fin m → ℝ)
    (hs : ∀ a, 0 ≤ s a) :
    covTriple X.fO X.fOCO (fun a => expProbe t0 (s a)) = X.covOO (X.VOt t0 s) ∧
      X.VOt 0 s = X.VO s := by
  refine ⟨?_, ?_⟩
  · rw [covTriple, X.meanOf_fO t0 ht0 s hs, X.gramTriple_fOCO t0 ht0 s hs s hs]
    rfl
  · simp only [VOt, VO, zero_smul, NormedSpace.exp_zero, vecMul_one]

/-- The same for closed dwells, without a mask. -/
theorem covTriple_closed (X : ReversibleCTMC O C) {m : ℕ} (s : Fin m → ℝ) (hs : ∀ a, 0 ≤ s a) :
    meanOf X.fC (fun a => expProbe 0 (s a)) = X.muC (X.VC s) ∧
      covTriple X.fC X.fCOC (fun a => expProbe 0 (s a)) = X.covCC (X.VC s) := by
  obtain ⟨-, -, -, hm, hg⟩ := X.thm_2_5_1_laplace_proof s hs s hs
  have hmean : meanOf X.fC (fun a => expProbe 0 (s a)) = X.muC (X.VC s) := by
    funext a
    rw [meanOf, integral_no_mask]
    exact (hm a).symm
  refine ⟨hmean, ?_⟩
  rw [covTriple, hmean, covCC]
  congr 1
  ext a b
  rw [hg a b]
  simp only [gramTriple, Matrix.of_apply, mul_assoc, integral_const_mul, integral_no_mask]

/-- Cross moments of neighbouring dwells. -/
theorem gramPair_links (X : ReversibleCTMC O C) {m k : ℕ} (s : Fin m → ℝ) (hs : ∀ a, 0 ≤ s a)
    (s' : Fin k → ℝ) (hs' : ∀ b, 0 ≤ s' b) :
    gramPair X.fOC (fun a => expProbe 0 (s a)) (fun b => expProbe 0 (s' b)) =
        X.GOC (X.VO s) (X.VC s') ∧
      gramPair X.fCO (fun b => expProbe 0 (s' b)) (fun a => expProbe 0 (s a)) =
        X.GCO (X.VC s') (X.VO s) := by
  obtain ⟨-, ho, hc, -⟩ := X.thm_2_5_1_laplace_proof s hs s' hs'
  refine ⟨?_, ?_⟩
  · ext a b
    rw [ho a b]
    simp only [gramPair, Matrix.of_apply, mul_assoc, integral_const_mul, integral_no_mask]
  · ext b a
    rw [hc b a]
    simp only [gramPair, Matrix.of_apply, mul_assoc, integral_const_mul, integral_no_mask]

/-- Covariances of the frames, given an entry and given the box event. -/
theorem covRuns_links (X : ReversibleCTMC O C) {Pr : Measure Ω} {ξ : ℝ → Ω → O ⊕ C}
    (hξ : X.IsStationaryChain Pr ξ) (h : ℝ) (hh : 0 < h) (s n0 : ℕ) (hn0 : 1 ≤ n0) {m : ℕ}
    (z : Fin m → ℝ) (hz : ∀ a, 0 < z a ∧ z a ≤ 1) :
    covRuns Pr (frames ξ h) s {ω | OpenEntry (frames ξ h ω) s} (fun a => probe n0 (z a)) =
        X.covOODT h (X.VODT h n0 z) ∧
      ∀ LO LC : ℕ, 1 ≤ LO → 1 ≤ LC →
        covRuns Pr (frames ξ h) s {ω | BoxOCO (frames ξ h ω) s LO LC} (fun a => probe n0 (z a)) =
          X.covBox h n0 LO LC z := by
  refine ⟨?_, fun LO LC hLO hLC => ?_⟩
  · ext a b
    exact (X.thm_2_4_3_covariance_proof hξ h hh s n0 hn0 z hz a b).2.2
  · ext a b
    exact (X.thm_2_4_4_box_law_proof hξ h hh s n0 LO LC hn0 hLO hLC z a b).2.2.2.2

end ReversibleCTMC

end GatingSDP
