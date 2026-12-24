-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Proofs.AverageLinks
public import GatingSDP.Proofs.DwellLaw
public import GatingSDP.Proofs.Certificates
public import GatingSDP.Proofs.Examples
public import GatingSDP.Proofs.PsdProgram
public import GatingSDP.Proofs.AngleSweep
public import GatingSDP.Proofs.Discrete
public import GatingSDP.Proofs.SmallEstimate
public import GatingSDP.Proofs.Twins
public import Mathlib.Analysis.Asymptotics.Theta
import all GatingSDP.Proofs.RunLaw

/-!
# Theorems 2.5, 2.6 and 2.7
-/

@[expose] public section

namespace GatingSDP

open Matrix MeasureTheory ProbabilityTheory Asymptotics Filter Topology

universe u

namespace ReversibleCTMC

variable {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C] [Nonempty O]
  [Nonempty C] {Ω : Type*} [MeasurableSpace Ω]

/-- The mean of the product of the probes of an open run and the closed run after it, given an open
entry, is the mean for a closed run and the open run after it, given a closed entry. -/
private theorem probe_products (X : ReversibleCTMC O C) {Pr : Measure Ω} {ξ : ℝ → Ω → O ⊕ C}
    (hξ : X.IsStationaryChain Pr ξ) (h : ℝ) (hh : 0 < h) (s n0 : ℕ) (hn0 : 1 ≤ n0) {z w : ℝ}
    (hz : 0 ≤ z ∧ z ≤ 1) (hw : 0 ≤ w ∧ w ≤ 1) :
    ∫ ω, probe n0 z (runO (frames ξ h ω) s) * probe 1 w (runOC (frames ξ h ω) s)
        ∂Pr[|{ω | OpenEntry (frames ξ h ω) s}] =
      ∫ ω, probe 1 w (runC (frames ξ h ω) s) * probe n0 z (runCO (frames ξ h ω) s)
        ∂Pr[|{ω | ClosedEntry (frames ξ h ω) s}] := by
  have := hξ.isProbabilityMeasure
  obtain ⟨hE, hE', hO, hOC, -, hC, hCO⟩ := hξ.measurable_runs h hh.le s
  have hJ := X.JDT_pos h hh
  obtain ⟨hEr, hEr'⟩ := hξ.entry_prob h hh s
  have := cond_prob (hEr ▸ hJ)
  have := cond_prob (hEr' ▸ hJ)
  obtain ⟨hA, hA'⟩ := X.MOO_strict h hh
  obtain ⟨hB, hB'⟩ := X.MCC_strict h hh
  have hinvA : (1 - X.MOO h)⁻¹ *ᵥ X.uODT h = X.aO := by
    rw [X.uODT_eq, mulVec_mulVec, Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp hA'.isUnit), one_mulVec]
  have hinvB : (1 - X.MCC h)⁻¹ *ᵥ X.uCDT h = X.aC := by
    rw [X.uCDT_eq, mulVec_mulVec, Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp hB'.isUnit), one_mulVec]
  -- the transpose of the form for one order of the runs is the form for the other order
  have hflip (F : Matrix O O ℝ) (G : Matrix C C ℝ) (hF : Fᵀ = F) (hG : Gᵀ = G) :
      X.uCDT h ⬝ᵥ ((G * X.MCO h * F) *ᵥ X.uODT h) =
        X.uODT h ⬝ᵥ ((F * X.MOC h * G) *ᵥ X.uCDT h) := by
    rw [X.MCO_eq, dotProduct_mulVec, ← mulVec_transpose, transpose_mul, transpose_mul, hF, hG,
      transpose_transpose, dotProduct_comm, Matrix.mul_assoc]
  have h1 : (X.JDT h)⁻¹ * (X.uODT h ⬝ᵥ (((1 - X.MOO h)⁻¹ * X.MOC h * (1 - X.MCC h)⁻¹) *ᵥ
      X.uCDT h)) = 1 := by
    have hu : X.MOC h *ᵥ X.aC = X.uODT h := rfl
    rw [← mulVec_mulVec, hinvB, ← mulVec_mulVec, hu, hinvA, dotProduct_comm, ← X.JDT_eq,
      inv_mul_cancel₀ hJ.ne']
  have h1' := h1
  rw [← hflip _ _ (series_symm hA (hasSum_one hA hA')) (series_symm hB (hasSum_one hB hB'))] at h1'
  have hF := hasSum_probe hA hA' hz hn0
  have hG := hasSum_probe hB hB' hw le_rfl
  have key := pair_integral hO hOC hA hA' hB hB' h1 (fun i j => by
      rw [cond_real Pr hE, hEr]
      exact congrArg _ (hξ.run_prob_OC h hh s (i + 1) (j + 1) (Nat.le_add_left 1 i)
        (Nat.le_add_left 1 j)))
    (probe_bound n0 hz) (probe_bound 1 hw) hF hG
  have key' := pair_integral hC hCO hB hB' hA hA' h1' (fun i j => by
      rw [cond_real Pr hE', hEr']
      exact congrArg _ (hξ.run_prob_CO h hh s (i + 1) (j + 1) (Nat.le_add_left 1 i)
        (Nat.le_add_left 1 j)))
    (probe_bound 1 hw) (probe_bound n0 hz) hG hF
  rw [key, key', hflip _ _ (series_symm hA hF) (series_symm hB hG)]

/-- **Theorem 2.5(1)**, the joint densities of an open dwell and the closed dwell after it, of a
closed dwell and the open dwell after it, and of closed, open, closed, as in Theorem 2.4. -/
theorem theorem_2_5_density_proof (X : ReversibleCTMC O C) {Pr : Measure Ω} {ξ : ℝ → Ω → O ⊕ C}
    (hξ : X.IsStationaryChain Pr ξ) (s t1 t2 t3 : ℝ) (hs : 0 ≤ s) (ht1 : 0 ≤ t1) (ht2 : 0 ≤ t2)
    (ht3 : 0 ≤ t3) :
    let a := fun p : ℝ × ℝ => s + p.1
    let b := fun p : ℝ × ℝ => a p + t1 + p.2
    let c := fun p : ℝ × ℝ => b p + t2 + p.2
    Tendsto (fun p => Pr.real (ClosedAt ξ s ∩ OpenOn ξ (a p) (a p + t1) ∩
      ClosedOn ξ (b p) (b p + t2) ∩ OpenAt ξ (c p)) / Pr.real (ClosedAt ξ s ∩ OpenAt ξ (a p)) /
        p.2 ^ 2) (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (X.fOC t1 t2)) ∧
    Tendsto (fun p => Pr.real (OpenAt ξ s ∩ ClosedOn ξ (a p) (a p + t1) ∩
      OpenOn ξ (b p) (b p + t2) ∩ ClosedAt ξ (c p)) / Pr.real (OpenAt ξ s ∩ ClosedAt ξ (a p)) /
        p.2 ^ 2) (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (X.fCO t1 t2)) ∧
    Tendsto (fun p => Pr.real (OpenAt ξ s ∩ ClosedOn ξ (a p) (a p + t1) ∩
      OpenOn ξ (b p) (b p + t2) ∩ ClosedOn ξ (c p) (c p + t3) ∩ OpenAt ξ (c p + t3 + p.2)) /
        Pr.real (OpenAt ξ s ∩ ClosedAt ξ (a p)) / p.2 ^ 3) (𝓝[>] 0 ×ˢ 𝓝[>] 0)
          (𝓝 (X.fCOC t1 t2 t3)) := by
  intro a b c
  exact X.sec_2_1_joint_density_closed_proof hξ s t1 t2 t3 hs ht1 ht2 ht3

/-- **Theorem 2.5(1)**, continuous time, probes `e^{−s t}`: `G_OC = G_COᵀ`, `C_OC = C_COᵀ`,
`rank C_OC ≤ r_gw − 1`; `r_gw = 1` gives `C_OO = C_CC = C_OC = 0`, and `r_gw ≤ k` gives
`rank C_OO ≤ k − 1`. -/
theorem theorem_2_5_1_proof (X : ReversibleCTMC O C) {m k : ℕ} (s : Fin m → ℝ) (hs : ∀ a, 0 ≤ s a)
    (s' : Fin k → ℝ) (hs' : ∀ b, 0 ≤ s' b) :
    let φ := fun a => expProbe 0 (s a)
    let χ := fun b => expProbe 0 (s' b)
    let cOC := gramPair X.fOC φ χ - vecMulVec (meanOf X.fO φ) (meanOf X.fC χ)
    let cCO := gramPair X.fCO χ φ - vecMulVec (meanOf X.fC χ) (meanOf X.fO φ)
    gramPair X.fOC φ χ = (gramPair X.fCO χ φ)ᵀ ∧ cOC = cCOᵀ ∧ cOC.rank + 1 ≤ X.gatewayRank ∧
    (X.gatewayRank = 1 → covTriple X.fO X.fOCO φ = 0 ∧ covTriple X.fC X.fCOC χ = 0 ∧ cOC = 0) ∧
    ∀ r, X.gatewayRank ≤ r → (covTriple X.fO X.fOCO φ).rank ≤ r - 1 := by
  intro φ χ cOC cCO
  obtain ⟨hoc, hco⟩ := X.gramPair_links s hs s' hs'
  obtain ⟨hcov, hV⟩ := X.covTriple_open 0 le_rfl s hs
  have hmO := X.meanOf_fO 0 le_rfl s hs
  rw [hV] at hcov hmO
  obtain ⟨hmC, hcC⟩ := X.covTriple_closed s' hs'
  have hO : covTriple X.fO X.fOCO φ = X.covOO (X.VO s) := hcov
  have hC : covTriple X.fC X.fCOC χ = X.covCC (X.VC s') := hcC
  have h1 : cOC = X.covOC (X.VO s) (X.VC s') := by
    simp only [cOC, φ, χ, hoc, hmO, hmC, covOC]
  have h2 : cCO = X.covCO (X.VC s') (X.VO s) := by
    simp only [cCO, φ, χ, hco, hmO, hmC, covCO]
  obtain ⟨hG, hc, -, -⟩ := X.thm_2_5_1_symm_proof (X.VO s) (X.VC s') 0
  obtain ⟨hone, hr⟩ := X.thm_2_5_1_oneway_proof s hs s' hs'
  rw [h1, h2, hO, hC]
  exact ⟨hoc.trans (hG.trans (congrArg _ hco.symm)), hc, X.cross_ct _ _, hone, hr⟩

/-- **Theorem 2.5(1)**, the frames at step `h > 0`: `G_OC = G_COᵀ` and `C_OC = C_COᵀ` for an open run
and the closed run after it, and a closed run and the open run after it, with
`rank C_OC ≤ rank P_OC − 1`. -/
theorem theorem_2_5_1_frames_proof (X : ReversibleCTMC O C) {Pr : Measure Ω} {ξ : ℝ → Ω → O ⊕ C}
    (hξ : X.IsStationaryChain Pr ξ) (h : ℝ) (hh : 0 < h) (s n0 : ℕ) (hn0 : 1 ≤ n0) {m k : ℕ}
    (z : Fin m → ℝ) (hz : ∀ a, 0 < z a ∧ z a ≤ 1) (w : Fin k → ℝ) (hw : ∀ b, 0 < w b ∧ w b ≤ 1) :
    let y := frames ξ h
    let f := fun a ω => probe n0 (z a) (runO (y ω) s)
    let g := fun b ω => probe 1 (w b) (runOC (y ω) s)
    let g' := fun b ω => probe 1 (w b) (runC (y ω) s)
    let f' := fun a ω => probe n0 (z a) (runCO (y ω) s)
    let cOC : Matrix (Fin m) (Fin k) ℝ :=
      Matrix.of fun a b => cov[f a, g b; Pr[|{ω | OpenEntry (y ω) s}]]
    let cCO : Matrix (Fin k) (Fin m) ℝ :=
      Matrix.of fun b a => cov[g' b, f' a; Pr[|{ω | ClosedEntry (y ω) s}]]
    (∀ a b, ∫ ω, f a ω * g b ω ∂Pr[|{ω | OpenEntry (y ω) s}] =
      ∫ ω, g' b ω * f' a ω ∂Pr[|{ω | ClosedEntry (y ω) s}]) ∧
    cOC = cCOᵀ ∧ cOC.rank + 1 ≤ (X.POC h).rank := by
  intro y f g g' f' cOC cCO
  have h1 : cOC = X.covOCDT h (X.VODT h n0 z) (X.VCDT h w) := by
    ext a b
    exact (X.thm_2_5_1_covariance_proof hξ h hh s n0 hn0 z hz w hw a b).1
  have h2 : cCO = X.covCODT h (X.VCDT h w) (X.VODT h n0 z) := by
    ext b a
    exact (X.thm_2_5_1_covariance_proof hξ h hh s n0 hn0 z hz w hw a b).2
  refine ⟨fun a b => X.probe_products hξ h hh s n0 hn0 ⟨(hz a).1.le, (hz a).2⟩
    ⟨(hw b).1.le, (hw b).2⟩, ?_, ?_⟩
  · rw [h1, h2]
    exact (X.thm_2_5_1_symm_proof _ _ h).2.2.2
  · have hr := (X.thm_2_5_1_rank_proof (X.VODT h n0 z) (X.VCDT h w) h hh).2
    have h3 := (X.dt_bounds h hh (X.VODT h n0 z)).2
    rw [X.rank_DT] at h3
    rw [h1]
    omega

/-- **Theorem 2.5(1)**, the converse fails: the symmetric 4-state cycle has `r_gw = 2`, but all dwell
covariances vanish. -/
theorem theorem_2_5_1_cycle_proof :
    ∃ X : ReversibleCTMC (Fin 2) (Fin 2), X.Q = cycle4Q ∧ X.gatewayRank = 2 ∧
      ∀ (m : ℕ) (s : Fin m → ℝ), (∀ a, 0 ≤ s a) →
        let φ := fun a => expProbe 0 (s a)
        covTriple X.fO X.fOCO φ = 0 ∧ covTriple X.fC X.fCOC φ = 0 ∧
        gramPair X.fOC φ φ = vecMulVec (meanOf X.fO φ) (meanOf X.fC φ) := by
  obtain ⟨X, hQ, hr, hX⟩ := thm_2_5_1_cycle_proof
  refine ⟨X, hQ, hr, fun m s hs => ?_⟩
  obtain ⟨hO, hC, hOC⟩ := hX m m s s hs hs
  obtain ⟨hcov, hV⟩ := X.covTriple_open 0 le_rfl s hs
  have hmO := X.meanOf_fO 0 le_rfl s hs
  rw [hV] at hcov hmO
  obtain ⟨hmC, hcC⟩ := X.covTriple_closed s hs
  refine ⟨hcov.trans hO, hcC.trans hC, ?_⟩
  rw [(X.gramPair_links s hs s hs).1, hmO, hmC]
  exact sub_eq_zero.mp hOC

end ReversibleCTMC

/-- **Theorem 2.5(2).** For symmetric `Ĉ` and `Σ_C ≻ 0` the minimum `z_PSD` is attained. If
`z_PSD > z ≥ 0`, there is `Y ⪰ 0` with `⟨Y, Ĉ⟩ < −z ‖Σ_C^{1/2} svec Y‖₂`, `⟨Y, C⟩ ≥ 0` for all `C ⪰ 0`,
so for the covariances of all reversible chains (Theorem 2.4), and `⟨Y, C⟩ < 0` on the ellipsoid of
radius `z`. `svec` is an isometry for the trace product. -/
theorem theorem_2_5_2_proof {m : ℕ} (Sig : Matrix (SymIdx m) (SymIdx m) ℝ) (hSig : Sig.PosDef)
    (Chat : Matrix (Fin m) (Fin m) ℝ) (hC : Chat.IsSymm) :
    (∀ A B : Matrix (Fin m) (Fin m) ℝ, A.IsSymm → B.IsSymm → svec A ⬝ᵥ svec B = (A * B).trace) ∧
    (∃ Cm : Matrix (Fin m) (Fin m) ℝ, Cm.PosSemidef ∧
      mahal Sig (svec (Cm - Chat)) = zPSD Sig Chat) ∧
    ∀ z, 0 ≤ z → z < zPSD Sig Chat → ∃ Y : Matrix (Fin m) (Fin m) ℝ, Y.PosSemidef ∧
      (Y * Chat).trace < -(z * dualNorm Sig (svec Y)) ∧
      (∀ Cm : Matrix (Fin m) (Fin m) ℝ, Cm.PosSemidef → 0 ≤ (Y * Cm).trace) ∧
      ∀ Cm ∈ ellipsoidC Sig Chat z, (Y * Cm).trace < 0 := by
  refine ⟨(svec_isometry_proof m).2.1, ?_, fun z hz hzz => ?_⟩
  · obtain ⟨Cm, hCm, hmin, -⟩ := (thm_2_5_2_program_proof Sig hSig Chat hC).2.1
    exact ⟨Cm, hCm, hmin⟩
  · obtain ⟨Y, hY, hlt, hneg, -⟩ := thm_2_5_2_witness_proof.{0} Sig hSig Chat hC z hz hzz
    exact ⟨Y, hY, hlt, fun Cm hCm => positive_trace_product Y Cm hY hCm, hneg⟩

/-- **Theorem 2.5(3)**, for `Uᵀ U = I_k`. If `C ⪰ 0` and `rank C ≤ k − 1`, then `Uᵀ C U` is singular.
So `Uᵀ C U ≻ 0` on the ellipsoid gives `rank C ≥ k` for every `C ⪰ 0` in it, that is, by
Theorem 2.4, `r_gw ≥ k + 1`, or at a finite step `min(N_O, N_C) ≥ rank P_OC ≥ k + 1`. Without `0` in
the ellipsoid every `C` in it has rank `≥ 1`. The condition holds exactly if
`vᵀ Uᵀ Ĉ U v > z ‖Σ_C^{1/2} svec(U v vᵀ Uᵀ)‖₂` for all `v ≠ 0`. -/
theorem theorem_2_5_3_proof {m k : ℕ} (Sig : Matrix (SymIdx m) (SymIdx m) ℝ) (hSig : Sig.PosDef)
    (Chat : Matrix (Fin m) (Fin m) ℝ) (hC : Chat.IsSymm) (U : Matrix (Fin m) (Fin k) ℝ)
    (hU : Uᵀ * U = 1) (hk : 1 ≤ k) (z : ℝ) (hz : 0 ≤ z) :
    (∀ Cm : Matrix (Fin m) (Fin m) ℝ, Cm.PosSemidef → Cm.rank ≤ k - 1 →
      ∃ v, v ≠ 0 ∧ (Uᵀ * Cm * U) *ᵥ v = 0) ∧
    ((∀ Cm ∈ ellipsoidC Sig Chat z, (Uᵀ * Cm * U).PosDef) →
      ∀ Cm ∈ ellipsoidC Sig Chat z, Cm.PosSemidef → k ≤ Cm.rank) ∧
    (0 ∉ ellipsoidC Sig Chat z → ∀ Cm ∈ ellipsoidC Sig Chat z, 1 ≤ Cm.rank) ∧
    ((∀ Cm ∈ ellipsoidC Sig Chat z, (Uᵀ * Cm * U).PosDef) ↔
      ∀ v, v ≠ 0 → z * sweepD Sig U v < sweepN Chat U v) := by
  refine ⟨fun Cm hCm hr => (thm_2_5_3_compress_proof hk U hU Cm hCm hr).2, fun h Cm hCm _ => ?_,
    fun h0 Cm hCm => ?_, (thm_2_5_3_ellipsoid_proof Sig hSig Chat hC U hU z hz).2⟩
  · simpa only [Fintype.card_fin] using compress_rank Cm U (h Cm hCm)
  · by_contra hlt
    have h2 := matrix_zero_of_rank_zero Cm (by omega)
    exact h0 (h2 ▸ hCm)

open Polynomial in
/-- **Theorem 2.5(3)**, `k = 2`. The minimum `z_{r ≤ 2}(U)` over `[0, π)` is attained, and it is `> z`
exactly if `Uᵀ C U ≻ 0` on the whole ellipsoid. In `t = tan θ` the ratio is `N/√D` with polynomials,
and its critical points are the roots of `G = 2 N' D − N D'` of degree `≤ 4`. It is enough to test
`θ = π/2` and the real roots of `G`: at most four, or every `t` if `G = 0`, and then the ratio is
constant. -/
theorem theorem_2_5_3_sweep_proof {m : ℕ} (Sig : Matrix (SymIdx m) (SymIdx m) ℝ) (hSig : Sig.PosDef)
    (Chat : Matrix (Fin m) (Fin m) ℝ) (hC : Chat.IsSymm) (U : Matrix (Fin m) (Fin 2) ℝ)
    (hU : Uᵀ * U = 1) :
    (∃ θ ∈ Set.Ico (0 : ℝ) Real.pi, sweepRatio Sig Chat U θ = zAngle Sig Chat U) ∧
    (∀ z, 0 ≤ z → (z < zAngle Sig Chat U ↔
      ∀ Cm ∈ ellipsoidC Sig Chat z, (Uᵀ * Cm * U).PosDef)) ∧
    ∃ N D : ℝ[X], N.natDegree ≤ 2 ∧ D.natDegree ≤ 4 ∧ (∀ t, 0 < D.eval t) ∧
      (∀ θ, Real.cos θ ≠ 0 →
        sweepRatio Sig Chat U θ = N.eval (Real.tan θ) / √(D.eval (Real.tan θ))) ∧
      (let G := 2 * derivative N * D - N * derivative D
       G.natDegree ≤ 4 ∧ (∀ t, deriv (fun r => N.eval r / √(D.eval r)) t = 0 ↔ G.eval t = 0) ∧
       (G ≠ 0 → G.roots.toFinset.card ≤ 4) ∧
       (G = 0 → ∀ θ, sweepRatio Sig Chat U θ = sweepRatio Sig Chat U (Real.pi / 2)) ∧
       ∀ z, z < zAngle Sig Chat U ↔ z < sweepRatio Sig Chat U (Real.pi / 2) ∧
         ∀ t, G.eval t = 0 → z < N.eval t / √(D.eval t)) := by
  obtain ⟨θ, hθ, hmin, -⟩ := (thm_2_5_3_angle_proof Sig hSig Chat hC U hU 0 le_rfl).1
  obtain ⟨N, D, hN, hD, hpos, hratio, hdeg, hcrit, hroots, hconst, -, hz⟩ :=
    thm_2_5_3_sweep_proof Sig hSig Chat U hU
  exact ⟨⟨θ, hθ, hmin⟩, fun z hz => (thm_2_5_3_angle_proof Sig hSig Chat hC U hU z hz).2,
    N, D, hN, hD, hpos, hratio, hdeg, hcrit, hroots, hconst, hz⟩

namespace ReversibleCTMC

variable {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C] [Nonempty O]
  [Nonempty C] {Ω : Type*} [MeasurableSpace Ω]

/-- **Theorem 2.6.** (1) At every step `h > 0`: `1 + rank C_OO^DT ≤ rank P_OC ≤ min(N_O, N_C)`. (2) If
`r_gw = 1`, then as `h ↓ 0` the entries of `C_OO^DT` are `O(h⁴)` for the probes `z_a = e^{−s_a h}`,
`s_a > 0`, and `O(h⁶)` for fixed `z_a ∈ (0, 1)`. -/
theorem theorem_2_6_proof (X : ReversibleCTMC O C) {Pr : Measure Ω} {ξ : ℝ → Ω → O ⊕ C}
    (hξ : X.IsStationaryChain Pr ξ) (s n0 : ℕ) (hn0 : 1 ≤ n0) {m : ℕ} :
    let cov := fun (h : ℝ) (z : Fin m → ℝ) =>
      covRuns Pr (frames ξ h) s {ω | OpenEntry (frames ξ h ω) s} fun a => probe n0 (z a)
    (∀ (h : ℝ) (z : Fin m → ℝ), 0 < h → (∀ a, 0 < z a ∧ z a ≤ 1) →
      1 + (cov h z).rank ≤ (X.POC h).rank ∧
      (X.POC h).rank ≤ min (Fintype.card O) (Fintype.card C)) ∧
    (X.gatewayRank = 1 → ∀ a b, (∀ r : Fin m → ℝ, (∀ a, 0 < r a) →
        (fun h => cov h (fun c => Real.exp (-r c * h)) a b) =O[𝓝[>] 0] fun h => h ^ 4) ∧
      ∀ z : Fin m → ℝ, (∀ a, 0 < z a ∧ z a < 1) →
        (fun h => cov h z a b) =O[𝓝[>] 0] fun h => h ^ 6) := by
  intro cov
  have hlink (h : ℝ) (hh : 0 < h) (z : Fin m → ℝ) (hz : ∀ a, 0 < z a ∧ z a ≤ 1) :
      cov h z = X.covOODT h (X.VODT h n0 z) := (X.covRuns_links hξ h hh s n0 hn0 z hz).1
  refine ⟨fun h z hh hz => ?_, fun hr a b => ⟨fun r hr0 => ?_, fun z hz => ?_⟩⟩
  · rw [hlink h hh z hz, ← X.rank_DT]
    exact X.thm_2_6_1_proof h hh _
  · refine (X.thm_2_6_2_proof hr n0 hn0 r hr0 (fun _ => 1 / 2) (fun _ => by norm_num) a b).1.congr'
      ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh' : 0 < h := hh
    rw [hlink h hh' _ fun c => ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by
      have := mul_pos (hr0 c) hh'
      linarith)⟩]
  · refine (X.thm_2_6_2_proof hr n0 hn0 (fun _ => 1) (fun _ => one_pos) z hz a b).2.congr'
      ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with h hh
    rw [hlink h hh z fun c => ⟨(hz c).1, (hz c).2.le⟩]

end ReversibleCTMC

/-- **Theorem 2.7.** The printed matrices give two irreducible reversible chains with
`Q⁽ʲ⁾ = Π_j^{-1/2} S⁽ʲ⁾ Π_j^{1/2}`, gateway ranks `1` and `2`, and the same open and closed densities.
For two distinct positive probes `C_OO(Q⁽¹⁾) = 0`, but `C_OO(Q⁽²⁾)` has rank `1`. -/
theorem theorem_2_7_proof :
    twinA' 0 1 = 59 / 169 ∧ twinR *ᵥ twinVecA = ![7 / 26, 17 / 26] ∧
    twinE2 *ᵥ (twinR *ᵥ twinVecA) = twinR *ᵥ (twinE1 *ᵥ twinVecA) ∧
    ∃ X1 X2 : ReversibleCTMC (Fin 2) (Fin 2),
      X1.Q = unsymmetrize twinS1 twinSqrtPi1 ∧ X2.Q = unsymmetrize twinS2 twinSqrtPi2 ∧
      (∀ i, X1.pi i = twinSqrtPi1 i ^ 2 ∧ X2.pi i = twinSqrtPi2 i ^ 2) ∧
      X1.gatewayRank = 1 ∧ X2.gatewayRank = 2 ∧
      (∀ t, 0 < t → X1.fO t = X2.fO t ∧ X1.fC t = X2.fC t) ∧
      ∀ s : Fin 2 → ℝ, (∀ a, 0 < s a) → s 0 ≠ s 1 →
        covTriple X1.fO X1.fOCO (fun a => expProbe 0 (s a)) = 0 ∧
        (covTriple X2.fO X2.fOCO fun a => expProbe 0 (s a)).rank = 1 := by
  obtain ⟨h1, -, h2, h3, X1, X2, hQ1, hQ2, hp1, hp2, -, -, hr1, hr2, hfO, hfC, hs⟩ := thm_2_7_proof
  refine ⟨h1, h2, h3, X1, X2, hQ1, hQ2, fun i => ⟨hp1 i, hp2 i⟩, hr1, hr2,
    fun t ht => ⟨hfO t ht, hfC t ht⟩, fun s hs0 hne => ?_⟩
  obtain ⟨hc1, hV1⟩ := X1.covTriple_open 0 le_rfl s fun a => (hs0 a).le
  obtain ⟨hc2, hV2⟩ := X2.covTriple_open 0 le_rfl s fun a => (hs0 a).le
  rw [hc1, hc2, hV1, hV2]
  exact hs s hs0 hne

end GatingSDP
