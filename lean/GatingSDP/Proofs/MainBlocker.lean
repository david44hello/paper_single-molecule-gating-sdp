-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Proofs.AverageLinks
public import GatingSDP.Proofs.Pooling
public import GatingSDP.Proofs.PooledFrames
public import GatingSDP.Proofs.Runs
public import GatingSDP.Proofs.Examples
public import GatingSDP.Proofs.Blocker
public import GatingSDP.Proofs.BlockedChain
public import GatingSDP.Proofs.BlockerTail
public import GatingSDP.Proofs.Mean
public import GatingSDP.Proofs.Recording
public import GatingSDP.Proofs.Design
public import GatingSDP.Proofs.Positivity
public import Mathlib.Analysis.Asymptotics.Theta
import all GatingSDP.Proofs.Pooling
import all GatingSDP.Proofs.RunLaw

/-!
# Corollary 2.8, Theorem 2.9 and Proposition 2.11
-/

@[expose] public section

namespace GatingSDP

open Matrix MeasureTheory ProbabilityTheory Asymptotics Filter Topology

universe u

/-- The second moments of the masked probes of two successive open runs, minus the product of the
means of the first probe, are the covariance matrix `C_OO^DT`. Both runs have the same mean. -/
private theorem run_moments {O C Ω : Type*} [Fintype O] [Fintype C] [DecidableEq O]
    [DecidableEq C] [Nonempty O] [Nonempty C] [MeasurableSpace Ω] (X : ReversibleCTMC O C)
    {Pr : Measure Ω} {ξ : ℝ → Ω → O ⊕ C} (hξ : X.IsStationaryChain Pr ξ) (h : ℝ) (hh : 0 < h)
    (n0 : ℕ) (hn0 : 1 ≤ n0) {m : ℕ} (z : Fin m → ℝ) (hz : ∀ a, 0 < z a ∧ z a ≤ 1) :
    (Matrix.of fun a b => ∫ ω, probe n0 (z a) (runO (frames ξ h ω) 0) *
        probe n0 (z b) (runOCO (frames ξ h ω) 0) ∂Pr[|{ω | OpenEntry (frames ξ h ω) 0}]) -
      vecMulVec
        (fun a => ∫ ω, probe n0 (z a) (runO (frames ξ h ω) 0)
          ∂Pr[|{ω | OpenEntry (frames ξ h ω) 0}])
        (fun a => ∫ ω, probe n0 (z a) (runO (frames ξ h ω) 0)
          ∂Pr[|{ω | OpenEntry (frames ξ h ω) 0}]) =
      X.covOODT h (X.VODT h n0 z) := by
  have := hξ.isProbabilityMeasure
  obtain ⟨-, -, hO, -, hOCO, -⟩ := hξ.measurable_runs h hh.le 0
  have := cond_prob ((hξ.entry_prob h hh 0).1 ▸ X.JDT_pos h hh)
  have hLp (a : Fin m) {V : Ω → ℕ} (hV : Measurable V) :
      MemLp (fun ω => probe n0 (z a) (V ω)) 2 Pr[|{ω | OpenEntry (frames ξ h ω) 0}] :=
    MemLp.of_bound
      ((Measurable.of_discrete (f := probe n0 (z a))).comp hV).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => probe_bound n0 ⟨(hz a).1.le, (hz a).2⟩ (V ω))
  ext a b
  obtain ⟨-, -, hcov⟩ := X.thm_2_4_3_covariance_proof hξ h hh 0 n0 hn0 z hz a b
  obtain ⟨hm, hm', -⟩ := X.thm_2_4_3_covariance_proof hξ h hh 0 n0 hn0 z hz b b
  rw [← hcov, covariance_eq_sub (hLp a hO) (hLp b hOCO), hm', ← hm]
  rfl

/-- **Corollary 2.8(1).** Finitely many reversible molecules with weights `α_i ≥ 0`, `∑ α_i = 1`. Let
`G_i`, `μ_i` be the second moments and means of the probes of two successive open dwells, or of two
successive open runs of the frames. Then the pooled covariance is
`∑ α_i C_i + Cov(μ_i) ⪰ 0`, the pooled cross moments are transposes of each other, and the pooled run
sequence satisfies the Hausdorff inequalities. -/
theorem corollary_2_8_1_proof {ι : Type*} [Fintype ι] {O C : ι → Type*} [∀ i, Fintype (O i)]
    [∀ i, Fintype (C i)] [∀ i, DecidableEq (O i)] [∀ i, DecidableEq (C i)] [∀ i, Nonempty (O i)]
    [∀ i, Nonempty (C i)] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (X : ∀ i, ReversibleCTMC (O i) (C i)) (Pr : ∀ i, Measure (Ω i)) (ξ : ∀ i, ℝ → Ω i → O i ⊕ C i)
    (hξ : ∀ i, (X i).IsStationaryChain (Pr i) (ξ i)) (α : ι → ℝ) (hα : ∀ i, 0 ≤ α i)
    (hsum : ∑ i, α i = 1) (h : ℝ) (hh : 0 < h) (n0 : ℕ) (hn0 : 1 ≤ n0) {m k : ℕ} (s : Fin m → ℝ)
    (hs : ∀ a, 0 ≤ s a) (s' : Fin k → ℝ) (hs' : ∀ b, 0 ≤ s' b) (z : Fin m → ℝ)
    (hz : ∀ a, 0 < z a ∧ z a ≤ 1) (G : ι → Matrix (Fin m) (Fin m) ℝ) (μ : ι → Fin m → ℝ)
    (hG : (∀ i, G i = gramTriple (X i).fOCO (fun a => expProbe 0 (s a)) (fun a => expProbe 0 (s a)) ∧
        μ i = meanOf (X i).fO fun a => expProbe 0 (s a)) ∨
      ∀ i, let E := {ω | OpenEntry (frames (ξ i) h ω) 0}
        let f := fun a ω => probe n0 (z a) (runO (frames (ξ i) h ω) 0)
        (G i = Matrix.of fun a b =>
          ∫ ω, f a ω * probe n0 (z b) (runOCO (frames (ξ i) h ω) 0) ∂(Pr i)[|E]) ∧
        μ i = fun a => ∫ ω, f a ω ∂(Pr i)[|E]) :
    (let M := ∑ i, α i • μ i
     (∑ i, α i • G i) - vecMulVec M M = ∑ i, α i • (G i - vecMulVec (μ i) (μ i)) +
        ∑ i, α i • vecMulVec (μ i - M) (μ i - M) ∧
     ((∑ i, α i • G i) - vecMulVec M M).PosSemidef) ∧
    (∑ i, α i • gramPair (X i).fOC (fun a => expProbe 0 (s a)) fun b => expProbe 0 (s' b)) =
      (∑ i, α i • gramPair (X i).fCO (fun b => expProbe 0 (s' b)) fun a => expProbe 0 (s a))ᵀ ∧
    ∀ d, HausdorffLMI (fun k => ∑ i, α i * ((Pr i)[|{ω | OpenEntry (frames (ξ i) h ω) 0 ∧
      n0 ≤ runO (frames (ξ i) h ω) 0}]).real {ω | runO (frames (ξ i) h ω) 0 = n0 + k}) d := by
  have hC : ∀ i, (G i - vecMulVec (μ i) (μ i)).PosSemidef := by
    intro i
    rcases hG with hG | hG
    · have hc : G i - vecMulVec (μ i) (μ i) = (X i).covOO ((X i).VOt 0 s) := by
        rw [(hG i).1, (hG i).2]
        exact ((X i).covTriple_open 0 le_rfl s hs).1
      rw [hc]
      exact ((X i).covariance_bounds _).2.1
    · have hc : G i - vecMulVec (μ i) (μ i) = (X i).covOODT h ((X i).VODT h n0 z) := by
        rw [(hG i).1, (hG i).2]
        exact run_moments (X i) (hξ i) h hh n0 hn0 z hz
      rw [hc]
      exact ((X i).dt_bounds h hh _).1
  refine ⟨total_covariance G μ α hα hsum hC, ?_, fun d => ?_⟩
  · rw [Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨h1, h2⟩ := (X i).gramPair_links s hs s' hs'
    rw [transpose_smul, h1, h2, ((X i).thm_2_5_1_symm_proof ((X i).VO s) ((X i).VC s') h).1]
  · have hm (i : ι) (k : ℕ) := ((X i).thm_2_3_2_run_law_proof (hξ i) h hh 0).2.2.2.2 n0 k hn0
    simp only [hm]
    exact (cor_2_8_1_proof X α hα hsum s hs s' h hh n0 hn0).2.2 d

/-- **Corollary 2.8(2).** Pooling can add rank: two reversible molecules with `r_gw = 1`, so without
covariance, that have a pooled covariance `≠ 0`. -/
theorem corollary_2_8_2_proof :
    ∃ (X1 X2 : ReversibleCTMC (Fin 1) (Fin 1)) (s : ℝ), 0 ≤ s ∧ X1.gatewayRank = 1 ∧
      X2.gatewayRank = 1 ∧
      (let φ := fun _ : Fin 1 => expProbe 0 s
       let M := (1 / 2 : ℝ) • (meanOf X1.fO φ + meanOf X2.fO φ)
       covTriple X1.fO X1.fOCO φ = 0 ∧ covTriple X2.fO X2.fOCO φ = 0 ∧
       (1 / 2 : ℝ) • (gramTriple X1.fOCO φ φ + gramTriple X2.fOCO φ φ) - vecMulVec M M ≠ 0) := by
  obtain ⟨X1, X2, s, hs, hr1, hr2, hc1, hc2, hne⟩ := cor_2_8_2_proof
  have hφ : (fun _ : Fin 1 => expProbe 0 (s 0)) = fun a => expProbe 0 (s a) :=
    funext fun a => by rw [Subsingleton.elim a 0]
  have hcov (X : ReversibleCTMC (Fin 1) (Fin 1)) :
      covTriple X.fO X.fOCO (fun a => expProbe 0 (s a)) = X.covOO (X.VO s) := by
    obtain ⟨h1, h2⟩ := X.covTriple_open 0 le_rfl s hs
    rw [h1, h2]
  have hmean (X : ReversibleCTMC (Fin 1) (Fin 1)) :
      meanOf X.fO (fun a => expProbe 0 (s a)) = X.muO (X.VO s) := by
    rw [X.meanOf_fO 0 le_rfl s hs, (X.covTriple_open 0 le_rfl s hs).2]
  have hgram (X : ReversibleCTMC (Fin 1) (Fin 1)) :
      gramTriple X.fOCO (fun a => expProbe 0 (s a)) (fun a => expProbe 0 (s a)) =
        X.GOO (X.VO s) := by
    rw [X.gramTriple_fOCO 0 le_rfl s hs s hs, (X.covTriple_open 0 le_rfl s hs).2]
    rfl
  refine ⟨X1, X2, s 0, hs 0, hr1, hr2, ?_⟩
  rw [hφ]
  refine ⟨(hcov X1).trans hc1, (hcov X2).trans hc2, ?_⟩
  rw [hmean, hmean, hgram, hgram, smul_add, smul_add]
  exact hne

namespace ReversibleCTMC

variable {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C] [Nonempty O]
  [Nonempty C] {Ω : Type*} [MeasurableSpace Ω]

/-- **Theorem 2.9(1).** With `k_on > 0` the blocked generator satisfies detailed balance for some
positive vector if and only if the unblocking rates are `c π_i^apo` with one `c > 0`, and then it is a
reversible chain. Equal rates `k > 0` keep balance if and only if all open occupancies are equal; if
`π_1 ≠ π_2`, then along every path of positive rates from `o₁` to `o₂`, closed through the blocked
state, the products of the rates in the two directions differ. -/
theorem theorem_2_9_1_proof (X0 : ReversibleCTMC O C) (kon : ℝ) (hkon : 0 < kon) :
    (∀ koff : O → ℝ, (∃ p : O ⊕ (C ⊕ Unit) → ℝ, (∀ i, 0 < p i) ∧ ∀ i j,
      p i * blockerQ X0.Q kon koff i j = p j * blockerQ X0.Q kon koff j i) ↔
        ∃ c : ℝ, 0 < c ∧ ∀ o, koff o = c * X0.pi (Sum.inl o)) ∧
    (∀ c, 0 < c → ∃ XL : ReversibleCTMC O (C ⊕ Unit),
      XL.Q = blockerQ X0.Q kon fun o => c * X0.pi (Sum.inl o)) ∧
    ∀ k, 0 < k → ((∃ p : O ⊕ (C ⊕ Unit) → ℝ, (∀ i, 0 < p i) ∧ ∀ i j,
        p i * blockerQ X0.Q kon (fun _ => k) i j = p j * blockerQ X0.Q kon (fun _ => k) j i) ↔
          ∀ o o', X0.pi (Sum.inl o) = X0.pi (Sum.inl o')) ∧
      ∀ o1 o2, X0.pi (Sum.inl o1) ≠ X0.pi (Sum.inl o2) → ∀ (n : ℕ) (w : ℕ → O ⊕ C),
        w 0 = Sum.inl o1 → w n = Sum.inl o2 → (∀ i < n, 0 < X0.Q (w i) (w (i + 1))) →
          (∏ i ∈ Finset.range n, X0.Q (w i) (w (i + 1))) * kon * k ≠
            (∏ i ∈ Finset.range n, X0.Q (w (i + 1)) (w i)) * kon * k := by
  refine ⟨X0.thm_2_9_1_proof kon hkon, fun c hc => ?_, fun k hk => ?_⟩
  · obtain ⟨XL, hQ, -⟩ := X0.thm_2_9_exists_proof kon c hkon hc
    exact ⟨XL, hQ⟩
  · obtain ⟨h1, h2⟩ := X0.thm_2_9_1_equal_rates_proof kon k hkon hk
    exact ⟨h1, fun o1 o2 hne => (h2 o1 o2 hne).2⟩

/-- **Theorem 2.9(2).** Under the reversible blocker `S_OO` becomes `S_OO − k_on I`, so every rate rises
by `k_on`; `e^{k_on t} f_O` is completely monotone; the flux is `(J + k_on π_O^tot)/(1 + k_on/c)`; the
mean open dwell is `π_O^tot/J`, its inverse rises by `k_on`, and it falls strictly. The smallest rate
is the decay rate of `ℙ(T^O ≥ t)`, and it rises by `k_on`. -/
theorem theorem_2_9_2_proof (X0 : ReversibleCTMC O C) (kon c : ℝ) (hkon : 0 < kon) (hc : 0 < c)
    (XL : ReversibleCTMC O (C ⊕ Unit))
    (hQ : XL.Q = blockerQ X0.Q kon fun o => c * X0.pi (Sum.inl o)) :
    let mean0 := ∫ t in Set.Ioi 0, t * X0.fO t
    let meanL := ∫ t in Set.Ioi 0, t * XL.fO t
    XL.SOO = X0.SOO - kon • (1 : Matrix O O ℝ) ∧
    (∃ lam w : O → ℝ, (∀ a, 0 < lam a ∧ 0 ≤ w a) ∧ ∀ t, 0 ≤ t →
      Real.exp (kon * t) * XL.fO t = ∑ a, w a * Real.exp (-lam a * t)) ∧
    XL.J = (X0.J + kon * X0.piOtot) / (1 + kon / c) ∧ mean0 = X0.piOtot / X0.J ∧
    meanL = XL.piOtot / XL.J ∧ meanL = 1 / (mean0⁻¹ + kon) ∧ meanL < mean0 ∧
    ∃ lmin, 0 < lmin ∧ IsLeast {l : ℝ | -l ∈ spectrum ℝ X0.SOO} lmin ∧
      IsLeast {l : ℝ | -l ∈ spectrum ℝ XL.SOO} (lmin + kon) ∧
      Tendsto (fun t => -Real.log (∫ r in Set.Ici t, X0.fO r) / t) atTop (𝓝 lmin) ∧
      Tendsto (fun t => -Real.log (∫ r in Set.Ici t, XL.fO r) / t) atTop (𝓝 (lmin + kon)) := by
  intro mean0 meanL
  have h0 : mean0 = X0.piOtot / X0.J := X0.thm_2_9_2_mean_proof
  have hL : meanL = XL.piOtot / XL.J := XL.thm_2_9_2_mean_proof
  obtain ⟨hS, -, ⟨lam, w, hlam, hw, hf⟩, hJ, hinv, hlt⟩ :=
    X0.thm_2_9_2_proof kon c hkon hc XL hQ
  refine ⟨hS, ⟨lam, w, fun a => ⟨hlam a, hw a⟩, fun t _ => hf t⟩, hJ, h0, hL, ?_, ?_,
    X0.thm_2_9_2_decay_proof kon c hkon hc XL hQ⟩
  · rw [hL, h0, hinv]
  · rw [hL, h0]
    exact hlt

/-- **Theorem 2.9(3).** `Q_OC([L]) = [Q_OC(0), k_on 𝟙]`, so `r_gw` rises by at most one. The covariance
of the blocked chain vanishes for all probes if and only if `u_O(0)` is a multiple of `Π_O^{1/2} 𝟙`,
as always for `N_O = 1`. With two open states `r_gw` can rise from `1` to `2`. -/
theorem theorem_2_9_3_proof (X0 : ReversibleCTMC O C) (kon c : ℝ) (hkon : 0 < kon) (hc : 0 < c)
    (XL : ReversibleCTMC O (C ⊕ Unit))
    (hQ : XL.Q = blockerQ X0.Q kon fun o => c * X0.pi (Sum.inl o)) :
    XL.QOC = Matrix.fromCols X0.QOC (fun _ _ => kon) ∧ XL.gatewayRank ≤ X0.gatewayRank + 1 ∧
    ((∀ (m : ℕ) (s : Fin m → ℝ), (∀ a, 0 ≤ s a) →
      covTriple XL.fO XL.fOCO (fun a => expProbe 0 (s a)) = 0) ↔ ∃ κ : ℝ, X0.uO = κ • X0.aO) ∧
    (Fintype.card O = 1 → ∃ κ : ℝ, X0.uO = κ • X0.aO) ∧
    ∃ (Y0 : ReversibleCTMC (Fin 2) (Fin 1)) (YL : ReversibleCTMC (Fin 2) (Fin 1 ⊕ Unit)) (k : ℝ),
      0 < k ∧ (∃ c', 0 < c' ∧ YL.Q = blockerQ Y0.Q k fun o => c' * Y0.pi (Sum.inl o)) ∧
      Y0.gatewayRank = 1 ∧ YL.gatewayRank = 2 := by
  obtain ⟨hQOC, hr, -⟩ := X0.thm_2_9_3_proof kon c hkon hc XL hQ
  obtain ⟨hiff, -, hone⟩ := X0.thm_2_9_3_iff_proof kon c hkon hc XL hQ
  refine ⟨hQOC, hr, Iff.trans ?_ hiff, hone, ?_⟩
  · refine forall_congr' fun m => forall_congr' fun s => forall_congr' fun hs => ?_
    obtain ⟨h1, h2⟩ := XL.covTriple_open 0 le_rfl s hs
    rw [h1, h2]
  · obtain ⟨Y0, YL, k, c', hk, hc', hY, h1, h2⟩ := thm_2_9_3_raise_proof
    exact ⟨Y0, YL, k, hk, ⟨c', hc', hY⟩, h1, h2⟩

/-- **Proposition 2.11**, the entry rate and the recording time. In `n` steps of length `h` the
expected number of open runs that start is `r_entry(h) · n h`. As `h → ∞`,
`J_DT(h) → π_O^tot π_C^tot > 0`, so `r_entry(h)` is of the exact order `1/h`, and
for `N_req > 0` the time `T_req = N_req/r_entry` satisfies `T_req(h)/(h N_req(h)) → 1/(π_O^tot π_C^tot)`. -/
theorem proposition_2_11_rate_proof (X : ReversibleCTMC O C) {Pr : Measure Ω} {ξ : ℝ → Ω → O ⊕ C}
    (hξ : X.IsStationaryChain Pr ξ) :
    let q := X.piOtot * ∑ c, X.pi (Sum.inr c)
    (∀ (h : ℝ) (n : ℕ), 0 < h → ∫ ω, ({s | s < n ∧ OpenEntry (frames ξ h ω) s}.ncard : ℝ) ∂Pr =
      X.rEntry h * (n * h)) ∧
    0 < q ∧ Tendsto X.JDT atTop (𝓝 q) ∧ X.rEntry =Θ[atTop] (fun h : ℝ => 1 / h) ∧
    ∀ Nreq : ℝ → ℝ, (∀ h, 0 < Nreq h) →
      Tendsto (fun h => Nreq h / X.rEntry h / (h * Nreq h)) atTop (𝓝 (1 / q)) := by
  obtain ⟨hcount, hpos, -, hΘ, hT⟩ := X.prop_2_11_entry_rate_proof hξ
  exact ⟨hcount, hpos, X.prop_2_11_flux_limit_proof, hΘ, hT⟩

end ReversibleCTMC

/-- **Proposition 2.11**, the one-sided Gaussian test, `Φ(z_{1−α}) = 1 − α`, `Φ(z_{1−β}) = 1 − β`. If the
whitened statistic `W_N` of `N` pairs obeys the central limit theorem `W_N − √N δ_N → N(0, 1)` and
`√N δ_N → κ`, the power tends to `1 − Φ(z_{1−α} − κ)`, and this is `≥ 1 − β` exactly if
`κ ≥ z_{1−α} + z_{1−β}`; for fixed `δ > 0` the signal is `√N δ`: `W_N/(√N δ) → 1` in probability. In
the Gaussian model `N(√N δ, 1)` with `z_{1−α} + z_{1−β} ≥ 0` the least `N` with power `≥ 1 − β` is
`⌈(z_{1−α} + z_{1−β})²/δ²⌉`. For `β = 1/2`, `z_{1−β} = 0`. -/
theorem proposition_2_11_design_proof {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω)
    [IsProbabilityMeasure Pr] (W : ℕ → Ω → ℝ) (hW : ∀ N, Measurable (W N)) (δ : ℕ → ℝ)
    (hclt : ∀ x : ℝ, Tendsto (fun N : ℕ => Pr.real {ω | W N ω - √N * δ N ≤ x}) atTop (𝓝 (Phi x)))
    (α β za zb : ℝ) (hza : Phi za = 1 - α) (hzb : Phi zb = 1 - β) :
    (∀ κ : ℝ, Tendsto (fun N : ℕ => √N * δ N) atTop (𝓝 κ) →
      Tendsto (fun N : ℕ => Pr.real {ω | za < W N ω}) atTop (𝓝 (1 - Phi (za - κ))) ∧
      (1 - β ≤ 1 - Phi (za - κ) ↔ za + zb ≤ κ)) ∧
    (∀ δ0 : ℝ, 0 < δ0 → (∀ N, δ N = δ0) → ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N : ℕ => Pr.real {ω | ε < |W N ω / (√N * δ0) - 1|}) atTop (𝓝 0)) ∧
    (gaussianReal 0 1).real (Set.Ioi za) = α ∧
    (0 ≤ za + zb → ∀ δ0 : ℝ, 0 < δ0 →
      IsLeast {N : ℕ | 1 - β ≤ (gaussianReal (√N * δ0) 1).real (Set.Ioi za)}
        ⌈(za + zb) ^ 2 / δ0 ^ 2⌉₊) ∧
    (β = 1 / 2 → zb = 0) := by
  obtain ⟨hpow, hsig⟩ := prop_2_11_clt_proof Pr W hW δ hclt α β za zb hza hzb
  obtain ⟨hα, -, hN, -, hβ⟩ := prop_2_11_pair_count_proof α β za zb hza hzb
  exact ⟨hpow, hsig, hα, hN, hβ⟩

end GatingSDP
