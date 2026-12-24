-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Defs.Formulas
public import GatingSDP.Proofs.ChainExists
public import GatingSDP.Proofs.RunLaw
public import GatingSDP.Proofs.DwellLaw
public import GatingSDP.Proofs.MomentProgram
public import GatingSDP.Proofs.BoxLaw
public import GatingSDP.Proofs.BlockerTail
public import GatingSDP.Proofs.AngleSweep
public import GatingSDP.Proofs.Recording
public import GatingSDP.Proofs.PsdProgram
public import GatingSDP.Proofs.PooledFrames
public import GatingSDP.Proofs.MomentConverse
public import GatingSDP.Proofs.Median
public import GatingSDP.Proofs.Ellipsoid
public import GatingSDP.Proofs.Design
public import GatingSDP.Proofs.DensityLinks
public import Mathlib.Analysis.Asymptotics.Theta

/-!
# Section 2 for the process, the programs over ellipsoids and the recording time

Steps on the way to `GatingSDP.Paper.Theorems`: the chain has a stationary version with
right-continuous paths, the matrix formulas are its dwell laws and run laws, the moment cone, the
programs over confidence ellipsoids, the median example and the design of a recording.
-/

@[expose] public section

namespace GatingSDP

open Matrix MeasureTheory ProbabilityTheory Asymptotics Filter Topology

universe u

namespace ReversibleCTMC

variable {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C]
variable {Ω : Type*} [MeasurableSpace Ω]

/-! ## Section 2.1: the dwell formulas are probabilities of the chain -/

/-- **Section 2.1**, the model exists: every chain has a stationary version with right-continuous
paths, so the statements about `IsStationaryChain` below are about something. -/
theorem sec_2_1_exists (X : ReversibleCTMC O C) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Pr : Measure Ω) (ξ : ℝ → Ω → O ⊕ C),
      X.IsStationaryChain Pr ξ :=
  sec_2_1_exists_proof X

/-- **Section 2.1**, the vectors: `p_O^in = J⁻¹ π_Cᵀ Q_CO` is a probability vector,
`r_O^out = Q_OC 𝟙_C`, and `f_O(t) = p_O^inᵀ e^{Q_OO t} r_O^out`. -/
theorem sec_2_1_vectors [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) :
    (∀ o, X.pInO o = X.J⁻¹ * ∑ c, X.pi (Sum.inr c) * X.Q (Sum.inr c) (Sum.inl o)) ∧
    (∀ o, 0 ≤ X.pInO o) ∧ ∑ o, X.pInO o = 1 ∧
    (∀ o, X.rOutO o = ∑ c, X.Q (Sum.inl o) (Sum.inr c)) ∧
    ∀ t : ℝ, X.fO t = X.pInO ⬝ᵥ (NormedSpace.exp (t • X.Q.toBlocks₁₁) *ᵥ X.rOutO) :=
  sec_2_1_vectors_proof X

/-- **Section 2.1**, entry and exit. For the stationary chain at any time `s ≥ 0`, as `h ↓ 0`:
closed at `s` and open at `s + h` has probability `J h + o(h)`; given that, the state at `s + h` has
the law `p_O^in`; and from the open state `o` the channel is closed a time `h` later with
probability `r_O^out(o) h + o(h)`. -/
theorem sec_2_1_entry_exit [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) {Pr : Measure Ω}
    {ξ : ℝ → Ω → O ⊕ C} (hξ : X.IsStationaryChain Pr ξ) (s : ℝ) (hs : 0 ≤ s) :
    Tendsto (fun h => Pr.real (ClosedAt ξ s ∩ OpenAt ξ (s + h)) / h) (𝓝[>] 0) (𝓝 X.J) ∧
    (∀ o, Tendsto (fun h => Pr.real (ClosedAt ξ s ∩ {ω | ξ (s + h) ω = Sum.inl o}) /
      Pr.real (ClosedAt ξ s ∩ OpenAt ξ (s + h))) (𝓝[>] 0) (𝓝 (X.pInO o))) ∧
    ∀ o, Tendsto (fun h => Pr.real ({ω | ξ s ω = Sum.inl o} ∩ ClosedAt ξ (s + h)) /
      Pr.real {ω | ξ s ω = Sum.inl o} / h) (𝓝[>] 0) (𝓝 (X.rOutO o)) :=
  sec_2_1_entry_exit_proof X hξ s hs

/-- **Section 2.1 and Theorem 2.2**, the law of a dwell. Given that an opening happens between `s`
and `s + h`, the probability that the channel then stays open for a further time `t` tends to
`∫_t^∞ f_O` as `h ↓ 0`, and the same for closed dwells with `f_C`. So `f_O` and `f_C` are the
stationary dwell densities. -/
theorem sec_2_1_dwell_law [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) {Pr : Measure Ω}
    {ξ : ℝ → Ω → O ⊕ C} (hξ : X.IsStationaryChain Pr ξ) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Tendsto (fun h => Pr.real (ClosedAt ξ s ∩ OpenOn ξ (s + h) (s + h + t)) /
      Pr.real (ClosedAt ξ s ∩ OpenAt ξ (s + h))) (𝓝[>] 0) (𝓝 (X.survO t)) ∧
    Tendsto (fun h => Pr.real (OpenAt ξ s ∩ ClosedOn ξ (s + h) (s + h + t)) /
      Pr.real (OpenAt ξ s ∩ ClosedAt ξ (s + h))) (𝓝[>] 0) (𝓝 (∫ r in Set.Ici t, X.fC r)) :=
  sec_2_1_dwell_law_proof X hξ s t hs ht

/-- **Section 2.1 and Theorem 2.4(1)**, the joint law of three successive dwells. Given an opening
between `s` and `a = s + h`, the channel is open on `[a, a + t₁]`, closed on `[b, b + t_c]` with
`b = a + t₁ + δ`, open on `[c, c + t₂]` with `c = b + t_c + δ`, and closed at `c + t₂ + δ`, with
probability `f_OCO(t₁, t_c, t₂) δ³ + o(δ³)` as `h, δ ↓ 0`. -/
theorem sec_2_1_joint_density [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) {Pr : Measure Ω}
    {ξ : ℝ → Ω → O ⊕ C} (hξ : X.IsStationaryChain Pr ξ) (s t1 tc t2 : ℝ) (hs : 0 ≤ s)
    (ht1 : 0 ≤ t1) (htc : 0 ≤ tc) (ht2 : 0 ≤ t2) :
    Tendsto (fun p : ℝ × ℝ =>
      let a := s + p.1
      let b := a + t1 + p.2
      let c := b + tc + p.2
      Pr.real (ClosedAt ξ s ∩ OpenOn ξ a (a + t1) ∩ ClosedOn ξ b (b + tc) ∩
          OpenOn ξ c (c + t2) ∩ ClosedAt ξ (c + t2 + p.2)) /
        Pr.real (ClosedAt ξ s ∩ OpenAt ξ a) / p.2 ^ 3)
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (X.fOCO t1 tc t2)) :=
  sec_2_1_joint_density_proof X hξ s t1 tc t2 hs ht1 htc ht2

/-- **Section 2.1 and Theorem 2.5(1)**, the joint laws of an open dwell with the closed dwell after
it, of a closed dwell with the open dwell after it, and of closed, open, closed: the same limits,
with `δ²` and `δ³`. -/
theorem sec_2_1_joint_density_closed [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C)
    {Pr : Measure Ω} {ξ : ℝ → Ω → O ⊕ C} (hξ : X.IsStationaryChain Pr ξ) (s t1 t2 t3 : ℝ)
    (hs : 0 ≤ s) (ht1 : 0 ≤ t1) (ht2 : 0 ≤ t2) (ht3 : 0 ≤ t3) :
    Tendsto (fun p : ℝ × ℝ =>
      let a := s + p.1
      let b := a + t1 + p.2
      Pr.real (ClosedAt ξ s ∩ OpenOn ξ a (a + t1) ∩ ClosedOn ξ b (b + t2) ∩
        OpenAt ξ (b + t2 + p.2)) / Pr.real (ClosedAt ξ s ∩ OpenAt ξ a) / p.2 ^ 2)
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (X.fOC t1 t2)) ∧
    Tendsto (fun p : ℝ × ℝ =>
      let a := s + p.1
      let b := a + t1 + p.2
      Pr.real (OpenAt ξ s ∩ ClosedOn ξ a (a + t1) ∩ OpenOn ξ b (b + t2) ∩
        ClosedAt ξ (b + t2 + p.2)) / Pr.real (OpenAt ξ s ∩ ClosedAt ξ a) / p.2 ^ 2)
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (X.fCO t1 t2)) ∧
    Tendsto (fun p : ℝ × ℝ =>
      let a := s + p.1
      let b := a + t1 + p.2
      let c := b + t2 + p.2
      Pr.real (OpenAt ξ s ∩ ClosedOn ξ a (a + t1) ∩ OpenOn ξ b (b + t2) ∩
          ClosedOn ξ c (c + t3) ∩ OpenAt ξ (c + t3 + p.2)) /
        Pr.real (OpenAt ξ s ∩ ClosedAt ξ a) / p.2 ^ 3)
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (X.fCOC t1 t2 t3)) :=
  sec_2_1_joint_density_closed_proof X hξ s t1 t2 t3 hs ht1 ht2 ht3

/-! ## Theorems 2.2, 2.4(2) and 2.5(1): links between the formulas and the densities -/

/-- **Theorem 2.2**, "identical statements hold for closed dwells": the closed dwells of `X` are the
open dwells of the chain with the two classes exchanged, in continuous time and in the frames. So
every statement about open dwells holds for closed ones. -/
theorem thm_2_2_closed (X : ReversibleCTMC O C) :
    X.swap.swap = X ∧ X.swap.J = X.J ∧ X.swap.fO = X.fC ∧ X.swap.fC = X.fO ∧
    X.swap.gatewayRank = X.gatewayRank ∧ (∀ h, X.swap.JDT h = X.JDT h) ∧
    (∀ {m : ℕ} (s : Fin m → ℝ), X.swap.covOO (X.swap.VO s) = X.covCC (X.VC s)) ∧
    ∀ (h : ℝ) (n : ℕ), X.swap.pO h n =
      (X.JDT h)⁻¹ * (X.uCDT h ⬝ᵥ (X.MCC h ^ (n - 1) *ᵥ X.uCDT h)) :=
  thm_2_2_closed_proof X

/-- **Theorem 2.5(1)**, Laplace links and time reversal: the cross Gram matrices `G_OC` and `G_CO`
are the integrals of the probes against the joint densities of an open dwell and the closed dwell
after it, and of a closed dwell and the open dwell after it. The two densities are each other's
mirror images. `μ_C` and `G_CC` are the integrals against `f_C` and `f_COC`. -/
theorem thm_2_5_1_laplace [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) {m k : ℕ}
    (s : Fin m → ℝ) (hs : ∀ a, 0 ≤ s a) (s' : Fin k → ℝ) (hs' : ∀ b, 0 ≤ s' b) :
    (∀ t tc : ℝ, X.fOC t tc = X.fCO tc t) ∧
    (∀ a b, X.GOC (X.VO s) (X.VC s') a b = ∫ t in Set.Ioi 0, ∫ tc in Set.Ioi 0,
      Real.exp (-s a * t) * Real.exp (-s' b * tc) * X.fOC t tc) ∧
    (∀ b a, X.GCO (X.VC s') (X.VO s) b a = ∫ tc in Set.Ioi 0, ∫ t in Set.Ioi 0,
      Real.exp (-s' b * tc) * Real.exp (-s a * t) * X.fCO tc t) ∧
    (∀ b, X.muC (X.VC s') b = ∫ t in Set.Ioi 0, Real.exp (-s' b * t) * X.fC t) ∧
    ∀ b b', X.GCC (X.VC s') b b' = ∫ t1 in Set.Ioi 0, ∫ t in Set.Ioi 0, ∫ t2 in Set.Ioi 0,
      Real.exp (-s' b * t1) * Real.exp (-s' b' * t2) * X.fCOC t1 t t2 :=
  thm_2_5_1_laplace_proof X s hs s' hs'

/-- **Theorem 2.4(2)**, joint conditioning, link to the density: `p` is the probability that both
open dwells are `≥ t₀`, and the conditional mean (of the first dwell and of the second) and the
conditional covariance are the ones of the density `f_OCO` restricted to this event. -/
theorem thm_2_4_2_joint_laplace [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) (t0 : ℝ)
    (ht0 : 0 ≤ t0) {m : ℕ} (s : Fin m → ℝ) (hs : ∀ a, 0 ≤ s a) :
    let avg := fun F : ℝ → ℝ → ℝ =>
      ∫ t1 in Set.Ici t0, ∫ tc in Set.Ioi 0, ∫ t2 in Set.Ici t0, F t1 t2 * X.fOCO t1 tc t2
    X.pJoint t0 = avg (fun _ _ => 1) ∧
    (∀ a, X.muOcond t0 (X.VOt t0 s) a =
      avg (fun t1 _ => Real.exp (-s a * (t1 - t0))) / avg (fun _ _ => 1)) ∧
    (∀ a, X.muOcond t0 (X.VOt t0 s) a =
      avg (fun _ t2 => Real.exp (-s a * (t2 - t0))) / avg (fun _ _ => 1)) ∧
    ∀ a b, X.covOOcond t0 (X.VOt t0 s) a b =
      avg (fun t1 t2 => Real.exp (-s a * (t1 - t0)) * Real.exp (-s b * (t2 - t0))) /
        avg (fun _ _ => 1) -
      avg (fun t1 _ => Real.exp (-s a * (t1 - t0))) / avg (fun _ _ => 1) *
        (avg (fun _ t2 => Real.exp (-s b * (t2 - t0))) / avg (fun _ _ => 1)) :=
  thm_2_4_2_joint_laplace_proof X t0 ht0 s hs

/-! ## Theorems 2.3(2), 2.4(3) and 2.5(1): the discrete formulas are probabilities of the frames -/

/-- **Theorem 2.3(2)**, the law of the runs. In the frames at step `h > 0`, an open run starts at
frame `s + 1` with probability `J_DT`. Given that, it ends with probability one, it has length `n`
with probability `p_O(n)`, and three successive runs have lengths `n, c, n'` with probability
`J_DT⁻¹ u_O^DTᵀ M_OO^{n−1} M_OC M_CC^{c−1} M_CO M_OO^{n'−1} u_O^DT`. Given also a length `≥ n₀`, the
length is `n₀ + k` with probability `m_k`. -/
theorem thm_2_3_2_run_law [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) {Pr : Measure Ω}
    {ξ : ℝ → Ω → O ⊕ C} (hξ : X.IsStationaryChain Pr ξ) (h : ℝ) (hh : 0 < h) (s : ℕ) :
    Pr.real {ω | OpenEntry (frames ξ h ω) s} = X.JDT h ∧
    (Pr[|{ω | OpenEntry (frames ξ h ω) s}]) {ω | runO (frames ξ h ω) s = 0} = 0 ∧
    (∀ n, 1 ≤ n → (Pr[|{ω | OpenEntry (frames ξ h ω) s}]).real
      {ω | runO (frames ξ h ω) s = n} = X.pO h n) ∧
    (∀ n c n', 1 ≤ n → 1 ≤ c → 1 ≤ n' → (Pr[|{ω | OpenEntry (frames ξ h ω) s}]).real
      {ω | runO (frames ξ h ω) s = n ∧ runOC (frames ξ h ω) s = c ∧
        runOCO (frames ξ h ω) s = n'} =
      (X.JDT h)⁻¹ * (X.uODT h ⬝ᵥ ((X.MOO h ^ (n - 1) * X.MOC h * X.MCC h ^ (c - 1) * X.MCO h *
        X.MOO h ^ (n' - 1)) *ᵥ X.uODT h))) ∧
    ∀ n0 k, 1 ≤ n0 →
      (Pr[|{ω | OpenEntry (frames ξ h ω) s ∧ n0 ≤ runO (frames ξ h ω) s}]).real
        {ω | runO (frames ξ h ω) s = n0 + k} = X.mO h n0 k :=
  thm_2_3_2_run_law_proof X hξ h hh s

/-- **Theorem 2.4(3)**, the covariance of the frames: given an open run that starts at frame
`s + 1`, the masked probes of this run and of the next open run both have the mean `μ_O^DT`, and
their covariance is `C_OO^DT`. -/
theorem thm_2_4_3_covariance [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) {Pr : Measure Ω}
    {ξ : ℝ → Ω → O ⊕ C} (hξ : X.IsStationaryChain Pr ξ) (h : ℝ) (hh : 0 < h) (s n0 : ℕ)
    (hn0 : 1 ≤ n0) {m : ℕ} (z : Fin m → ℝ) (hz : ∀ a, 0 < z a ∧ z a ≤ 1) (a b : Fin m) :
    ∫ ω, probe n0 (z a) (runO (frames ξ h ω) s) ∂Pr[|{ω | OpenEntry (frames ξ h ω) s}] =
      X.muODT h (X.VODT h n0 z) a ∧
    ∫ ω, probe n0 (z a) (runOCO (frames ξ h ω) s) ∂Pr[|{ω | OpenEntry (frames ξ h ω) s}] =
      X.muODT h (X.VODT h n0 z) a ∧
    cov[fun ω => probe n0 (z a) (runO (frames ξ h ω) s),
        fun ω => probe n0 (z b) (runOCO (frames ξ h ω) s);
        Pr[|{ω | OpenEntry (frames ξ h ω) s}]] = X.covOODT h (X.VODT h n0 z) a b :=
  thm_2_4_3_covariance_proof X hξ h hh s n0 hn0 z hz a b

/-- **Theorem 2.5(1)**, the cross covariances of the frames: at an open entry the open run and the
closed run after it have the covariance `C_OC^DT`, and at a closed entry the closed run and the open
run after it have the covariance `C_CO^DT`. -/
theorem thm_2_5_1_covariance [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) {Pr : Measure Ω}
    {ξ : ℝ → Ω → O ⊕ C} (hξ : X.IsStationaryChain Pr ξ) (h : ℝ) (hh : 0 < h) (s n0 : ℕ)
    (hn0 : 1 ≤ n0) {m k : ℕ} (z : Fin m → ℝ) (hz : ∀ a, 0 < z a ∧ z a ≤ 1) (w : Fin k → ℝ)
    (hw : ∀ b, 0 < w b ∧ w b ≤ 1) (a : Fin m) (b : Fin k) :
    cov[fun ω => probe n0 (z a) (runO (frames ξ h ω) s),
        fun ω => probe 1 (w b) (runOC (frames ξ h ω) s);
        Pr[|{ω | OpenEntry (frames ξ h ω) s}]] = X.covOCDT h (X.VODT h n0 z) (X.VCDT h w) a b ∧
    cov[fun ω => probe 1 (w b) (runC (frames ξ h ω) s),
        fun ω => probe n0 (z a) (runCO (frames ξ h ω) s);
        Pr[|{ω | ClosedEntry (frames ξ h ω) s}]] =
      X.covCODT h (X.VCDT h w) (X.VODT h n0 z) b a :=
  thm_2_5_1_covariance_proof X hξ h hh s n0 hn0 z hz w hw a b

/-! ## Theorem 2.4(4): box-truncated selection in a recording of fixed length -/

omit [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C] in
/-- **Theorem 2.4(4)**, the box is decided inside the recording. Let two records agree, open or
closed, on the frames `0, …, T − 1`. At an entry with `t_start = s + 1` and
`t_start + 2 L_O + L_C < T` the box event and the three run lengths are the same for both, and for
the paired boxes `t_start + L_O + L_C < T` is enough. -/
theorem thm_2_4_4_observed (y y' : ℕ → O ⊕ C) (T : ℕ)
    (hy : ∀ k < T, (y k).isLeft = (y' k).isLeft) (s LO LC : ℕ) :
    (s + 1 + 2 * LO + LC < T → (BoxOCO y s LO LC ↔ BoxOCO y' s LO LC) ∧
      (BoxOCO y s LO LC → runO y s = runO y' s ∧ runOC y s = runOC y' s ∧
        runOCO y s = runOCO y' s)) ∧
    (s + 1 + LO + LC < T → (BoxOC y s LO LC ↔ BoxOC y' s LO LC) ∧
      (BoxOC y s LO LC → runO y s = runO y' s ∧ runOC y s = runOC y' s) ∧
      (BoxCO y s LO LC ↔ BoxCO y' s LO LC) ∧
      (BoxCO y s LO LC → runC y s = runC y' s ∧ runCO y s = runCO y' s)) :=
  thm_2_4_4_observed_proof y y' T hy s LO LC

/-- **Theorem 2.4(4)**, one entry. Given an open run that starts at frame `s + 1`, the box event has
the probability `p_box > 0`, and given the box event the masked probes of the two open runs have the
mean `μ^box` and the covariance `C_OO^box`. -/
theorem thm_2_4_4_box_law [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) {Pr : Measure Ω}
    {ξ : ℝ → Ω → O ⊕ C} (hξ : X.IsStationaryChain Pr ξ) (h : ℝ) (hh : 0 < h) (s n0 LO LC : ℕ)
    (hn0 : 1 ≤ n0) (hLO : 1 ≤ LO) (hLC : 1 ≤ LC) {m : ℕ} (z : Fin m → ℝ) (a b : Fin m) :
    0 < X.pBox h LO LC ∧
    (Pr[|{ω | OpenEntry (frames ξ h ω) s}]).real {ω | BoxOCO (frames ξ h ω) s LO LC} =
      X.pBox h LO LC ∧
    ∫ ω, probe n0 (z a) (runO (frames ξ h ω) s) ∂Pr[|{ω | BoxOCO (frames ξ h ω) s LO LC}] =
      X.muBox h n0 LO LC z a ∧
    ∫ ω, probe n0 (z a) (runOCO (frames ξ h ω) s) ∂Pr[|{ω | BoxOCO (frames ξ h ω) s LO LC}] =
      X.muBox h n0 LO LC z a ∧
    cov[fun ω => probe n0 (z a) (runO (frames ξ h ω) s),
        fun ω => probe n0 (z b) (runOCO (frames ξ h ω) s);
        Pr[|{ω | BoxOCO (frames ξ h ω) s LO LC}]] = X.covBox h n0 LO LC z a b :=
  thm_2_4_4_box_law_proof X hξ h hh s n0 LO LC hn0 hLO hLC z a b

/-- **Theorem 2.4(4)**, the pooled sampler. In a recording of `T` frames keep every entry with
`t_start + 2 L_O + L_C < T`. For any function `F` of the two open runs, the expected sum of `F` over
the kept box events, divided by their expected number, is the box average of `F` at one entry. With
`F = ψ_a ψ_b`, `ψ_a`, `ψ_b` this gives the covariance `C_OO^box`. -/
theorem thm_2_4_4_pooled [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) {Pr : Measure Ω}
    {ξ : ℝ → Ω → O ⊕ C} (hξ : X.IsStationaryChain Pr ξ) (h : ℝ) (hh : 0 < h) (T n0 LO LC : ℕ)
    (hn0 : 1 ≤ n0) (hLO : 1 ≤ LO) (hLC : 1 ≤ LC) (hT : 1 + 2 * LO + LC < T) {m : ℕ}
    (z : Fin m → ℝ) (a b : Fin m) :
    let kept := (Finset.range T).filter (fun s => s + 1 + 2 * LO + LC < T)
    let pooled := fun F : ℕ → ℕ → ℝ =>
      (∫ ω, ∑ s ∈ kept, {ω | BoxOCO (frames ξ h ω) s LO LC}.indicator
        (fun ω => F (runO (frames ξ h ω) s) (runOCO (frames ξ h ω) s)) ω ∂Pr) /
      ∫ ω, ∑ s ∈ kept, {ω | BoxOCO (frames ξ h ω) s LO LC}.indicator (fun _ => (1 : ℝ)) ω ∂Pr
    (0 < ∫ ω, ∑ s ∈ kept, {ω | BoxOCO (frames ξ h ω) s LO LC}.indicator (fun _ => (1 : ℝ)) ω ∂Pr) ∧
    (∀ (F : ℕ → ℕ → ℝ) (s : ℕ), pooled F = ∫ ω, F (runO (frames ξ h ω) s)
      (runOCO (frames ξ h ω) s) ∂Pr[|{ω | BoxOCO (frames ξ h ω) s LO LC}]) ∧
    pooled (fun n n' => probe n0 (z a) n * probe n0 (z b) n') -
      pooled (fun n _ => probe n0 (z a) n) * pooled (fun _ n' => probe n0 (z b) n') =
        X.covBox h n0 LO LC z a b :=
  thm_2_4_4_pooled_proof X hξ h hh T n0 LO LC hn0 hLO hLC hT z a b

/-- **Theorem 2.4(4)**, box symmetry under time reversal. For all probes `f` of the open run and `g`
of the closed run, the box average over open-closed pairs at an open entry equals the one over
closed-open pairs at a closed entry, so `G_OC^box = (G_CO^box)ᵀ`; and in the box of triples the
pairs `(N_k^O, N_k^C)` and `(N_{k+1}^O, N_k^C)` have the same averages. -/
theorem thm_2_4_4_box_symm [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) {Pr : Measure Ω}
    {ξ : ℝ → Ω → O ⊕ C} (hξ : X.IsStationaryChain Pr ξ) (h : ℝ) (hh : 0 < h) (s s' LO LC : ℕ)
    (hLO : 1 ≤ LO) (hLC : 1 ≤ LC) (f g : ℕ → ℝ) :
    0 < Pr {ω | BoxOC (frames ξ h ω) s LO LC} ∧ 0 < Pr {ω | BoxCO (frames ξ h ω) s' LO LC} ∧
    ∫ ω, f (runO (frames ξ h ω) s) * g (runOC (frames ξ h ω) s)
        ∂Pr[|{ω | BoxOC (frames ξ h ω) s LO LC}] =
      ∫ ω, g (runC (frames ξ h ω) s') * f (runCO (frames ξ h ω) s')
        ∂Pr[|{ω | BoxCO (frames ξ h ω) s' LO LC}] ∧
    ∫ ω, f (runO (frames ξ h ω) s) * g (runOC (frames ξ h ω) s)
        ∂Pr[|{ω | BoxOCO (frames ξ h ω) s LO LC}] =
      ∫ ω, f (runOCO (frames ξ h ω) s) * g (runOC (frames ξ h ω) s)
        ∂Pr[|{ω | BoxOCO (frames ξ h ω) s LO LC}] :=
  thm_2_4_4_box_symm_proof X hξ h hh s s' LO LC hLO hLC f g

end ReversibleCTMC

/-- **Theorem 2.4(4)**, why the box is needed. For every chain with one open and one closed state
take a recording of six frames and the entry at frame `1`. Given a complete triple inside the
recording, the covariance of the probes of the two open runs is
`−a² (1 − z)² / (1 + 2a + b)²`, where `a` and `b` are the probabilities to stay open and to stay
closed for one step. So it is negative for every probe `z ≠ 1`, although the chain is reversible. -/
theorem thm_2_4_4_naive {Ω : Type*} [MeasurableSpace Ω] (X : ReversibleCTMC (Fin 1) (Fin 1))
    {Pr : Measure Ω} {ξ : ℝ → Ω → Fin 1 ⊕ Fin 1} (hξ : X.IsStationaryChain Pr ξ) (h : ℝ)
    (hh : 0 < h) (z : ℝ) :
    let a := X.P h (Sum.inl 0) (Sum.inl 0)
    let b := X.P h (Sum.inr 0) (Sum.inr 0)
    let covC := cov[fun ω => probe 1 z (runO (frames ξ h ω) 0),
      fun ω => probe 1 z (runOCO (frames ξ h ω) 0); Pr[|{ω | CompleteOCO (frames ξ h ω) 0 6}]]
    0 < Pr {ω | CompleteOCO (frames ξ h ω) 0 6} ∧
      covC = -(a ^ 2 * (1 - z) ^ 2 / (1 + 2 * a + b) ^ 2) ∧ (z ≠ 1 → covC < 0) :=
  thm_2_4_4_naive_proof X hξ h hh z

/-! ## Theorem 2.3(3): the inequalities are sufficient -/

/-- **Theorem 2.3(3).** A sequence satisfies the Hausdorff inequalities of order `d` if and only if
its entries `m_0, …, m_d` are the moments of a finite measure on `[0, 1]`. -/
theorem thm_2_3_3_characterization (m : ℕ → ℝ) (d : ℕ) :
    HausdorffLMI m d ↔ ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
      ∀ k ≤ d, m k = ∫ ρ, ρ ^ k ∂μ :=
  thm_2_3_3_characterization_proof m d

/-- **Theorem 2.3(3)**, the second inequality of the even case cannot be left out: for
`(m_0, m_1, m_2) = (1, 0.5, 0.9)` the matrix `H_0` is positive semidefinite, but there is no measure
on `[0, 1]` with these moments. -/
theorem thm_2_3_3_localizer (m : ℕ → ℝ) (h0 : m 0 = 1) (h1 : m 1 = 0.5) (h2 : m 2 = 0.9) :
    (hankel0 m 1).PosSemidef ∧ ¬ HausdorffLMI m 2 :=
  thm_2_3_3_localizer_proof m h0 h1 h2

/-! ## Confidence ellipsoids -/

/-- The Mahalanobis norms are the norms with the positive definite square root of `Σ`:
`mahal Σ x = ‖Σ^{-1/2} x‖₂` and `dualNorm Σ y = ‖Σ^{1/2} y‖₂`. -/
theorem mahal_eq_norm {ι : Type*} [Fintype ι] [DecidableEq ι] (Sig : Matrix ι ι ℝ)
    (hSig : Sig.PosDef) :
    ∃ R : Matrix ι ι ℝ, R.PosDef ∧ R * R = Sig ∧
      (∀ x, mahal Sig x = ‖WithLp.toLp 2 (R⁻¹ *ᵥ x)‖) ∧
      ∀ y, dualNorm Sig y = ‖WithLp.toLp 2 (R *ᵥ y)‖ :=
  mahal_eq_norm_proof Sig hSig

/-! ## Theorem 2.3(4): the program over the moment cone -/

/-- **Theorem 2.3(4)**, convexity and Slater interior: `𝒦_HH` is a convex cone, the objective is
convex, and the moments `1/(k+1)` of the uniform measure satisfy both inequalities strictly and lie
in the interior of `𝒦_HH`. -/
theorem thm_2_3_4_convex_slater (d : ℕ) (I : Finset ℕ) (Sig : Matrix I I ℝ) (hSig : Sig.PosDef)
    (mhat : I → ℝ) :
    Convex ℝ (khh d) ∧ (∀ c : ℝ, 0 ≤ c → ∀ m ∈ khh d, c • m ∈ khh d) ∧
    ConvexOn ℝ (khh d) (objHH I Sig mhat) ∧
    (let m : ℕ → ℝ := fun k => 1 / (k + 1)
     (∀ K, (hankel0 m K).PosDef ∧ (hankelL m K).PosDef ∧ (hankel1 m K).PosDef ∧
       (hankelD m K).PosDef) ∧ m ∈ interior (khh d)) :=
  thm_2_3_4_convex_slater_proof d I Sig hSig mhat

/-- **Theorem 2.3(4)**, attainment: if `m_0` is observed, then the infimum `z_HH` is attained, and
if `m_0 ≤ R` is required, then the program has a minimum for every set of observed moments. -/
theorem thm_2_3_4_attained (d : ℕ) (I : Finset ℕ) (hI : ∀ i ∈ I, i ≤ d) (Sig : Matrix I I ℝ)
    (hSig : Sig.PosDef) (mhat : I → ℝ) :
    (0 ∈ I → ∃ m ∈ khh d, objHH I Sig mhat m = zHH d I Sig mhat ∧
      ∀ m' ∈ khh d, objHH I Sig mhat m ≤ objHH I Sig mhat m') ∧
    ∀ R : ℝ, 0 ≤ R → ∃ m ∈ khh d, m 0 ≤ R ∧
      ∀ m' ∈ khh d, m' 0 ≤ R → objHH I Sig mhat m ≤ objHH I Sig mhat m' :=
  thm_2_3_4_attained_proof d I hI Sig hSig mhat

/-- **Theorem 2.3(4)**, without `m_0`: for `d = 2` with `m_1, m_2` observed, the projection of
`𝒦_HH` is not closed, and for `m̂ = (1, 0)`, `Σ = I` the infimum is `0` and is not attained. -/
theorem thm_2_3_4_not_attained :
    ¬ IsClosed ((fun (m : ℕ → ℝ) (i : ({1, 2} : Finset ℕ)) => m i) '' khh 2) ∧
    (let mhat : ({1, 2} : Finset ℕ) → ℝ := fun i => if (i : ℕ) = 1 then 1 else 0
     zHH 2 {1, 2} 1 mhat = 0 ∧ ∀ m ∈ khh 2, 0 < objHH {1, 2} 1 mhat m) :=
  thm_2_3_4_not_attained_proof

/-- **Theorem 2.3(4)**, strong duality: `z_HH` is the largest value of `−∑_i y_i m̂_i` over the
vectors `y` that vanish outside the observed moments, have `∑_k y_k ρ^k ≥ 0` on `[0, 1]` and
`‖Σ^{1/2} y‖₂ ≤ 1`. The largest value is attained. -/
theorem thm_2_3_4_duality (d : ℕ) (I : Finset ℕ) (hI : ∀ i ∈ I, i ≤ d) (Sig : Matrix I I ℝ)
    (hSig : Sig.PosDef) (mhat : I → ℝ) :
    IsGreatest {r : ℝ | ∃ y : ℕ → ℝ, (∀ i, i ∉ I → y i = 0) ∧
      (∀ ρ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ∑ k ∈ Finset.range (d + 1), y k * ρ ^ k) ∧
      dualNorm Sig (fun i : I => y i) ≤ 1 ∧ r = -∑ i : I, y i * mhat i} (zHH d I Sig mhat) :=
  thm_2_3_4_duality_proof d I hI Sig hSig mhat

/-- **Theorem 2.3(4)**, the certificate. If `z_HH > z ≥ 0`, then there is a vector `y`, zero outside
the observed moments, with `∑_k y_k ρ^k ≥ 0` on `[0, 1]` and
`∑_i y_i m̂_i < −z ‖Σ^{1/2} y‖₂`. It is nonnegative on `𝒦_HH` and negative on the whole ellipsoid of
radius `z`, so no reversible chain, at any step `h > 0` and any cutoff `n₀ ≥ 1`, has its run
sequence in that ellipsoid. -/
theorem thm_2_3_4_certificate (d : ℕ) (I : Finset ℕ) (hI : ∀ i ∈ I, i ≤ d) (Sig : Matrix I I ℝ)
    (hSig : Sig.PosDef) (mhat : I → ℝ) (z : ℝ) (hz : 0 ≤ z) (hzz : z < zHH d I Sig mhat) :
    (∃ y : ℕ → ℝ, (∀ i, i ∉ I → y i = 0) ∧
      (∀ ρ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ∑ k ∈ Finset.range (d + 1), y k * ρ ^ k) ∧
      ∑ i : I, y i * mhat i < -(z * dualNorm Sig (fun i : I => y i)) ∧
      (∀ m ∈ khh d, 0 ≤ ∑ i : I, y i * m i) ∧
      ∀ m : ℕ → ℝ, objHH I Sig mhat m ≤ z → ∑ i : I, y i * m i < 0) ∧
    ∀ (O C : Type u) [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C] [Nonempty O]
      [Nonempty C] (X : ReversibleCTMC O C) (h : ℝ) (n0 : ℕ), 0 < h → 1 ≤ n0 →
        z < objHH I Sig mhat (X.mO h n0) :=
  thm_2_3_4_certificate_proof d I hI Sig hSig mhat z hz hzz

/-! ## Theorem 2.5(2): the program over the positive semidefinite cone -/

/-- `svec` is an isometry from the symmetric `m × m` matrices with the trace product onto
`ℝ^{m(m+1)/2}`. -/
theorem svec_isometry (m : ℕ) :
    Fintype.card (SymIdx m) = m * (m + 1) / 2 ∧
    (∀ A B : Matrix (Fin m) (Fin m) ℝ, A.IsSymm → B.IsSymm → svec A ⬝ᵥ svec B = (A * B).trace) ∧
    (∀ A B : Matrix (Fin m) (Fin m) ℝ, A.IsSymm → B.IsSymm → svec A = svec B → A = B) ∧
    ∀ x : SymIdx m → ℝ, ∃ A : Matrix (Fin m) (Fin m) ℝ, A.IsSymm ∧ svec A = x :=
  svec_isometry_proof m

/-- **Theorem 2.5(2)**, the program: it is convex, the minimum `z_PSD` is attained, and it is the
largest value of `−⟨Y, Ĉ⟩` over `Y ⪰ 0` with `‖Σ_C^{1/2} svec Y‖₂ ≤ 1`, which is attained too. -/
theorem thm_2_5_2_program {m : ℕ} (Sig : Matrix (SymIdx m) (SymIdx m) ℝ) (hSig : Sig.PosDef)
    (Chat : Matrix (Fin m) (Fin m) ℝ) (hC : Chat.IsSymm) :
    ConvexOn ℝ {Cm : Matrix (Fin m) (Fin m) ℝ | Cm.PosSemidef}
      (fun Cm => mahal Sig (svec (Cm - Chat))) ∧
    (∃ Cm : Matrix (Fin m) (Fin m) ℝ, Cm.PosSemidef ∧
      mahal Sig (svec (Cm - Chat)) = zPSD Sig Chat ∧
      ∀ Cm' : Matrix (Fin m) (Fin m) ℝ, Cm'.PosSemidef →
        mahal Sig (svec (Cm - Chat)) ≤ mahal Sig (svec (Cm' - Chat))) ∧
    IsGreatest {r : ℝ | ∃ Y : Matrix (Fin m) (Fin m) ℝ, Y.PosSemidef ∧
      dualNorm Sig (svec Y) ≤ 1 ∧ r = -(Y * Chat).trace} (zPSD Sig Chat) :=
  thm_2_5_2_program_proof Sig hSig Chat hC

/-- **Theorem 2.5(2)**, the witness. If `z_PSD > z ≥ 0`, then there is `Y ⪰ 0` with
`⟨Y, Ĉ⟩ < −z ‖Σ_C^{1/2} svec Y‖₂`. It has `⟨Y, C_OO⟩ ≥ 0` for every reversible chain, in continuous
time and at every step `h > 0`, and `⟨Y, C⟩ < 0` on the whole ellipsoid of radius `z`, so no
reversible chain has its covariance in that ellipsoid. -/
theorem thm_2_5_2_witness {m : ℕ} (Sig : Matrix (SymIdx m) (SymIdx m) ℝ) (hSig : Sig.PosDef)
    (Chat : Matrix (Fin m) (Fin m) ℝ) (hC : Chat.IsSymm) (z : ℝ) (hz : 0 ≤ z)
    (hzz : z < zPSD Sig Chat) :
    ∃ Y : Matrix (Fin m) (Fin m) ℝ, Y.PosSemidef ∧
      (Y * Chat).trace < -(z * dualNorm Sig (svec Y)) ∧
      (∀ Cm ∈ ellipsoidC Sig Chat z, (Y * Cm).trace < 0) ∧
      ∀ (O C : Type u) [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C] [Nonempty O]
        [Nonempty C] (X : ReversibleCTMC O C) (V : Matrix (Fin m) O ℝ) (h : ℝ), 0 < h →
          0 ≤ (Y * X.covOO V).trace ∧ 0 ≤ (Y * X.covOODT h V).trace ∧
          X.covOO V ∉ ellipsoidC Sig Chat z ∧ X.covOODT h V ∉ ellipsoidC Sig Chat z :=
  thm_2_5_2_witness_proof Sig hSig Chat hC z hz hzz

/-! ## Theorem 2.5(3): positive definite compression over the whole ellipsoid -/

/-- **Theorem 2.5(3)**, exactness over the ellipsoid. For `Uᵀ U = I_k`, the compression `Uᵀ C U` is
positive definite for every `C` in the ellipsoid of radius `z` if and only if
`vᵀ Uᵀ Ĉ U v > z ‖Σ_C^{1/2} svec(U v vᵀ Uᵀ)‖₂` for every `v ≠ 0`; the norm on the right is
positive. -/
theorem thm_2_5_3_ellipsoid {m k : ℕ} (Sig : Matrix (SymIdx m) (SymIdx m) ℝ) (hSig : Sig.PosDef)
    (Chat : Matrix (Fin m) (Fin m) ℝ) (hC : Chat.IsSymm) (U : Matrix (Fin m) (Fin k) ℝ)
    (hU : Uᵀ * U = 1) (z : ℝ) (hz : 0 ≤ z) :
    (∀ v, v ≠ 0 → 0 < sweepD Sig U v) ∧
    ((∀ Cm ∈ ellipsoidC Sig Chat z, (Uᵀ * Cm * U).PosDef) ↔
      ∀ v, v ≠ 0 → z * sweepD Sig U v < sweepN Chat U v) :=
  thm_2_5_3_ellipsoid_proof Sig hSig Chat hC U hU z hz

/-- **Theorem 2.5(3)**, the certificate. If `Uᵀ C U ≻ 0` on the whole ellipsoid (or only on its
positive semidefinite part) and the covariance of a reversible chain lies in the ellipsoid, then
`r_gw ≥ k + 1`, and at step `h` `r_gw^DT ≥ k + 1` and `min(N_O, N_C) ≥ k + 1`. If `0` is not in the
ellipsoid and the covariance is, then `r_gw ≥ 2`, and the same at step `h`. -/
theorem thm_2_5_3_rank {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C]
    [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) {m k : ℕ}
    (Sig : Matrix (SymIdx m) (SymIdx m) ℝ) (Chat : Matrix (Fin m) (Fin m) ℝ) (z : ℝ)
    (U : Matrix (Fin m) (Fin k) ℝ) (hU : Uᵀ * U = 1) (V : Matrix (Fin m) O ℝ) (h : ℝ)
    (hh : 0 < h) :
    ((∀ Cm ∈ ellipsoidC Sig Chat z, Cm.PosSemidef → (Uᵀ * Cm * U).PosDef) →
      (∀ Cm ∈ ellipsoidC Sig Chat z, Cm.PosSemidef → k ≤ Cm.rank) ∧
      (X.covOO V ∈ ellipsoidC Sig Chat z → k + 1 ≤ X.gatewayRank) ∧
      (X.covOODT h V ∈ ellipsoidC Sig Chat z →
        k + 1 ≤ X.gatewayRankDT h ∧ k + 1 ≤ min (Fintype.card O) (Fintype.card C))) ∧
    (0 ∉ ellipsoidC Sig Chat z →
      (X.covOO V ∈ ellipsoidC Sig Chat z → 2 ≤ X.gatewayRank) ∧
      (X.covOODT h V ∈ ellipsoidC Sig Chat z → 2 ≤ X.gatewayRankDT h)) :=
  thm_2_5_3_rank_proof X Sig Chat z U hU V h hh

/-- **Theorem 2.5(3)**, `k = 2`: the minimum `z_{r ≤ 2}(U)` over the angles `[0, π)` is attained, and
`z_{r ≤ 2}(U) > z` holds if and only if `Uᵀ C U ≻ 0` on the whole ellipsoid of radius `z`. -/
theorem thm_2_5_3_angle {m : ℕ} (Sig : Matrix (SymIdx m) (SymIdx m) ℝ) (hSig : Sig.PosDef)
    (Chat : Matrix (Fin m) (Fin m) ℝ) (hC : Chat.IsSymm) (U : Matrix (Fin m) (Fin 2) ℝ)
    (hU : Uᵀ * U = 1) (z : ℝ) (hz : 0 ≤ z) :
    (∃ θ ∈ Set.Ico (0 : ℝ) Real.pi, sweepRatio Sig Chat U θ = zAngle Sig Chat U ∧
      ∀ θ' ∈ Set.Ico (0 : ℝ) Real.pi, sweepRatio Sig Chat U θ ≤ sweepRatio Sig Chat U θ') ∧
    (z < zAngle Sig Chat U ↔ ∀ Cm ∈ ellipsoidC Sig Chat z, (Uᵀ * Cm * U).PosDef) :=
  thm_2_5_3_angle_proof Sig hSig Chat hC U hU z hz

open Polynomial in
/-- **Theorem 2.5(3)**, the sweep. In `t = tan θ` the ratio is `N(t)/√D(t)` with polynomials `N` of
degree `≤ 2` and `D > 0` of degree `≤ 4`. Its critical points are the real roots of
`G = 2 N' D − N D'`, which has degree `≤ 4`. If `G ≠ 0`, there are at most four of them, and if
`G = 0`, the ratio is constant. In both cases the minimum over `[0, π)` is taken at `θ = π/2` or at
an angle whose tangent is a root of `G`, so it is enough to test these. -/
theorem thm_2_5_3_sweep {m : ℕ} (Sig : Matrix (SymIdx m) (SymIdx m) ℝ) (hSig : Sig.PosDef)
    (Chat : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin m) (Fin 2) ℝ) (hU : Uᵀ * U = 1) :
    ∃ N D : ℝ[X], N.natDegree ≤ 2 ∧ D.natDegree ≤ 4 ∧ (∀ t, 0 < D.eval t) ∧
      (∀ θ, Real.cos θ ≠ 0 →
        sweepRatio Sig Chat U θ = N.eval (Real.tan θ) / √(D.eval (Real.tan θ))) ∧
      (let G := 2 * derivative N * D - N * derivative D
       G.natDegree ≤ 4 ∧ (∀ t, deriv (fun r => N.eval r / √(D.eval r)) t = 0 ↔ G.eval t = 0) ∧
       (G ≠ 0 → G.roots.toFinset.card ≤ 4) ∧
       (G = 0 → ∀ θ, sweepRatio Sig Chat U θ = sweepRatio Sig Chat U (Real.pi / 2)) ∧
       (∃ θ ∈ Set.Ico (0 : ℝ) Real.pi, sweepRatio Sig Chat U θ = zAngle Sig Chat U ∧
         (θ = Real.pi / 2 ∨ G.eval (Real.tan θ) = 0)) ∧
       ∀ z : ℝ, z < zAngle Sig Chat U ↔ z < sweepRatio Sig Chat U (Real.pi / 2) ∧
         ∀ t, G.eval t = 0 → z < N.eval t / √(D.eval t)) :=
  thm_2_5_3_sweep_proof Sig hSig Chat U hU

/-! ## Corollary 2.8(1) in the frames -/

/-- **Corollary 2.8(1)** at step `h`: for a finite family of reversible molecules with common weights
the pooled covariance of the sampled runs is
`∑ α_m C_OO^{DT,(m)} + Cov_m(μ^{DT,(m)}) ⪰ 0`, and the pooled cross Gram matrices stay transposes of
each other. -/
theorem cor_2_8_1_frames {ι : Type*} [Fintype ι] {O C : ι → Type*} [∀ i, Fintype (O i)]
    [∀ i, Fintype (C i)] [∀ i, DecidableEq (O i)] [∀ i, DecidableEq (C i)]
    [∀ i, Nonempty (O i)] [∀ i, Nonempty (C i)]
    (X : ∀ i, ReversibleCTMC (O i) (C i)) (α : ι → ℝ) (hα : ∀ i, 0 ≤ α i) (hsum : ∑ i, α i = 1)
    {m k : ℕ} (z : Fin m → ℝ) (hz : ∀ a, 0 < z a ∧ z a ≤ 1) (w : Fin k → ℝ)
    (hw : ∀ b, 0 < w b ∧ w b ≤ 1) (h : ℝ) (hh : 0 < h) (n0 : ℕ) (hn0 : 1 ≤ n0) :
    (let V := fun i => (X i).VODT h n0 z
     let G := ∑ i, α i • (X i).GOODT h (V i)
     let μ := ∑ i, α i • (X i).muODT h (V i)
     G - vecMulVec μ μ = ∑ i, α i • (X i).covOODT h (V i) +
        ∑ i, α i • vecMulVec ((X i).muODT h (V i) - μ) ((X i).muODT h (V i) - μ) ∧
     (G - vecMulVec μ μ).PosSemidef) ∧
    (∑ i, α i • (X i).GOCDT h ((X i).VODT h n0 z) ((X i).VCDT h w)) =
      (∑ i, α i • (X i).GCODT h ((X i).VCDT h w) ((X i).VODT h n0 z))ᵀ :=
  cor_2_8_1_frames_proof X α hα hsum z hz w hw h hh n0 hn0

/-! ## Theorem 2.9: decay rate of the tail, and when the covariance stays zero -/

namespace ReversibleCTMC

variable {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C]

/-- **Theorem 2.9(2)**, the tail. The smallest rate `λ_min` (the least negated eigenvalue of `S_OO`)
is the decay rate of the open dwell: `−log ℙ(T^O ≥ t) / t → λ_min`. Under the reversible blocker it
is exactly `k_on` larger. -/
theorem thm_2_9_2_decay [Nonempty O] [Nonempty C] (X0 : ReversibleCTMC O C) (kon c : ℝ)
    (hkon : 0 < kon) (hc : 0 < c) (XL : ReversibleCTMC O (C ⊕ Unit))
    (hQ : XL.Q = blockerQ X0.Q kon (fun o => c * X0.pi (Sum.inl o))) :
    ∃ lmin : ℝ, 0 < lmin ∧ IsLeast {l : ℝ | -l ∈ spectrum ℝ X0.SOO} lmin ∧
      IsLeast {l : ℝ | -l ∈ spectrum ℝ XL.SOO} (lmin + kon) ∧
      Tendsto (fun t => -Real.log (X0.survO t) / t) atTop (𝓝 lmin) ∧
      Tendsto (fun t => -Real.log (XL.survO t) / t) atTop (𝓝 (lmin + kon)) :=
  thm_2_9_2_decay_proof X0 kon c hkon hc XL hQ

/-- **Theorem 2.9(3)**, when the covariance stays zero: under the reversible blocker `C_OO([L]) = 0`
for all probe grids if and only if `u_O(0)` is a multiple of `Π_O^{1/2} 𝟙_O`, that is, if all open
states have the same apo exit rate. For `N_O = 1` this always holds. -/
theorem thm_2_9_3_iff [Nonempty O] [Nonempty C] (X0 : ReversibleCTMC O C) (kon c : ℝ)
    (hkon : 0 < kon) (hc : 0 < c) (XL : ReversibleCTMC O (C ⊕ Unit))
    (hQ : XL.Q = blockerQ X0.Q kon (fun o => c * X0.pi (Sum.inl o))) :
    ((∀ (m : ℕ) (s : Fin m → ℝ), (∀ a, 0 ≤ s a) → XL.covOO (XL.VO s) = 0) ↔
      ∃ κ : ℝ, X0.uO = κ • X0.aO) ∧
    ((∃ κ : ℝ, X0.uO = κ • X0.aO) ↔ ∃ κ : ℝ, ∀ o, X0.rOutO o = κ) ∧
    (Fintype.card O = 1 → ∃ κ : ℝ, X0.uO = κ • X0.aO) :=
  thm_2_9_3_iff_proof X0 kon c hkon hc XL hQ

end ReversibleCTMC

/-! ## Remark 2.10: the median can increase -/

namespace ReversibleCTMC

/-- **Remark 2.10.** Two open states without a direct transition between them, with conditional apo
occupancies `(0.99, 0.01)` and exit rates `(0.01, 100)`, and the reversible blocker with
`k_on[L] = 2`. Each open dwell has exactly one median; it rises from `0.00703` to `0.13897`, while
both decay rates increase by `2` and the mean falls from `0.9902` to `0.3322`. -/
theorem rem_2_10 {C : Type*} [Fintype C] [DecidableEq C] (X0 : ReversibleCTMC (Fin 2) C)
    (h01 : X0.Q (Sum.inl 0) (Sum.inl 1) = 0)
    (hr0 : ∑ c, X0.Q (Sum.inl 0) (Sum.inr c) = 1 / 100)
    (hr1 : ∑ c, X0.Q (Sum.inl 1) (Sum.inr c) = 100)
    (hp0 : X0.pi (Sum.inl 0) / X0.piOtot = 99 / 100) (hp1 : X0.pi (Sum.inl 1) / X0.piOtot = 1 / 100)
    (c : ℝ) (hc : 0 < c) (XL : ReversibleCTMC (Fin 2) (C ⊕ Unit))
    (hQ : XL.Q = blockerQ X0.Q 2 (fun o => c * X0.pi (Sum.inl o))) :
    (∃ t0 tL : ℝ, (∀ t, 0 ≤ t → (X0.survO t = 1 / 2 ↔ t = t0)) ∧
      (∀ t, 0 ≤ t → (XL.survO t = 1 / 2 ↔ t = tL)) ∧
      |t0 - 0.00703| ≤ 0.000005 ∧ |tL - 0.13897| ≤ 0.000005 ∧ t0 < tL) ∧
    (∀ μ : ℝ, μ ∈ spectrum ℝ X0.SOO ↔ μ = -(1 / 100) ∨ μ = -100) ∧
    (∀ μ : ℝ, μ ∈ spectrum ℝ XL.SOO ↔ μ = -(1 / 100 + 2) ∨ μ = -(100 + 2)) ∧
    X0.meanO = 10000 / 10099 ∧ XL.meanO = 10000 / 30099 ∧
    |X0.meanO - 0.9902| ≤ 0.00005 ∧ |XL.meanO - 0.3322| ≤ 0.00005 ∧ XL.meanO < X0.meanO :=
  rem_2_10_proof X0 h01 hr0 hr1 hp0 hp1 c hc XL hQ

/-- **Remark 2.10**, the example exists: a chain with these data and its reversible blocker. -/
theorem rem_2_10_exists :
    ∃ (X0 : ReversibleCTMC (Fin 2) (Fin 1)) (c : ℝ) (XL : ReversibleCTMC (Fin 2) (Fin 1 ⊕ Unit)),
      X0.Q (Sum.inl 0) (Sum.inl 1) = 0 ∧ ∑ c, X0.Q (Sum.inl 0) (Sum.inr c) = 1 / 100 ∧
      ∑ c, X0.Q (Sum.inl 1) (Sum.inr c) = 100 ∧ X0.pi (Sum.inl 0) / X0.piOtot = 99 / 100 ∧
      X0.pi (Sum.inl 1) / X0.piOtot = 1 / 100 ∧ 0 < c ∧
      XL.Q = blockerQ X0.Q 2 (fun o => c * X0.pi (Sum.inl o)) :=
  rem_2_10_exists_proof

/-! ## Proposition 2.11: entry rate, pair count and recording time -/

variable {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C]
variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Proposition 2.11**, the entry rate. The expected number of open runs that start in `n` steps
of length `h` is `r_entry(h) · n h`. As `h → ∞`, `h r_entry(h) → π_O^tot π_C^tot > 0`, so `r_entry`
is of the exact order `1/h`, and the recording time `T_req = N_req / r_entry` for `N_req(h) > 0`
pairs satisfies `T_req(h) / (h N_req(h)) → 1 / (π_O^tot π_C^tot)`. -/
theorem prop_2_11_entry_rate [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) {Pr : Measure Ω}
    {ξ : ℝ → Ω → O ⊕ C} (hξ : X.IsStationaryChain Pr ξ) :
    (∀ (h : ℝ) (n : ℕ), 0 < h → ∫ ω, ({s | s < n ∧ OpenEntry (frames ξ h ω) s}.ncard : ℝ) ∂Pr =
      X.rEntry h * (n * h)) ∧
    0 < X.piOtot * ∑ c, X.pi (Sum.inr c) ∧
    Tendsto (fun h => h * X.rEntry h) atTop (𝓝 (X.piOtot * ∑ c, X.pi (Sum.inr c))) ∧
    X.rEntry =Θ[atTop] (fun h : ℝ => 1 / h) ∧
    ∀ Nreq : ℝ → ℝ, (∀ h, 0 < Nreq h) →
      Tendsto (fun h => Nreq h / X.rEntry h / (h * Nreq h)) atTop
        (𝓝 (1 / (X.piOtot * ∑ c, X.pi (Sum.inr c)))) :=
  prop_2_11_entry_rate_proof X hξ

end ReversibleCTMC

/-- **Proposition 2.11**, the pair count of the one-sided Gaussian test. Let `Φ(z_{1−α}) = 1 − α`,
`Φ(z_{1−β}) = 1 − β`. The test `Z > z_{1−α}` has level `α`, and for `Z ~ N(√N δ, 1)` its power is at
least `1 − β` if and only if `√N δ ≥ z_{1−α} + z_{1−β}`. If this sum is not negative, that is, if
`α + β ≤ 1`, the least such `N` is `⌈(z_{1−α} + z_{1−β})² / δ²⌉`. For `β = 1/2`, `z_{1−β} = 0`. -/
theorem prop_2_11_pair_count (α β za zb : ℝ) (hza : Phi za = 1 - α) (hzb : Phi zb = 1 - β) :
    (gaussianReal 0 1).real (Set.Ioi za) = α ∧
    (∀ (δ : ℝ) (N : ℕ), 1 - β ≤ (gaussianReal (√N * δ) 1).real (Set.Ioi za) ↔
      za + zb ≤ √N * δ) ∧
    (0 ≤ za + zb → ∀ δ : ℝ, 0 < δ →
      IsLeast {N : ℕ | 1 - β ≤ (gaussianReal (√N * δ) 1).real (Set.Ioi za)}
        ⌈(za + zb) ^ 2 / δ ^ 2⌉₊) ∧
    (0 ≤ za + zb → Tendsto (fun δ : ℝ => (⌈(za + zb) ^ 2 / δ ^ 2⌉₊ : ℝ) * δ ^ 2) (𝓝[>] 0)
      (𝓝 ((za + zb) ^ 2))) ∧
    (β = 1 / 2 → zb = 0) :=
  prop_2_11_pair_count_proof α β za zb hza hzb

/-- **Proposition 2.11**, under a central limit theorem. Let the whitened statistic `W_N` of `N`
pairs satisfy `W_N − √N δ_N → N(0, 1)` in distribution. If `√N δ_N → κ`, then the power of the test
`W_N > z_{1−α}` tends to `1 − Φ(z_{1−α} − κ)`, and this limit is at least `1 − β` if and only if
`κ ≥ z_{1−α} + z_{1−β}`. If `δ_N = δ > 0` is fixed, then `W_N / (√N δ) → 1` in probability: the
signal grows as `√N δ`. -/
theorem prop_2_11_clt {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (W : ℕ → Ω → ℝ) (hW : ∀ N, Measurable (W N)) (δ : ℕ → ℝ)
    (hclt : ∀ x : ℝ, Tendsto (fun N : ℕ => Pr.real {ω | W N ω - √N * δ N ≤ x}) atTop (𝓝 (Phi x)))
    (α β za zb : ℝ) (hza : Phi za = 1 - α) (hzb : Phi zb = 1 - β) :
    (∀ κ : ℝ, Tendsto (fun N : ℕ => √N * δ N) atTop (𝓝 κ) →
      Tendsto (fun N : ℕ => Pr.real {ω | za < W N ω}) atTop (𝓝 (1 - Phi (za - κ))) ∧
      (1 - β ≤ 1 - Phi (za - κ) ↔ za + zb ≤ κ)) ∧
    ∀ δ0 : ℝ, 0 < δ0 → (∀ N, δ N = δ0) → ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N : ℕ => Pr.real {ω | ε < |W N ω / (√N * δ0) - 1|}) atTop (𝓝 0) :=
  prop_2_11_clt_proof Pr W hW δ hclt α β za zb hza hzb

end GatingSDP
