-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Defs.Model
public import GatingSDP.Proofs.MainCones
public import GatingSDP.Proofs.BlockedChain
public import GatingSDP.Proofs.MainReversal
public import GatingSDP.Proofs.MainMore
public import GatingSDP.Proofs.MainCovariance
public import GatingSDP.Proofs.MainBlocker
public import GatingSDP.Proofs.ChainExists
public import GatingSDP.Proofs.BoxLaw
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.RingTheory.Polynomial.Bernstein

/-!
# The numbered results of Section 2

The theorems about the channel speak about a stationary reversible Markov chain with right-continuous
paths, which exists (`process_exists`). Dwells and runs are events of its paths, covariances are
integrals against the joint densities or covariances of the frames. No result of others is a
hypothesis. The proofs are in the folder `Proofs`.
-/

@[expose] public section

namespace GatingSDP

open Matrix MeasureTheory ProbabilityTheory Asymptotics Filter Topology

variable {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C] [Nonempty O]
  [Nonempty C] {Ω : Type*} [MeasurableSpace Ω]

/-- The process that the theorems below speak about exists for every reversible chain with at least
one open and one closed state. -/
theorem process_exists (X : ReversibleCTMC O C) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Pr : Measure Ω) (ξ : ℝ → Ω → O ⊕ C),
      X.IsStationaryChain Pr ξ :=
  ReversibleCTMC.sec_2_1_exists_proof X

/-- **Theorem 2.2**, the dwell densities. Given an opening between `s` and `s + h`, the channel
stays open for a further time `t` with a probability that tends to `∫_t^∞ f_O` as `h ↓ 0`; the same
for closings and `f_C`. -/
theorem theorem_2_2_density (X : ReversibleCTMC O C) {Pr : Measure Ω} {ξ : ℝ → Ω → O ⊕ C}
    (hξ : X.IsStationaryChain Pr ξ) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Tendsto (fun h => Pr.real (ClosedAt ξ s ∩ OpenOn ξ (s + h) (s + h + t)) /
      Pr.real (ClosedAt ξ s ∩ OpenAt ξ (s + h))) (𝓝[>] 0) (𝓝 (∫ r in Set.Ici t, X.fO r)) ∧
    Tendsto (fun h => Pr.real (OpenAt ξ s ∩ ClosedOn ξ (s + h) (s + h + t)) /
      Pr.real (OpenAt ξ s ∩ ClosedAt ξ (s + h))) (𝓝[>] 0) (𝓝 (∫ r in Set.Ici t, X.fC r)) :=
  ReversibleCTMC.theorem_2_2_density_proof X hξ s t hs ht

/-- **Theorem 2.2(1).** With orthonormal eigenvectors `v_a` of `S_OO` for `−λ_a < 0`,
`f_O(t) = ∑_a (u_Oᵀ v_a)²/J · e^{−λ_a t}` and `∫ λ⁻¹ dμ_O = 1`; the same for closed dwells. -/
theorem theorem_2_2_1 (X : ReversibleCTMC O C) :
    (∃ (lam : O → ℝ) (v : O → O → ℝ), (∀ a b, v a ⬝ᵥ v b = if a = b then 1 else 0) ∧
      (∀ a, 0 < lam a ∧ X.SOO *ᵥ v a = -lam a • v a) ∧
      (∀ t, 0 ≤ t → X.fO t = ∑ a, (X.uO ⬝ᵥ v a) ^ 2 / X.J * Real.exp (-lam a * t)) ∧
      ∑ a, (X.uO ⬝ᵥ v a) ^ 2 / X.J / lam a = 1) ∧
    ∃ (lam : C → ℝ) (v : C → C → ℝ), (∀ a b, v a ⬝ᵥ v b = if a = b then 1 else 0) ∧
      (∀ a, 0 < lam a ∧ X.SCC *ᵥ v a = -lam a • v a) ∧
      (∀ t, 0 ≤ t → X.fC t = ∑ a, (X.uC ⬝ᵥ v a) ^ 2 / X.J * Real.exp (-lam a * t)) ∧
      ∑ a, (X.uC ⬝ᵥ v a) ^ 2 / X.J / lam a = 1 :=
  ReversibleCTMC.theorem_2_2_1_proof X

/-- **Theorem 2.2(2), (3)**, for open and for closed dwells. With `S r = ∫_r^∞ f = ℙ(T ≥ r)`, `r ≥ 0`, the density
of `T - t₀` given `T ≥ t₀ ≥ 0` has the weights `w'_a = e^{−λ_a t₀} w_a / S t₀ ≥ 0`, and the bins `[lo, hi)` and
`[lo, ∞)` with `t₀ ≤ lo ≤ hi` have the conditional probabilities `∑_a (w'_a/λ_a) a(λ_a)`. -/
theorem theorem_2_2_2 (X : ReversibleCTMC O C) (f : ℝ → ℝ) (hf : f = X.fO ∨ f = X.fC) :
    ∃ (n : ℕ) (lam w : Fin n → ℝ), (∀ a, 0 < lam a ∧ 0 ≤ w a) ∧ ∑ a, w a / lam a = 1 ∧
      (∀ t, 0 ≤ t → f t = ∑ a, w a * Real.exp (-lam a * t)) ∧ ∀ t0, 0 ≤ t0 →
        let S := fun r => ∫ t in Set.Ici r, f t
        let w' := fun a => Real.exp (-lam a * t0) / S t0 * w a
        0 < S t0 ∧ ∑ a, w' a / lam a = 1 ∧
        (∀ r, 0 ≤ r → f (t0 + r) / S t0 = ∑ a, w' a * Real.exp (-lam a * r)) ∧
        ∀ lo, t0 ≤ lo → S lo / S t0 = ∑ a, w' a / lam a * Real.exp (-lam a * (lo - t0)) ∧
          ∀ hi, lo ≤ hi → (∫ t in Set.Ico lo hi, f t) / S t0 = ∑ a, w' a / lam a *
            (Real.exp (-lam a * (lo - t0)) - Real.exp (-lam a * (hi - t0))) :=
  ReversibleCTMC.theorem_2_2_2_proof X f hf

/-- **Theorem 2.2(3)**, the certificate, for open and for closed dwells. Bins `[τ_k, τ_{k+1})`, `k <
N`, `0 ≤ τ_0 < τ_1 < ⋯`, and the tail bin `[τ_N, ∞)`: if `yᵀ a(λ) ≥ 0` for all `λ > 0`, then `yᵀ q ≥
0`. For bins of width `Δ`, `yᵀ a(λ) = P_y(e^{−λΔ})` with `P_y(x) = y₀ + ∑_k (y_k − y_{k−1}) x^k`. -/
theorem theorem_2_2_3 (X : ReversibleCTMC O C) (f : ℝ → ℝ) (hf : f = X.fO ∨ f = X.fC) (N : ℕ)
    (y : ℕ → ℝ) :
    let ya := fun (τ : ℕ → ℝ) (lam : ℝ) => (∑ k ∈ Finset.range N, y k *
      (Real.exp (-lam * (τ k - τ 0)) - Real.exp (-lam * (τ (k + 1) - τ 0)))) +
        y N * Real.exp (-lam * (τ N - τ 0))
    (∀ τ : ℕ → ℝ, 0 ≤ τ 0 → StrictMono τ → (∀ lam, 0 < lam → 0 ≤ ya τ lam) →
      0 ≤ ((∑ k ∈ Finset.range N, y k * ∫ t in Set.Ico (τ k) (τ (k + 1)), f t) +
        y N * ∫ t in Set.Ici (τ N), f t) / ∫ t in Set.Ici (τ 0), f t) ∧
    ∀ t0 Δ lam : ℝ, 0 ≤ t0 → 0 < Δ → 0 < lam → ya (fun k => t0 + k * Δ) lam =
      y 0 + ∑ k ∈ Finset.Icc 1 N, (y k - y (k - 1)) * Real.exp (-lam * Δ) ^ k :=
  ReversibleCTMC.theorem_2_2_3_proof X f hf N y

/-- **Theorem 2.2(3)**, the check of `P_y` without a grid: a polynomial is nonnegative on `[0, 1]`
if and only if it is so at `0`, at `1` and at the roots of its derivative in `(0, 1)`. Nonnegative
coefficients in a Bernstein basis are sufficient. -/
theorem theorem_2_2_3_check (P : Polynomial ℝ) :
    ((∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ P.eval x) ↔ 0 ≤ P.eval 0 ∧ 0 ≤ P.eval 1 ∧
      ∀ r ∈ Set.Ioo (0 : ℝ) 1, P.derivative.eval r = 0 → 0 ≤ P.eval r) ∧
    ∀ (n : ℕ) (b : ℕ → ℝ), (∀ k, 0 ≤ b k) →
      P = ∑ k ∈ Finset.range (n + 1), Polynomial.C (b k) * bernsteinPolynomial ℝ n k →
        ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ P.eval x :=
  thm_2_2_3_check_proof P

/-- **Theorem 2.3(1).** For every step `h > 0`: `P = e^{Qh}` is stochastic with positive entries and
reversible, `M = Π^{1/2} P Π^{-1/2}` is symmetric, `0 ≺ M ⪯ I`, `0 ≺ M_OO ≺ I`, `0 ≺ M_CC ≺ I`. -/
theorem theorem_2_3_1 (X : ReversibleCTMC O C) (h : ℝ) (hh : 0 < h) :
    (∀ i, ∑ j, X.P h i j = 1) ∧ (∀ i j, 0 < X.P h i j) ∧
    (∀ i j, X.pi i * X.P h i j = X.pi j * X.P h j i) ∧
    (∀ i j, X.M h i j = X.sqrtPi i * X.P h i j / X.sqrtPi j) ∧ (X.M h).IsSymm ∧
    (X.M h).PosDef ∧ (1 - X.M h).PosSemidef ∧ (X.MOO h).PosDef ∧ (1 - X.MOO h).PosDef ∧
    (X.MCC h).PosDef ∧ (1 - X.MCC h).PosDef :=
  ReversibleCTMC.theorem_2_3_1_proof X h hh

/-- **Theorem 2.3(2)**, the law of an open run of the frames that starts at frame `s + 1`. It starts
there with probability `J_DT > 0`, and has length `n` with the printed probability `∑_a ν_a (1 −
ρ_a) ρ_a^{n−1}`, `ρ_a ∈ (0, 1)`, `∑_a ν_a = 1`. Given a length `≥ n₀ ≥ 1` the weights are multiplied
by `ρ_a^{n₀−1}` and divided by `ℙ(N^O ≥ n₀)`. -/
theorem theorem_2_3_2 (X : ReversibleCTMC O C) {Pr : Measure Ω} {ξ : ℝ → Ω → O ⊕ C}
    (hξ : X.IsStationaryChain Pr ξ) (h : ℝ) (hh : 0 < h) (s : ℕ) :
    let E := {ω | OpenEntry (frames ξ h ω) s}
    let N := fun ω => runO (frames ξ h ω) s
    X.uODT h = (1 - X.MOO h) *ᵥ X.aO ∧ Pr.real E = X.JDT h ∧ 0 < X.JDT h ∧
    ∃ ρ ν : O → ℝ, (∀ a, 0 < ρ a ∧ ρ a < 1 ∧ 0 ≤ ν a) ∧ ∑ a, ν a = 1 ∧
      (∀ n, 1 ≤ n → (Pr[|E]).real {ω | N ω = n} =
          (X.JDT h)⁻¹ * (X.uODT h ⬝ᵥ (X.MOO h ^ (n - 1) *ᵥ X.uODT h)) ∧
        (Pr[|E]).real {ω | N ω = n} = ∑ a, ν a * (1 - ρ a) * ρ a ^ (n - 1)) ∧
      ∀ n0, 1 ≤ n0 → 0 < (Pr[|E]).real {ω | n0 ≤ N ω} ∧
        ∀ k, (Pr[|E ∩ {ω | n0 ≤ N ω}]).real {ω | N ω = n0 + k} =
          ∑ a, ν a * (1 - ρ a) * ρ a ^ (n0 - 1) / (Pr[|E]).real {ω | n0 ≤ N ω} * ρ a ^ k :=
  ReversibleCTMC.theorem_2_3_2_proof X hξ h hh s

/-- **Theorem 2.3(3)**, for the chain: the sequence `m_k = ℙ(N^O = n₀ + k ∣ N^O ≥ n₀)`, `n₀ ≥ 1`,
satisfies the Hausdorff inequalities of every order. -/
theorem theorem_2_3_3_chain (X : ReversibleCTMC O C) {Pr : Measure Ω} {ξ : ℝ → Ω → O ⊕ C}
    (hξ : X.IsStationaryChain Pr ξ) (h : ℝ) (hh : 0 < h) (s n0 : ℕ) (hn0 : 1 ≤ n0) (d : ℕ) :
    HausdorffLMI (fun k => (Pr[|{ω | OpenEntry (frames ξ h ω) s ∧ n0 ≤ runO (frames ξ h ω) s}]).real
      {ω | runO (frames ξ h ω) s = n0 + k}) d :=
  ReversibleCTMC.theorem_2_3_3_chain_proof X hξ h hh s n0 hn0 d

/-- **Theorem 2.3(3)**, the characterization: `m_0, …, m_d` are the moments of a finite measure on
`[0, 1]` if and only if the Hausdorff inequalities of order `d` hold. -/
theorem theorem_2_3_3 (m : ℕ → ℝ) (d : ℕ) :
    (∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
      ∀ k ≤ d, m k = ∫ ρ, ρ ^ k ∂μ) ↔ HausdorffLMI m d :=
  theorem_2_3_3_proof m d

/-- **Theorem 2.3(3)**, the cone is an outer one: `m_k = 1/10` satisfies all inequalities, with sum
`≤ 1` for `d ≤ 9`, but is no sum `∑_a w_a ρ_a^k` with `ρ_a ∈ (0, 1)`, `w_a ≥ 0`. And the localizer
is needed: `(1, 0.5, 0.9)` has `H_0 ⪰ 0`, but no measure on `[0, 1]` has these moments. -/
theorem theorem_2_3_3_outer :
    (∀ d, HausdorffLMI (fun _ => 1 / 10) d) ∧
    (∀ d ≤ 9, ∑ _k ∈ Finset.range (d + 1), (1 / 10 : ℝ) ≤ 1) ∧
    (∀ (n : ℕ) (ρ w : Fin n → ℝ), (∀ a, 0 < ρ a ∧ ρ a < 1 ∧ 0 ≤ w a) →
      ¬ ∀ k ≤ 1, (1 / 10 : ℝ) = ∑ a, w a * ρ a ^ k) ∧
    ∀ m : ℕ → ℝ, m 0 = 1 → m 1 = 0.5 → m 2 = 0.9 → (hankel0 m 1).PosSemidef ∧
      ¬ ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
        ∀ k ≤ 2, m k = ∫ ρ, ρ ^ k ∂μ :=
  theorem_2_3_3_outer_proof

/-- **Theorem 2.3(4)**, the program over `𝒦_HH`, `Σ ≻ 0`, observed moments `i ∈ I`, `i ≤ d`: it is
convex, the uniform moments `1/(k+1)` are interior, the infimum is attained if `m_0` is observed,
and the program with `m_0 ≤ R`, `R ≥ 0`, has a minimum. Without `m_0` the projection need not be
closed and the infimum need not be attained: `d = 2`, `I = {1, 2}`, `Σ = 1`, `m̂ = (1, 0)`. -/
theorem theorem_2_3_4_program :
    (∀ (d : ℕ) (I : Finset ℕ), (∀ i ∈ I, i ≤ d) → ∀ Sig : Matrix I I ℝ, Sig.PosDef →
      ∀ mhat : I → ℝ, Convex ℝ (khh d) ∧ ConvexOn ℝ (khh d) (objHH I Sig mhat) ∧
        (fun k : ℕ => (1 : ℝ) / (k + 1)) ∈ interior (khh d) ∧
        (0 ∈ I → ∃ m ∈ khh d, objHH I Sig mhat m = zHH d I Sig mhat) ∧
        ∀ R : ℝ, 0 ≤ R → ∃ m ∈ khh d, m 0 ≤ R ∧
          ∀ m' ∈ khh d, m' 0 ≤ R → objHH I Sig mhat m ≤ objHH I Sig mhat m') ∧
    ¬ IsClosed ((fun (m : ℕ → ℝ) (i : ({1, 2} : Finset ℕ)) => m i) '' khh 2) ∧
    (let mhat : ({1, 2} : Finset ℕ) → ℝ := fun i => if (i : ℕ) = 1 then 1 else 0
     zHH 2 {1, 2} 1 mhat = 0 ∧ ∀ m ∈ khh 2, 0 < objHH {1, 2} 1 mhat m) :=
  theorem_2_3_4_program_proof

/-- **Theorem 2.3(4)**, duality, `Σ ≻ 0`, `i ≤ d` for `i ∈ I`. `z_HH` is the largest `−∑_i y_i m̂_i`
over the `y` that vanish on omitted moments, have `∑_k y_k ρ^k ≥ 0` on `[0, 1]` and `‖Σ^{1/2} y‖₂ ≤
1`. If `z_HH > z ≥ 0`, such a `y` separates: `∑_i y_i m_i ≥ 0` on `𝒦_HH` and `< 0` on the ellipsoid
of radius `z`, so the ellipsoid contains no point of `𝒦_HH`, in particular (Theorem 2.3(3)) no run
sequence of a reversible chain. -/
theorem theorem_2_3_4_duality (d : ℕ) (I : Finset ℕ) (hI : ∀ i ∈ I, i ≤ d) (Sig : Matrix I I ℝ)
    (hSig : Sig.PosDef) (mhat : I → ℝ) :
    let dual := fun y : ℕ → ℝ => (∀ i, i ∉ I → y i = 0) ∧
      ∀ ρ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ∑ k ∈ Finset.range (d + 1), y k * ρ ^ k
    IsGreatest {r : ℝ | ∃ y, dual y ∧ dualNorm Sig (fun i : I => y i) ≤ 1 ∧
      r = -∑ i : I, y i * mhat i} (zHH d I Sig mhat) ∧
    ∀ z, 0 ≤ z → z < zHH d I Sig mhat → (∃ y, dual y ∧
      ∑ i : I, y i * mhat i < -(z * dualNorm Sig (fun i : I => y i)) ∧
      (∀ m ∈ khh d, 0 ≤ ∑ i : I, y i * m i) ∧
      ∀ m, objHH I Sig mhat m ≤ z → ∑ i : I, y i * m i < 0) ∧
      ∀ m ∈ khh d, z < objHH I Sig mhat m :=
  theorem_2_3_4_duality_proof d I hI Sig hSig mhat

/-- **Theorem 2.4**, the joint density. Given an opening between `s` and `a = s + h`, the channel is open on
`[a, a + t₁]`, closed on `[b, b + t_c]` with `b = a + t₁ + δ`, open on `[c, c + t₂]` with `c = b + t_c + δ`, and
closed at `c + t₂ + δ` with probability `f_OCO(t₁, t_c, t₂) δ³ + o(δ³)` as `h` and `δ` decrease to `0`. -/
theorem theorem_2_4_density (X : ReversibleCTMC O C) {Pr : Measure Ω} {ξ : ℝ → Ω → O ⊕ C}
    (hξ : X.IsStationaryChain Pr ξ) (s t1 tc t2 : ℝ) (hs : 0 ≤ s) (ht1 : 0 ≤ t1) (htc : 0 ≤ tc)
    (ht2 : 0 ≤ t2) :
    Tendsto (fun p : ℝ × ℝ =>
      let a := s + p.1
      let b := a + t1 + p.2
      let c := b + tc + p.2
      Pr.real (ClosedAt ξ s ∩ OpenOn ξ a (a + t1) ∩ ClosedOn ξ b (b + tc) ∩ OpenOn ξ c (c + t2) ∩
        ClosedAt ξ (c + t2 + p.2)) / Pr.real (ClosedAt ξ s ∩ OpenAt ξ a) / p.2 ^ 3)
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (X.fOCO t1 tc t2)) :=
  ReversibleCTMC.theorem_2_4_density_proof X hξ s t1 tc t2 hs ht1 htc ht2

/-- **Theorem 2.4(1), (2)**, masked probes, rates `s_a ≥ 0`, cutoff `t₀ ≥ 0` (`t₀ = 0` is part (1)).
With `R = (−S_CC)^{1/2}`, `B = S_OC R⁻¹`, `x = R Π_C^{1/2} 𝟙` and the probe matrix `V`: `C_OO = J⁻¹
V B (I − x xᵀ/‖x‖²) Bᵀ Vᵀ ⪰ 0` and `rank C_OO ≤ r_gw − 1`. -/
theorem theorem_2_4_1 (X : ReversibleCTMC O C) (t0 : ℝ) (ht0 : 0 ≤ t0) {m : ℕ} (s : Fin m → ℝ)
    (hs : ∀ a, 0 ≤ s a) :
    let cov := covTriple X.fO X.fOCO fun a => expProbe t0 (s a)
    let V : Matrix (Fin m) O ℝ := Matrix.of fun a =>
      (X.uO ᵥ* NormedSpace.exp (t0 • X.SOO)) ᵥ* (s a • (1 : Matrix O O ℝ) - X.SOO)⁻¹
    cov.PosSemidef ∧ cov.rank + 1 ≤ X.gatewayRank ∧
    ∃ R : Matrix C C ℝ, R.PosDef ∧ R * R = -X.SCC ∧
      (let B := X.SOC * R⁻¹
       let x := R *ᵥ X.aC
       B.rank = X.gatewayRank ∧ x ⬝ᵥ x = X.J ∧ B *ᵥ x = X.uO ∧ x = Bᵀ *ᵥ X.aO ∧
       cov = X.J⁻¹ • (V * B * (1 - (x ⬝ᵥ x)⁻¹ • vecMulVec x x) * Bᵀ * Vᵀ)) :=
  ReversibleCTMC.theorem_2_4_1_proof X t0 ht0 s hs

/-- **Theorem 2.4(2)**, both open dwells `≥ t₀ ≥ 0`, rates `s_a ≥ 0`. With `F = V B/√J` and `b = Bᵀ
(−S_OO)⁻¹ e^{S_OO t₀} u_O/√J`, this event has the probability `p = ‖b‖² ≥ ℙ(T^O ≥ t₀)²`, with
equality if `r_gw = 1` or if all open states have one exit rate, and the conditional covariance is
`p⁻¹ F (I − b bᵀ/p) Fᵀ ⪰ 0` with rank `≤ r_gw − 1`. -/
theorem theorem_2_4_2 (X : ReversibleCTMC O C) (t0 : ℝ) (ht0 : 0 ≤ t0) {m : ℕ} (s : Fin m → ℝ)
    (hs : ∀ a, 0 ≤ s a) :
    let φ := fun a => expProbe t0 (s a)
    let e := fun _ : Fin 1 => expProbe t0 0
    let p := gramTriple X.fOCO e e 0 0
    let cov : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun a b => gramTriple X.fOCO φ φ a b / p -
      gramTriple X.fOCO φ e a 0 / p * (gramTriple X.fOCO e φ 0 b / p)
    let S := ∫ t in Set.Ici t0, X.fO t
    0 < p ∧ S ^ 2 ≤ p ∧ (X.gatewayRank = 1 ∨ (∃ κ : ℝ, X.uO = κ • X.aO) → p = S ^ 2) ∧
    cov.PosSemidef ∧ cov.rank + 1 ≤ X.gatewayRank ∧
    ∃ R : Matrix C C ℝ, R.PosDef ∧ R * R = -X.SCC ∧
      (let F := (√X.J)⁻¹ • ((Matrix.of fun a => (X.uO ᵥ* NormedSpace.exp (t0 • X.SOO)) ᵥ*
         (s a • (1 : Matrix O O ℝ) - X.SOO)⁻¹) * (X.SOC * R⁻¹))
       let b := (√X.J)⁻¹ • ((X.SOC * R⁻¹)ᵀ *ᵥ
         ((-X.SOO)⁻¹ *ᵥ (NormedSpace.exp (t0 • X.SOO) *ᵥ X.uO)))
       p = b ⬝ᵥ b ∧ cov = p⁻¹ • (F * (1 - p⁻¹ • vecMulVec b b) * Fᵀ)) :=
  ReversibleCTMC.theorem_2_4_2_proof X t0 ht0 s hs

/-- **Theorem 2.4(3)**, the frames at any step `h > 0`: the covariance of the masked probes (`n₀ ≥
1`, `0 < z_a ≤ 1`) of two successive open runs is `J_DT⁻¹ V B (I − x xᵀ/‖x‖²) Bᵀ Vᵀ ⪰ 0` with `R =
(I − M_CC)^{1/2}`, `B = M_OC R⁻¹`, `x = R Π_C^{1/2} 𝟙`, and its rank is at most `rank P_OC − 1`. -/
theorem theorem_2_4_3 (X : ReversibleCTMC O C) {Pr : Measure Ω} {ξ : ℝ → Ω → O ⊕ C}
    (hξ : X.IsStationaryChain Pr ξ) (h : ℝ) (hh : 0 < h) (s n0 : ℕ) (hn0 : 1 ≤ n0) {m : ℕ}
    (z : Fin m → ℝ) (hz : ∀ a, 0 < z a ∧ z a ≤ 1) :
    let cov := covRuns Pr (frames ξ h) s {ω | OpenEntry (frames ξ h ω) s} fun a => probe n0 (z a)
    let V : Matrix (Fin m) O ℝ := Matrix.of fun a =>
      (X.uODT h ᵥ* X.MOO h ^ (n0 - 1)) ᵥ* (1 - z a • X.MOO h)⁻¹
    cov.PosSemidef ∧ cov.rank + 1 ≤ (X.POC h).rank ∧ (X.POC h).rank = (X.MOC h).rank ∧
    (X.POC h).rank ≤ min (Fintype.card O) (Fintype.card C) ∧
    ∃ R : Matrix C C ℝ, R.PosDef ∧ R * R = 1 - X.MCC h ∧
      (let B := X.MOC h * R⁻¹
       let x := R *ᵥ X.aC
       B.rank = (X.POC h).rank ∧ x ⬝ᵥ x = X.JDT h ∧ B *ᵥ x = X.uODT h ∧ x = Bᵀ *ᵥ X.aO ∧
       cov = (X.JDT h)⁻¹ • (V * B * (1 - (x ⬝ᵥ x)⁻¹ • vecMulVec x x) * Bᵀ * Vᵀ)) :=
  ReversibleCTMC.theorem_2_4_3_proof X hξ h hh s n0 hn0 z hz

omit [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C] [Nonempty O] [Nonempty C] in
/-- **Theorem 2.4(4)**, the box is decided inside the recording: if two records agree, open or
closed, on the frames `0, …, T − 1`, then at an entry with `t_start = s + 1`, `t_start + 2 L_O + L_C
< T`, the box event happens for both or for neither, and if it happens, the three run lengths are
the same for both; for pairs `t_start + L_O + L_C < T` is enough. -/
theorem theorem_2_4_4_observed (y y' : ℕ → O ⊕ C) (T : ℕ)
    (hy : ∀ k < T, (y k).isLeft = (y' k).isLeft) (s LO LC : ℕ) :
    (s + 1 + 2 * LO + LC < T → BoxOCO y s LO LC → BoxOCO y' s LO LC ∧ runO y s = runO y' s ∧
      runOC y s = runOC y' s ∧ runOCO y s = runOCO y' s) ∧
    (s + 1 + LO + LC < T →
      (BoxOC y s LO LC → BoxOC y' s LO LC ∧ runO y s = runO y' s ∧ runOC y s = runOC y' s) ∧
      (BoxCO y s LO LC → BoxCO y' s LO LC ∧ runC y s = runC y' s ∧ runCO y s = runCO y' s)) :=
  ReversibleCTMC.theorem_2_4_4_observed_proof y y' T hy s LO LC

/-- **Theorem 2.4(4)**, the covariance in the box, `L_O, L_C, n₀ ≥ 1`, `0 < z_a ≤ 1`. Given an entry
the box event has the probability `p_box = J_DT⁻¹ wᵀ K w > 0`, and with `G = K^{1/2}`, `g = G w` the
covariance given the box event is `(p_box J_DT)⁻¹ V G (I − g gᵀ/‖g‖²) G Vᵀ ⪰ 0` with rank `≤ rank
P_OC − 1`. -/
theorem theorem_2_4_4_box (X : ReversibleCTMC O C) {Pr : Measure Ω} {ξ : ℝ → Ω → O ⊕ C}
    (hξ : X.IsStationaryChain Pr ξ) (h : ℝ) (hh : 0 < h) (s n0 LO LC : ℕ) (hn0 : 1 ≤ n0)
    (hLO : 1 ≤ LO) (hLC : 1 ≤ LC) {m : ℕ} (z : Fin m → ℝ) (hz : ∀ a, 0 < z a ∧ z a ≤ 1) :
    let box := {ω | BoxOCO (frames ξ h ω) s LO LC}
    let p := (Pr[|{ω | OpenEntry (frames ξ h ω) s}]).real box
    let cov := covRuns Pr (frames ξ h) s box fun a => probe n0 (z a)
    0 < p ∧ p = (X.JDT h)⁻¹ * (X.wBox h LO ⬝ᵥ (X.KBox h LC *ᵥ X.wBox h LO)) ∧
    cov.PosSemidef ∧ cov.rank + 1 ≤ (X.POC h).rank ∧
    ∃ G : Matrix O O ℝ, G.PosSemidef ∧ G * G = X.KBox h LC ∧
      (let g := G *ᵥ X.wBox h LO
       cov = (p * X.JDT h)⁻¹ • (X.VBox h n0 LO z * G * (1 - (g ⬝ᵥ g)⁻¹ • vecMulVec g g) * G *
         (X.VBox h n0 LO z)ᵀ)) :=
  ReversibleCTMC.theorem_2_4_4_box_proof X hξ h hh s n0 LO LC hn0 hLO hLC z hz

/-- **Theorem 2.4(4)**, the pooled sampler. Of a recording of `T > 1 + 2 L_O + L_C` frames, `L_O,
L_C ≥ 1`, keep the entries with `t_start + 2 L_O + L_C < T`. For every function `F` of the two open
runs, the expected total of `F` over the kept box events divided by their expected number is the
mean of `F` given one box event, so the pooled covariance is the one of the box. -/
theorem theorem_2_4_4_pooled (X : ReversibleCTMC O C) {Pr : Measure Ω} {ξ : ℝ → Ω → O ⊕ C}
    (hξ : X.IsStationaryChain Pr ξ) (h : ℝ) (hh : 0 < h) (T LO LC : ℕ) (hLO : 1 ≤ LO)
    (hLC : 1 ≤ LC) (hT : 1 + 2 * LO + LC < T) (F : ℕ → ℕ → ℝ) (s : ℕ) :
    let kept := (Finset.range T).filter (fun s => s + 1 + 2 * LO + LC < T)
    let total := fun F : ℕ → ℕ → ℝ => ∫ ω, ∑ s ∈ kept, {ω | BoxOCO (frames ξ h ω) s LO LC}.indicator
      (fun ω => F (runO (frames ξ h ω) s) (runOCO (frames ξ h ω) s)) ω ∂Pr
    0 < total (fun _ _ => 1) ∧ total F / total (fun _ _ => 1) =
      ∫ ω, F (runO (frames ξ h ω) s) (runOCO (frames ξ h ω) s)
        ∂Pr[|{ω | BoxOCO (frames ξ h ω) s LO LC}] :=
  ReversibleCTMC.theorem_2_4_4_pooled_proof X hξ h hh T LO LC hLO hLC hT F s

/-- **Theorem 2.4(4)**, box symmetry, `L_O, L_C ≥ 1`. For all probes `f` of the open and `g` of the
closed run the box mean over open-closed pairs at an open entry equals the one over closed-open
pairs at a closed entry, `G_OC^box = (G_CO^box)ᵀ`; in the box of triples `(N_k^O, N_k^C)` and
`(N_{k+1}^O, N_k^C)` have the same means. -/
theorem theorem_2_4_4_symm (X : ReversibleCTMC O C) {Pr : Measure Ω} {ξ : ℝ → Ω → O ⊕ C}
    (hξ : X.IsStationaryChain Pr ξ) (h : ℝ) (hh : 0 < h) (s s' LO LC : ℕ) (hLO : 1 ≤ LO)
    (hLC : 1 ≤ LC) (f g : ℕ → ℝ) :
    0 < Pr {ω | BoxOC (frames ξ h ω) s LO LC} ∧ 0 < Pr {ω | BoxCO (frames ξ h ω) s' LO LC} ∧
    ∫ ω, f (runO (frames ξ h ω) s) * g (runOC (frames ξ h ω) s)
        ∂Pr[|{ω | BoxOC (frames ξ h ω) s LO LC}] =
      ∫ ω, g (runC (frames ξ h ω) s') * f (runCO (frames ξ h ω) s')
        ∂Pr[|{ω | BoxCO (frames ξ h ω) s' LO LC}] ∧
    ∫ ω, f (runO (frames ξ h ω) s) * g (runOC (frames ξ h ω) s)
        ∂Pr[|{ω | BoxOCO (frames ξ h ω) s LO LC}] =
      ∫ ω, f (runOCO (frames ξ h ω) s) * g (runOC (frames ξ h ω) s)
        ∂Pr[|{ω | BoxOCO (frames ξ h ω) s LO LC}] :=
  ReversibleCTMC.thm_2_4_4_box_symm_proof X hξ h hh s s' LO LC hLO hLC f g

/-- **Theorem 2.4(4)**, all complete triples instead of the box, for the probe `z^(n-1)` with `0 < z
< 1`. For every chain with one open and one closed state and a recording of six frames, the
covariance from the expected totals over all complete triples is `−a² (1 − z)²/(2 + 2a + b)² < 0`,
where `a`, `b` are the probabilities to stay open and to stay closed for one step. -/
theorem theorem_2_4_4_naive (X : ReversibleCTMC (Fin 1) (Fin 1)) {Pr : Measure Ω}
    {ξ : ℝ → Ω → Fin 1 ⊕ Fin 1} (hξ : X.IsStationaryChain Pr ξ) (h : ℝ) (hh : 0 < h) (z : ℝ)
    (hz : 0 < z) (hz1 : z < 1) :
    let a := X.P h (Sum.inl 0) (Sum.inl 0)
    let b := X.P h (Sum.inr 0) (Sum.inr 0)
    let total := fun F : ℕ → ℕ → ℝ => ∫ ω, ∑ s ∈ Finset.range 6,
      {ω | CompleteOCO (frames ξ h ω) s 6}.indicator
        (fun ω => F (runO (frames ξ h ω) s) (runOCO (frames ξ h ω) s)) ω ∂Pr
    let mean := fun F : ℕ → ℕ → ℝ => total F / total (fun _ _ => 1)
    let covC := mean (fun n n' => probe 1 z n * probe 1 z n') -
      mean (fun n _ => probe 1 z n) * mean (fun _ n' => probe 1 z n')
    0 < total (fun _ _ => 1) ∧ covC = -(a ^ 2 * (1 - z) ^ 2 / (2 + 2 * a + b) ^ 2) ∧ covC < 0 :=
  ReversibleCTMC.theorem_2_4_4_naive_proof X hξ h hh z hz hz1

/-- **Theorem 2.5(1)**, the joint densities of an open dwell and the closed dwell after it, of a
closed dwell and the open dwell after it, and of closed, open, closed, as in Theorem 2.4. -/
theorem theorem_2_5_density (X : ReversibleCTMC O C) {Pr : Measure Ω} {ξ : ℝ → Ω → O ⊕ C}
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
          (𝓝 (X.fCOC t1 t2 t3)) :=
  ReversibleCTMC.theorem_2_5_density_proof X hξ s t1 t2 t3 hs ht1 ht2 ht3

/-- **Theorem 2.5(1)**, continuous time, probes `e^{−s t}`, `s ≥ 0`: `G_OC = G_COᵀ`, `C_OC = C_COᵀ`,
`rank C_OC ≤ r_gw − 1`; `r_gw = 1` gives `C_OO = C_CC = C_OC = 0`, and `r_gw ≤ k` gives
`rank C_OO ≤ k − 1`. -/
theorem theorem_2_5_1 (X : ReversibleCTMC O C) {m k : ℕ} (s : Fin m → ℝ) (hs : ∀ a, 0 ≤ s a)
    (s' : Fin k → ℝ) (hs' : ∀ b, 0 ≤ s' b) :
    let φ := fun a => expProbe 0 (s a)
    let χ := fun b => expProbe 0 (s' b)
    let cOC := gramPair X.fOC φ χ - vecMulVec (meanOf X.fO φ) (meanOf X.fC χ)
    let cCO := gramPair X.fCO χ φ - vecMulVec (meanOf X.fC χ) (meanOf X.fO φ)
    gramPair X.fOC φ χ = (gramPair X.fCO χ φ)ᵀ ∧ cOC = cCOᵀ ∧ cOC.rank + 1 ≤ X.gatewayRank ∧
    (X.gatewayRank = 1 → covTriple X.fO X.fOCO φ = 0 ∧ covTriple X.fC X.fCOC χ = 0 ∧ cOC = 0) ∧
    ∀ r, X.gatewayRank ≤ r → (covTriple X.fO X.fOCO φ).rank ≤ r - 1 :=
  ReversibleCTMC.theorem_2_5_1_proof X s hs s' hs'

/-- **Theorem 2.5(1)**, the frames at step `h > 0`, with a cutoff `n₀ ≥ 1` for the open runs and none for the closed
ones, probe parameters in `(0, 1]`: `G_OC = G_COᵀ` and `C_OC = C_COᵀ` for an open run and the closed run after it,
and a closed run and the open run after it, with `rank C_OC ≤ rank P_OC − 1`. Both kinds of runs start with
probability `J_DT > 0`. -/
theorem theorem_2_5_1_frames (X : ReversibleCTMC O C) {Pr : Measure Ω} {ξ : ℝ → Ω → O ⊕ C}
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
    Pr.real {ω | OpenEntry (y ω) s} = X.JDT h ∧ Pr.real {ω | ClosedEntry (y ω) s} = X.JDT h ∧
    0 < X.JDT h ∧ (∀ a b, ∫ ω, f a ω * g b ω ∂Pr[|{ω | OpenEntry (y ω) s}] =
      ∫ ω, g' b ω * f' a ω ∂Pr[|{ω | ClosedEntry (y ω) s}]) ∧
    cOC = cCOᵀ ∧ cOC.rank + 1 ≤ (X.POC h).rank :=
  ⟨(hξ.entry_prob h hh s).1, (hξ.entry_prob h hh s).2, X.JDT_pos h hh,
    ReversibleCTMC.theorem_2_5_1_frames_proof X hξ h hh s n0 hn0 z hz w hw⟩

/-- **Theorem 2.5(1)**, the converse fails: the symmetric 4-state cycle has `r_gw = 2`, but all dwell covariances
vanish, for all probes `e^{−s t}` with `s ≥ 0`. -/
theorem theorem_2_5_1_cycle :
    ∃ X : ReversibleCTMC (Fin 2) (Fin 2), X.Q = cycle4Q ∧ X.gatewayRank = 2 ∧
      ∀ (m : ℕ) (s : Fin m → ℝ), (∀ a, 0 ≤ s a) →
        let φ := fun a => expProbe 0 (s a)
        covTriple X.fO X.fOCO φ = 0 ∧ covTriple X.fC X.fCOC φ = 0 ∧
        gramPair X.fOC φ φ = vecMulVec (meanOf X.fO φ) (meanOf X.fC φ) :=
  ReversibleCTMC.theorem_2_5_1_cycle_proof

/-- **Theorem 2.5(2).** For symmetric `Ĉ` and `Σ_C ≻ 0` the minimum `z_PSD` is attained. If `z_PSD >
z ≥ 0`, there is `Y ⪰ 0` with `⟨Y, Ĉ⟩ < −z ‖Σ_C^{1/2} svec Y‖₂`, `⟨Y, C⟩ ≥ 0` for all `C ⪰ 0`, so
for the covariances of all reversible chains (Theorem 2.4), and `⟨Y, C⟩ < 0` on the ellipsoid of
radius `z`. `svec` is an isometry for the trace product. -/
theorem theorem_2_5_2 {m : ℕ} (Sig : Matrix (SymIdx m) (SymIdx m) ℝ) (hSig : Sig.PosDef)
    (Chat : Matrix (Fin m) (Fin m) ℝ) (hC : Chat.IsSymm) :
    (∀ A B : Matrix (Fin m) (Fin m) ℝ, A.IsSymm → B.IsSymm → svec A ⬝ᵥ svec B = (A * B).trace) ∧
    (∃ Cm : Matrix (Fin m) (Fin m) ℝ, Cm.PosSemidef ∧
      mahal Sig (svec (Cm - Chat)) = zPSD Sig Chat) ∧
    ∀ z, 0 ≤ z → z < zPSD Sig Chat → ∃ Y : Matrix (Fin m) (Fin m) ℝ, Y.PosSemidef ∧
      (Y * Chat).trace < -(z * dualNorm Sig (svec Y)) ∧
      (∀ Cm : Matrix (Fin m) (Fin m) ℝ, Cm.PosSemidef → 0 ≤ (Y * Cm).trace) ∧
      ∀ Cm ∈ ellipsoidC Sig Chat z, (Y * Cm).trace < 0 :=
  theorem_2_5_2_proof Sig hSig Chat hC

/-- **Theorem 2.5(3)**, for `k ≥ 1`, `Uᵀ U = I_k`, `Σ_C ≻ 0`, symmetric `Ĉ` and `z ≥ 0`. If `C ⪰ 0` and
`rank C ≤ k − 1`, then `Uᵀ C U` is singular. So `Uᵀ C U ≻ 0` on the ellipsoid gives `rank C ≥ k` for every `C ⪰ 0`
in it, and without `0` in the ellipsoid every `C` in it has rank `≥ 1`. The condition holds exactly if
`vᵀ Uᵀ Ĉ U v > z ‖Σ_C^{1/2} svec(U v vᵀ Uᵀ)‖₂` for all `v ≠ 0`. -/
theorem theorem_2_5_3 {m k : ℕ} (Sig : Matrix (SymIdx m) (SymIdx m) ℝ) (hSig : Sig.PosDef)
    (Chat : Matrix (Fin m) (Fin m) ℝ) (hC : Chat.IsSymm) (U : Matrix (Fin m) (Fin k) ℝ)
    (hU : Uᵀ * U = 1) (hk : 1 ≤ k) (z : ℝ) (hz : 0 ≤ z) :
    (∀ Cm : Matrix (Fin m) (Fin m) ℝ, Cm.PosSemidef → Cm.rank ≤ k - 1 →
      ∃ v, v ≠ 0 ∧ (Uᵀ * Cm * U) *ᵥ v = 0) ∧
    ((∀ Cm ∈ ellipsoidC Sig Chat z, (Uᵀ * Cm * U).PosDef) →
      ∀ Cm ∈ ellipsoidC Sig Chat z, Cm.PosSemidef → k ≤ Cm.rank) ∧
    (0 ∉ ellipsoidC Sig Chat z → ∀ Cm ∈ ellipsoidC Sig Chat z, 1 ≤ Cm.rank) ∧
    ((∀ Cm ∈ ellipsoidC Sig Chat z, (Uᵀ * Cm * U).PosDef) ↔
      ∀ v, v ≠ 0 → z * sweepD Sig U v < sweepN Chat U v) :=
  theorem_2_5_3_proof Sig hSig Chat hC U hU hk z hz

/-- **Theorem 2.5(3)**, the gateway rank. If every `C ⪰ 0` of a confidence set `ℰ` has rank `≥ k` (for the
ellipsoid: `theorem_2_5_3`, for `k = 1` it is enough that `0 ∉ ℰ`), and the covariance of a reversible chain in
continuous time lies in `ℰ` (probes `e^{−s_a t}`, `s_a ≥ 0`, with a cutoff `t₀ ≥ 0`), then `r_gw ≥ k + 1`. If the
one of the frames at step `h > 0` lies in `ℰ` (`n₀ ≥ 1`, `0 < z_a ≤ 1`), then `rank P_OC ≥ k + 1` and
`min(N_O, N_C) ≥ k + 1`. -/
theorem theorem_2_5_3_gateway (X : ReversibleCTMC O C) {Pr : Measure Ω} {ξ : ℝ → Ω → O ⊕ C} (hξ : X.IsStationaryChain Pr ξ) {m k : ℕ}
    (E : Set (Matrix (Fin m) (Fin m) ℝ)) (hE : ∀ Cm ∈ E, Cm.PosSemidef → k ≤ Cm.rank) :
    (∀ (t0 : ℝ) (s : Fin m → ℝ), 0 ≤ t0 → (∀ a, 0 ≤ s a) →
      covTriple X.fO X.fOCO (fun a => expProbe t0 (s a)) ∈ E → k + 1 ≤ X.gatewayRank) ∧
    ∀ (h : ℝ) (s n0 : ℕ) (z : Fin m → ℝ), 0 < h → 1 ≤ n0 → (∀ a, 0 < z a ∧ z a ≤ 1) →
      covRuns Pr (frames ξ h) s {ω | OpenEntry (frames ξ h ω) s} (fun a => probe n0 (z a)) ∈ E →
        k + 1 ≤ (X.POC h).rank ∧ k + 1 ≤ min (Fintype.card O) (Fintype.card C) :=
  theorem_2_5_3_gateway_proof X hξ E hE

open Polynomial in
/-- **Theorem 2.5(3)**, `k = 2`, `Uᵀ U = I`, `Σ_C ≻ 0`, symmetric `Ĉ`, `z ≥ 0`. The minimum `z_{r ≤
2}(U)` over `[0, π)` is attained, and it is `> z` exactly if `Uᵀ C U ≻ 0` on the whole ellipsoid. In
`t = tan θ` the ratio is `N/√D` with polynomials, and its critical points are the roots of `G = 2 N'
D − N D'` of degree `≤ 4`. It is enough to test `θ = π/2` and the real roots of `G`: at most four,
or every `t` if `G = 0`, and then the ratio is constant. -/
theorem theorem_2_5_3_sweep {m : ℕ} (Sig : Matrix (SymIdx m) (SymIdx m) ℝ) (hSig : Sig.PosDef)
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
         ∀ t, G.eval t = 0 → z < N.eval t / √(D.eval t)) :=
  theorem_2_5_3_sweep_proof Sig hSig Chat hC U hU

/-- **Theorems 2.3(4) and 2.5(2), (3)**, the level of the tests. Estimate (symmetric) and covariance matrix (`≻ 0`)
are random, and that the ellipsoid of radius `z ≥ 0` contains the true value is a measurable event of probability
`≥ 1 − α`. Then each test errs with probability `≤ α`: `z_HH > z` and `z_PSD > z` for a reversible chain, whose run
sequence lies in `𝒦_HH` (`theorem_2_3_3_chain`) and whose covariances have `C ⪰ 0` and `rank C + 1 ≤ r` (Theorem
2.4), and a compression by `k` orthonormal columns that is positive definite on the whole ellipsoid for a chain with
`r ≤ k`. The three bounds hold one by one, not for the three tests together. The paper prints no such statement, it
is added here. -/
theorem tests_level (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (α z : ℝ) :
    (∀ (d : ℕ) (I : Finset ℕ) (Sig : Ω → Matrix I I ℝ) (mhat : Ω → I → ℝ), ∀ m ∈ khh d,
      0 ≤ z → (∀ ω, (Sig ω).PosDef) →
      let cover := {ω | objHH I (Sig ω) (mhat ω) m ≤ z}
      MeasurableSet cover → 1 - α ≤ Pr.real cover →
        Pr.real {ω | z < zHH d I (Sig ω) (mhat ω)} ≤ α) ∧
    ∀ (m r : ℕ) (Cm : Matrix (Fin m) (Fin m) ℝ) (Sig : Ω → Matrix (SymIdx m) (SymIdx m) ℝ)
      (Chat : Ω → Matrix (Fin m) (Fin m) ℝ), (∀ ω, (Sig ω).PosDef) → (∀ ω, (Chat ω).IsSymm) →
      0 ≤ z → Cm.PosSemidef → Cm.rank + 1 ≤ r →
      let cover := {ω | Cm ∈ ellipsoidC (Sig ω) (Chat ω) z}
      MeasurableSet cover → 1 - α ≤ Pr.real cover →
        Pr.real {ω | z < zPSD (Sig ω) (Chat ω)} ≤ α ∧
        ∀ (k : ℕ) (U : Matrix (Fin m) (Fin k) ℝ), Uᵀ * U = 1 → r ≤ k →
          Pr.real {ω | ∀ C' ∈ ellipsoidC (Sig ω) (Chat ω) z, (Uᵀ * C' * U).PosDef} ≤ α :=
  tests_level_proof Pr α z

/-- **Theorem 2.6.** Let `n₀ ≥ 1`. (1) At every step `h > 0`, for `0 < z_a ≤ 1`:
`1 + rank C_OO^DT ≤ rank P_OC ≤ min(N_O, N_C)`. (2) If `r_gw = 1`, then as `h ↓ 0` the entries of `C_OO^DT` are
`O(h⁴)` for the probes `z_a = e^{−s_a h}`, `s_a > 0`, and `O(h⁶)` for fixed `z_a ∈ (0, 1)`. -/
theorem theorem_2_6 (X : ReversibleCTMC O C) {Pr : Measure Ω} {ξ : ℝ → Ω → O ⊕ C}
    (hξ : X.IsStationaryChain Pr ξ) (s n0 : ℕ) (hn0 : 1 ≤ n0) {m : ℕ} :
    let cov := fun (h : ℝ) (z : Fin m → ℝ) =>
      covRuns Pr (frames ξ h) s {ω | OpenEntry (frames ξ h ω) s} fun a => probe n0 (z a)
    (∀ (h : ℝ) (z : Fin m → ℝ), 0 < h → (∀ a, 0 < z a ∧ z a ≤ 1) →
      1 + (cov h z).rank ≤ (X.POC h).rank ∧
      (X.POC h).rank ≤ min (Fintype.card O) (Fintype.card C)) ∧
    (X.gatewayRank = 1 → ∀ a b, (∀ r : Fin m → ℝ, (∀ a, 0 < r a) →
        (fun h => cov h (fun c => Real.exp (-r c * h)) a b) =O[𝓝[>] 0] fun h => h ^ 4) ∧
      ∀ z : Fin m → ℝ, (∀ a, 0 < z a ∧ z a < 1) →
        (fun h => cov h z a b) =O[𝓝[>] 0] fun h => h ^ 6) :=
  ReversibleCTMC.theorem_2_6_proof X hξ s n0 hn0

/-- **Theorem 2.7.** The printed matrices give two irreducible reversible chains with
`Q⁽ʲ⁾ = Π_j^{-1/2} S⁽ʲ⁾ Π_j^{1/2}`, gateway ranks `1` and `2`, and the same open and closed densities for `t > 0`.
For two distinct positive probes `C_OO(Q⁽¹⁾) = 0`, but `C_OO(Q⁽²⁾)` has rank `1`. -/
theorem theorem_2_7 :
    twinA' 0 1 = 59 / 169 ∧ twinR *ᵥ twinVecA = ![7 / 26, 17 / 26] ∧
    twinE2 *ᵥ (twinR *ᵥ twinVecA) = twinR *ᵥ (twinE1 *ᵥ twinVecA) ∧
    ∃ X1 X2 : ReversibleCTMC (Fin 2) (Fin 2),
      X1.Q = unsymmetrize twinS1 twinSqrtPi1 ∧ X2.Q = unsymmetrize twinS2 twinSqrtPi2 ∧
      (∀ i, X1.pi i = twinSqrtPi1 i ^ 2 ∧ X2.pi i = twinSqrtPi2 i ^ 2) ∧
      X1.gatewayRank = 1 ∧ X2.gatewayRank = 2 ∧
      (∀ t, 0 < t → X1.fO t = X2.fO t ∧ X1.fC t = X2.fC t) ∧
      ∀ s : Fin 2 → ℝ, (∀ a, 0 < s a) → s 0 ≠ s 1 →
        covTriple X1.fO X1.fOCO (fun a => expProbe 0 (s a)) = 0 ∧
        (covTriple X2.fO X2.fOCO fun a => expProbe 0 (s a)).rank = 1 :=
  theorem_2_7_proof

/-- **Corollary 2.8(1).** Finitely many reversible molecules with weights `α_i ≥ 0`, `∑ α_i = 1`. Let `G_i`, `μ_i`
be the second moments and means of the probes `e^{−s_a t}`, `s_a ≥ 0`, of two successive open dwells, or of the
masked probes (`n₀ ≥ 1`, `0 < z_a ≤ 1`) of two successive open runs of the frames at step `h > 0`. Then the pooled
covariance is `∑ α_i C_i + Cov(μ_i) ⪰ 0`, the pooled cross moments of neighbouring dwells are transposes of each
other (for the frames: `theorem_2_5_1_frames`), and the pooled run sequence satisfies the Hausdorff inequalities. -/
theorem corollary_2_8_1 {ι : Type*} [Fintype ι] {O C : ι → Type*} [∀ i, Fintype (O i)]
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
      n0 ≤ runO (frames (ξ i) h ω) 0}]).real {ω | runO (frames (ξ i) h ω) 0 = n0 + k}) d :=
  corollary_2_8_1_proof X Pr ξ hξ α hα hsum h hh n0 hn0 s hs s' hs' z hz G μ hG

/-- **Corollary 2.8(2).** Pooling can add rank: two reversible molecules with `r_gw = 1`, so without
covariance, that have a pooled covariance `≠ 0`. -/
theorem corollary_2_8_2 :
    ∃ (X1 X2 : ReversibleCTMC (Fin 1) (Fin 1)) (s : ℝ), 0 ≤ s ∧ X1.gatewayRank = 1 ∧
      X2.gatewayRank = 1 ∧
      (let φ := fun _ : Fin 1 => expProbe 0 s
       let M := (1 / 2 : ℝ) • (meanOf X1.fO φ + meanOf X2.fO φ)
       covTriple X1.fO X1.fOCO φ = 0 ∧ covTriple X2.fO X2.fOCO φ = 0 ∧
       (1 / 2 : ℝ) • (gramTriple X1.fOCO φ φ + gramTriple X2.fOCO φ φ) - vecMulVec M M ≠ 0) :=
  corollary_2_8_2_proof

/-- **Theorem 2.9(1).** With `k_on > 0` the blocked generator satisfies detailed balance for some
positive vector if and only if the unblocking rates are `c π_i^apo` with one `c > 0`, and then it is
a reversible chain. Equal rates `k > 0` keep balance if and only if all open occupancies are equal;
if `π_1 ≠ π_2`, then along every path of positive rates from `o₁` to `o₂`, closed through the
blocked state, the products of the rates in the two directions differ. -/
theorem theorem_2_9_1 (X0 : ReversibleCTMC O C) (kon : ℝ) (hkon : 0 < kon) :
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
            (∏ i ∈ Finset.range n, X0.Q (w (i + 1)) (w i)) * kon * k :=
  ReversibleCTMC.theorem_2_9_1_proof X0 kon hkon

/-- **Theorem 2.9(2).** Under the reversible blocker `S_OO` becomes `S_OO − k_on I`, so every rate
rises by `k_on`; `e^{k_on t} f_O` is completely monotone; the flux is `(J + k_on π_O^tot)/(1 +
k_on/c)`; the mean open dwell is `π_O^tot/J`, its inverse rises by `k_on`, and it falls strictly.
The smallest rate is the decay rate of `ℙ(T^O ≥ t)`, and it rises by `k_on`. -/
theorem theorem_2_9_2 (X0 : ReversibleCTMC O C) (kon c : ℝ) (hkon : 0 < kon) (hc : 0 < c)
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
      Tendsto (fun t => -Real.log (∫ r in Set.Ici t, XL.fO r) / t) atTop (𝓝 (lmin + kon)) :=
  ReversibleCTMC.theorem_2_9_2_proof X0 kon c hkon hc XL hQ

/-- **Theorem 2.9(3).** For a blocker with `k_on > 0` and the unblocking rates `c π_i`, `c > 0`:
`Q_OC([L]) = [Q_OC(0), k_on 𝟙]`, so `r_gw` rises by at most one. The covariance of the blocked chain vanishes for
all probes `e^{−s t}`, `s ≥ 0`, if and only if `u_O(0)` is a multiple of `Π_O^{1/2} 𝟙`, as always for `N_O = 1`.
With two open states `r_gw` can rise from `1` to `2`. -/
theorem theorem_2_9_3 (X0 : ReversibleCTMC O C) (kon c : ℝ) (hkon : 0 < kon) (hc : 0 < c)
    (XL : ReversibleCTMC O (C ⊕ Unit))
    (hQ : XL.Q = blockerQ X0.Q kon fun o => c * X0.pi (Sum.inl o)) :
    XL.QOC = Matrix.fromCols X0.QOC (fun _ _ => kon) ∧ XL.gatewayRank ≤ X0.gatewayRank + 1 ∧
    ((∀ (m : ℕ) (s : Fin m → ℝ), (∀ a, 0 ≤ s a) →
      covTriple XL.fO XL.fOCO (fun a => expProbe 0 (s a)) = 0) ↔ ∃ κ : ℝ, X0.uO = κ • X0.aO) ∧
    (Fintype.card O = 1 → ∃ κ : ℝ, X0.uO = κ • X0.aO) ∧
    ∃ (Y0 : ReversibleCTMC (Fin 2) (Fin 1)) (YL : ReversibleCTMC (Fin 2) (Fin 1 ⊕ Unit)) (k : ℝ),
      0 < k ∧ (∃ c', 0 < c' ∧ YL.Q = blockerQ Y0.Q k fun o => c' * Y0.pi (Sum.inl o)) ∧
      Y0.gatewayRank = 1 ∧ YL.gatewayRank = 2 :=
  ReversibleCTMC.theorem_2_9_3_proof X0 kon c hkon hc XL hQ

/-- **Remark 2.10.** The example exists. Each open dwell has exactly one median, the time `t` with
`ℙ(T^O ≥ t) = 1/2`. The blocker raises it from about `0.00703` to about `0.13897`, although both decay rates rise by
`2` and the mean falls from about `0.9902` to about `0.3322`. -/
theorem remark_2_10 :
    (∃ X0 XL, MedianExample X0 XL) ∧ ∀ X0 XL, MedianExample X0 XL →
      (∃ t0 tL : ℝ, (∀ t, 0 ≤ t → (∫ r in Set.Ici t, X0.fO r = 1 / 2 ↔ t = t0)) ∧
        (∀ t, 0 ≤ t → (∫ r in Set.Ici t, XL.fO r = 1 / 2 ↔ t = tL)) ∧
        |t0 - 0.00703| ≤ 0.000005 ∧ |tL - 0.13897| ≤ 0.000005 ∧ t0 < tL) ∧
      (∀ l : ℝ, -l ∈ spectrum ℝ X0.SOO ↔ l = 1 / 100 ∨ l = 100) ∧
      (∀ l : ℝ, -l ∈ spectrum ℝ XL.SOO ↔ l = 1 / 100 + 2 ∨ l = 100 + 2) ∧
      ∫ t in Set.Ioi 0, t * X0.fO t = 10000 / 10099 ∧
      ∫ t in Set.Ioi 0, t * XL.fO t = 10000 / 30099 :=
  remark_2_10_proof

/-- **Proposition 2.11**, the entry rate and the recording time. In `n` steps of length `h` the
expected number of open runs that start is `r_entry(h) · n h`. As `h → ∞`,
`J_DT(h) → π_O^tot π_C^tot > 0`, so `r_entry(h)` is of the exact order `1/h`, and
for `N_req > 0` the time `T_req = N_req/r_entry` satisfies `T_req(h)/(h N_req(h)) → 1/(π_O^tot π_C^tot)`. -/
theorem proposition_2_11_rate (X : ReversibleCTMC O C) {Pr : Measure Ω} {ξ : ℝ → Ω → O ⊕ C}
    (hξ : X.IsStationaryChain Pr ξ) :
    let q := X.piOtot * ∑ c, X.pi (Sum.inr c)
    (∀ (h : ℝ) (n : ℕ), 0 < h → ∫ ω, ({s | s < n ∧ OpenEntry (frames ξ h ω) s}.ncard : ℝ) ∂Pr =
      X.rEntry h * (n * h)) ∧
    0 < q ∧ Tendsto X.JDT atTop (𝓝 q) ∧ X.rEntry =Θ[atTop] (fun h : ℝ => 1 / h) ∧
    ∀ Nreq : ℝ → ℝ, (∀ h, 0 < Nreq h) →
      Tendsto (fun h => Nreq h / X.rEntry h / (h * Nreq h)) atTop (𝓝 (1 / q)) :=
  ReversibleCTMC.proposition_2_11_rate_proof X hξ

/-- **Proposition 2.11**, the one-sided Gaussian test, `Φ(z_{1−α}) = 1 − α`, `Φ(z_{1−β}) = 1 − β`. If the whitened
statistic `W_N` of `N` pairs obeys the central limit theorem `W_N − √N δ_N → N(0, 1)` and `√N δ_N → κ`, the power
tends to `1 − Φ(z_{1−α} − κ)`, and this is `≥ 1 − β` exactly if `κ ≥ z_{1−α} + z_{1−β}`; for fixed `δ > 0` the
signal is `√N δ`: `W_N/(√N δ) → 1` in probability. In the Gaussian model `N(√N δ, 1)` with `z_{1−α} + z_{1−β} ≥ 0`
the least `N` with power `≥ 1 − β` is `⌈(z_{1−α} + z_{1−β})²/δ²⌉`. For `β = 1/2`, `z_{1−β} = 0`. Lean asks for the
central limit theorem once, in front of all parts; the parts on the Gaussian model and on `β = 1/2` do not mention
`W_N`. -/
theorem proposition_2_11_design (Pr : Measure Ω)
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
    (β = 1 / 2 → zb = 0) :=
  proposition_2_11_design_proof Pr W hW δ hclt α β za zb hza hzb

end GatingSDP
