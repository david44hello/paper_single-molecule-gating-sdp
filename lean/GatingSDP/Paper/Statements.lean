-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Defs.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import GatingSDP.Proofs.Bins
public import GatingSDP.Proofs.Covariance
public import GatingSDP.Proofs.Dwell
public import GatingSDP.Proofs.Flux
public import GatingSDP.Proofs.Sampling
public import GatingSDP.Proofs.Transition
public import GatingSDP.Proofs.Certificates
public import GatingSDP.Proofs.Discrete
public import GatingSDP.Proofs.Runs
public import GatingSDP.Proofs.Positivity
public import GatingSDP.Proofs.Conditioning
public import GatingSDP.Proofs.GramIntegral
public import GatingSDP.Proofs.Mean
public import GatingSDP.Proofs.Pooling
public import GatingSDP.Proofs.Twins
public import GatingSDP.Proofs.Examples
public import GatingSDP.Proofs.Blocker
public import GatingSDP.Proofs.SmallEstimate

/-!
# Statements: the mathematical results of Section 2

One theorem per formalized claim, named by the paper's printed numbering (Definition 2.1,
Theorems 2.2–2.7 and 2.9, Corollary 2.8, Proposition 2.11); selected conclusions only, as listed in
the claim map. Dwell-time objects are the closed-form matrix expressions of `GatingSDP.Defs.Basic`.
The Laplace-transform rows tie the continuous-time open means and open–closed–open Gram matrices
(including masking) to integrals of the densities; discrete moments, cross moments, and the joint
and box conditioning start from the displayed formulas.
-/

@[expose] public section

namespace GatingSDP

open Matrix MeasureTheory Asymptotics Filter Topology

namespace ReversibleCTMC

variable {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C]

/-! ## Definition 2.1 and the setup paragraph -/

/-- **Definition 2.1.** `S` is symmetric with `S_CO = S_OCᵀ`;
`rank Q_OC = rank Q_CO = rank S_OC = r_gw ≤ min(N_O, N_C)`; `S_OO ≺ 0` and `S_CC ≺ 0`;
`u_O = −S_OO Π_O^{1/2} 𝟙_O`, `u_C = −S_CC Π_C^{1/2} 𝟙_C`; and
`J = π_Cᵀ Q_CO 𝟙_O = 𝟙_Oᵀ Π_O^{1/2} u_O = u_Oᵀ (−S_OO)⁻¹ u_O = u_Cᵀ (−S_CC)⁻¹ u_C > 0`. -/
theorem def_2_1 [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) :
    X.S.IsSymm ∧ X.SCO = X.SOCᵀ ∧
    X.QCO.rank = X.gatewayRank ∧ X.SOC.rank = X.gatewayRank ∧
    X.gatewayRank ≤ min (Fintype.card O) (Fintype.card C) ∧
    (-X.SOO).PosDef ∧ (-X.SCC).PosDef ∧
    X.uO = -(X.SOO *ᵥ X.aO) ∧ X.uC = -(X.SCC *ᵥ X.aC) ∧
    X.J = ∑ c, ∑ o, X.pi (Sum.inr c) * X.Q (Sum.inr c) (Sum.inl o) ∧
    X.J = X.aO ⬝ᵥ X.uO ∧ X.J = X.uO ⬝ᵥ ((-X.SOO)⁻¹ *ᵥ X.uO) ∧
    X.J = X.uC ⬝ᵥ ((-X.SCC)⁻¹ *ᵥ X.uC) ∧ 0 < X.J :=
  def_2_1_proof X

/-! ## Theorem 2.2: complete monotonicity and left truncation -/

/-- **Theorem 2.2(1)** (open dwells). `f_O` is a nonnegative mixture of decaying exponentials whose
rates `λ_a > 0` are the negated eigenvalues of `S_OO`, normalized by `∑_a w_a / λ_a = 1`. -/
theorem thm_2_2_1_open [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) :
    ∃ lam w : O → ℝ, (∀ a, 0 < lam a) ∧ (∀ a, -lam a ∈ spectrum ℝ X.SOO) ∧ (∀ a, 0 ≤ w a) ∧
      ∑ a, w a / lam a = 1 ∧ ∀ t : ℝ, X.fO t = ∑ a, w a * Real.exp (-lam a * t) :=
  thm_2_2_1_open_proof X

/-- **Theorem 2.2(1)** (closed dwells). -/
theorem thm_2_2_1_closed [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) :
    ∃ lam w : C → ℝ, (∀ a, 0 < lam a) ∧ (∀ a, -lam a ∈ spectrum ℝ X.SCC) ∧ (∀ a, 0 ≤ w a) ∧
      ∑ a, w a / lam a = 1 ∧ ∀ t : ℝ, X.fC t = ∑ a, w a * Real.exp (-lam a * t) :=
  thm_2_2_1_closed_proof X

/-- **Theorem 2.2(2).** For `t₀ ≥ 0`, `ℙ(T^O ≥ t₀) > 0` and the shifted conditional density is the
mixture with weights `ℙ(T^O ≥ t₀)⁻¹ e^{−λ_a t₀} w_a ≥ 0`, again normalized. -/
theorem thm_2_2_2 [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) (t0 : ℝ) (ht0 : 0 ≤ t0) :
    ∃ lam w : O → ℝ, (∀ a, 0 < lam a) ∧ (∀ a, 0 ≤ w a) ∧ ∑ a, w a / lam a = 1 ∧
      (∀ t : ℝ, X.fO t = ∑ a, w a * Real.exp (-lam a * t)) ∧
      0 < X.survO t0 ∧ X.survO t0 = ∑ a, w a * Real.exp (-lam a * t0) / lam a ∧
      ∑ a, (Real.exp (-lam a * t0) / X.survO t0 * w a) / lam a = 1 ∧
      ∀ s : ℝ, X.fO (t0 + s) / X.survO t0 =
        ∑ a, (Real.exp (-lam a * t0) / X.survO t0 * w a) * Real.exp (-lam a * s) :=
  thm_2_2_2_proof X t0 ht0

/-- **Theorem 2.2(3)**, bin identity. With the probability weights
`ν_a := ℙ(T^O ≥ t₀)⁻¹ e^{−λ_a t₀} w_a / λ_a`, every bin `[lo, hi)` with `t₀ ≤ lo ≤ hi` and every tail
bin `[lo, ∞)` has conditional probability `∑_a ν_a a(λ_a)` with `a(λ) = e^{−λ(lo−t₀)} − e^{−λ(hi−t₀)}`,
resp. `e^{−λ(lo−t₀)}`. -/
theorem thm_2_2_3_bins [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) (t0 : ℝ) (ht0 : 0 ≤ t0) :
    ∃ lam nu : O → ℝ, (∀ a, 0 < lam a) ∧ (∀ a, 0 ≤ nu a) ∧ ∑ a, nu a = 1 ∧
      (∀ lo hi : ℝ, t0 ≤ lo → lo ≤ hi → X.binO t0 lo hi =
        ∑ a, nu a * (Real.exp (-lam a * (lo - t0)) - Real.exp (-lam a * (hi - t0)))) ∧
      ∀ lo : ℝ, t0 ≤ lo → X.tailBinO t0 lo = ∑ a, nu a * Real.exp (-lam a * (lo - t0)) :=
  thm_2_2_3_bins_proof X t0 ht0

/-- **Theorem 2.2(3)**, outer Farkas certificate. For bins `[τ_k, τ_{k+1})`, `k < M`, plus the tail
bin `[τ_M, ∞)` with `t₀ = τ_0 ≤ τ_1 ≤ ⋯ ≤ τ_M`, a vector `y` with `yᵀ a(λ) ≥ 0` for all `λ > 0`
gives `yᵀ q ≥ 0`. -/
theorem thm_2_2_3_farkas [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) (Mb : ℕ)
    (τ : ℕ → ℝ) (hτ0 : 0 ≤ τ 0) (hτ : Monotone τ) (y : ℕ → ℝ)
    (hy : ∀ lam : ℝ, 0 < lam →
      0 ≤ (∑ k ∈ Finset.range Mb, y k * (Real.exp (-lam * (τ k - τ 0)) -
        Real.exp (-lam * (τ (k + 1) - τ 0)))) + y Mb * Real.exp (-lam * (τ Mb - τ 0))) :
    0 ≤ (∑ k ∈ Finset.range Mb, y k * X.binO (τ 0) (τ k) (τ (k + 1))) +
      y Mb * X.tailBinO (τ 0) (τ Mb) :=
  thm_2_2_3_farkas_proof X Mb τ hτ0 hτ y hy

/-- **Theorem 2.2(3)**, equal-width bins. With `K` interior bins of width `Δ` and a tail bin, the
substitution `x = e^{−λΔ}` turns `yᵀ a(λ)` into `P_y(x) = y₀ + ∑_{k=1}^{K} (y_k − y_{k−1}) x^k`. -/
theorem thm_2_2_3_poly (K : ℕ) (y : ℕ → ℝ) (lam Δ : ℝ) :
    (∑ k ∈ Finset.range K, y k * (Real.exp (-lam * (k * Δ)) - Real.exp (-lam * ((k + 1) * Δ)))) +
      y K * Real.exp (-lam * (K * Δ)) =
    y 0 + ∑ k ∈ Finset.Icc 1 K, (y k - y (k - 1)) * Real.exp (-lam * Δ) ^ k :=
  thm_2_2_3_poly_proof K y lam Δ

/-! ## Theorem 2.3: the stroboscopic Hausdorff–Hankel cone -/

/-- **Theorem 2.3(1).** For `h > 0`: `P = e^{Qh}` is stochastic, reversible with respect to `π`,
and equals `Π^{-1/2} M Π^{1/2}`; `M = e^{Sh}` is symmetric with `0 ≺ M ⪯ I`; and
`0 ≺ M_OO ≺ I`, `0 ≺ M_CC ≺ I`. -/
theorem thm_2_3_1 [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) (h : ℝ) (hh : 0 < h) :
    (∀ i, ∑ j, X.P h i j = 1) ∧ (∀ i j, X.pi i * X.P h i j = X.pi j * X.P h j i) ∧
    (∀ i j, X.P h i j = X.M h i j * X.sqrtPi j / X.sqrtPi i) ∧
    (X.M h).IsSymm ∧ (X.M h).PosDef ∧ (1 - X.M h).PosSemidef ∧
    (X.MOO h).PosDef ∧ (1 - X.MOO h).PosDef ∧ (X.MCC h).PosDef ∧ (1 - X.MCC h).PosDef :=
  thm_2_3_1_proof X h hh

/-- **Theorem 2.3(1)**, irreducibility of `P`: every entry of `e^{Qh}` is positive. -/
theorem thm_2_3_1_irreducible (X : ReversibleCTMC O C) (h : ℝ) (hh : 0 < h) :
    ∀ i j, 0 < X.P h i j :=
  thm_2_3_1_irreducible_proof X h hh

/-- **Theorem 2.3(2).** `u_O^DT = (I − M_OO) Π_O^{1/2} 𝟙_O`, `J_DT = 𝟙_Oᵀ Π_O^{1/2} u_O^DT > 0`, and
`p_O(n) = ∑_a w_a ρ_a^{n−1}` with `ρ_a ∈ (0,1)`, `w_a ≥ 0`, `∑_a w_a/(1−ρ_a) = 1`; conditioning on
`N^O ≥ n₀` reweights by `ρ_a^{n₀−1} / ℙ(N^O ≥ n₀)`. -/
theorem thm_2_3_2 [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) (h : ℝ) (hh : 0 < h) :
    X.uODT h = (1 - X.MOO h) *ᵥ X.aO ∧ X.JDT h = X.aO ⬝ᵥ X.uODT h ∧ 0 < X.JDT h ∧
    ∃ ρ w : O → ℝ, (∀ a, 0 < ρ a ∧ ρ a < 1) ∧ (∀ a, 0 ≤ w a) ∧ ∑ a, w a / (1 - ρ a) = 1 ∧
      (∀ n : ℕ, 1 ≤ n → X.pO h n = ∑ a, w a * ρ a ^ (n - 1)) ∧
      ∀ n0 : ℕ, 1 ≤ n0 → 0 < X.tailO h n0 ∧
        X.tailO h n0 = ∑ a, w a * ρ a ^ (n0 - 1) / (1 - ρ a) ∧
        ∀ k : ℕ, X.mO h n0 k = ∑ a, (w a * ρ a ^ (n0 - 1) / X.tailO h n0) * ρ a ^ k :=
  thm_2_3_2_proof X h hh

end ReversibleCTMC

/-- **Theorem 2.3(3)**, necessity for any measure on `[0,1]`: the moments `m_k = ∫ ρ^k dμ` of a finite
measure carried by `[0,1]` satisfy the order-`d` Hausdorff LMIs for every `d`. -/
theorem thm_2_3_3_necessity (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (d : ℕ) : HausdorffLMI (fun k => ∫ ρ, ρ ^ k ∂μ) d :=
  thm_2_3_3_necessity_proof μ hμ d

/-- **Theorem 2.3(3)**, the outer example: `m_k = 1/10` for all `k` (mass `1/10` at
`ρ = 1`) satisfies every LMI and `∑_{k ≤ d} m_k ≤ 1` for `d ≤ 9`, yet is not `∑_a w_a ρ_a^k` for any
finite family with `ρ_a ∈ (0,1)` and `w_a ≥ 0`. -/
theorem thm_2_3_3_outer_example :
    (∀ d : ℕ, HausdorffLMI (fun _ => 1 / 10) d) ∧
    (∀ d : ℕ, d ≤ 9 → ∑ k ∈ Finset.range (d + 1), (1 / 10 : ℝ) ≤ 1) ∧
    ∀ (n : ℕ) (ρ w : Fin n → ℝ), (∀ a, 0 < ρ a ∧ ρ a < 1) → (∀ a, 0 ≤ w a) →
      ¬ ∀ k : ℕ, k ≤ 1 → (1 / 10 : ℝ) = ∑ a, w a * ρ a ^ k :=
  thm_2_3_3_outer_example_proof

namespace ReversibleCTMC

variable {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C]

/-- **Theorem 2.3(3)** applied to the chain: for `h > 0` and `n₀ ≥ 1` the shifted conditional
open-run sequence lies in the truncated Hausdorff cone at every order `d`. -/
theorem thm_2_3_3_chain [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) (h : ℝ) (hh : 0 < h)
    (n0 : ℕ) (hn0 : 1 ≤ n0) (d : ℕ) : HausdorffLMI (X.mO h n0) d :=
  thm_2_3_3_chain_proof X h hh n0 hn0 d

end ReversibleCTMC

/-- **Theorem 2.3(4)**, soundness of the polynomial Farkas certificate: if `∑_{k≤d} y_k ρ^k ≥ 0` on
`[0,1]`, then `∑_k y_k m_k ≥ 0` for the moments of every finite measure on `[0,1]`; so
`∑_k y_k m̂_k < 0` excludes `m̂` from the cone. -/
theorem thm_2_3_4_sound (d : ℕ) (y : ℕ → ℝ)
    (hy : ∀ ρ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ∑ k ∈ Finset.range (d + 1), y k * ρ ^ k)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    0 ≤ ∑ k ∈ Finset.range (d + 1), y k * ∫ ρ, ρ ^ k ∂μ :=
  thm_2_3_4_sound_proof d y hy μ hμ

namespace ReversibleCTMC

variable {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C]

/-! ## Theorem 2.4: the Schur-complement covariance cone -/

/-- **Theorem 2.4(1).** For any probe grid `0 ≤ s₁, …, s_m`:
`C_OO = J⁻¹ V (K − K a aᵀ K / J) Vᵀ` with `K = S_OC (−S_CC)⁻¹ S_CO`, `a = Π_O^{1/2} 𝟙_O`,
`K a = u_O`, `aᵀ K a = J`, `rank K = r_gw`; hence `C_OO ⪰ 0` and `rank C_OO ≤ r_gw − 1`.
(The paper writes `K = B Bᵀ`, `x = Bᵀ a`, `B = S_OC (−S_CC)^{−1/2}`; `K^{1/2}`-free form.) -/
theorem thm_2_4_1 [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) {m : ℕ} (s : Fin m → ℝ)
    (hs : ∀ a, 0 ≤ s a) :
    X.KOO *ᵥ X.aO = X.uO ∧ X.aO ⬝ᵥ (X.KOO *ᵥ X.aO) = X.J ∧ X.KOO.rank = X.gatewayRank ∧
    X.covOO (X.VO s) = X.J⁻¹ • (X.VO s * (X.KOO - X.J⁻¹ • vecMulVec (X.KOO *ᵥ X.aO)
      (X.KOO *ᵥ X.aO)) * (X.VO s)ᵀ) ∧
    (X.covOO (X.VO s)).PosSemidef ∧ (X.covOO (X.VO s)).rank ≤ X.gatewayRank - 1 :=
  thm_2_4_1_proof X s hs

/-- **Theorem 2.4(1)**, Laplace link for the mean: `μ_{O,a} = ∫_0^∞ e^{−s_a t} f_O(t) dt`. -/
theorem thm_2_4_1_mean_laplace [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) {m : ℕ}
    (s : Fin m → ℝ) (hs : ∀ a, 0 ≤ s a) (a : Fin m) :
    X.muO (X.VO s) a = ∫ t in Set.Ioi 0, Real.exp (-s a * t) * X.fO t :=
  thm_2_4_1_mean_laplace_proof X s hs a

/-- **Theorem 2.4(1)**, Laplace link for the Gram matrix: integrating out the
closed dwell, `G_{OO,ab} = ∫∫∫ e^{−s_a t₁} e^{−s_b t₂} f_OCO(t₁, t_c, t₂)`. -/
theorem thm_2_4_1_gram_laplace [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) {m : ℕ}
    (s : Fin m → ℝ) (hs : ∀ a, 0 ≤ s a) (a b : Fin m) :
    X.GOO (X.VO s) a b = ∫ t1 in Set.Ioi 0, ∫ tc in Set.Ioi 0, ∫ t2 in Set.Ioi 0,
      Real.exp (-s a * t1) * Real.exp (-s b * t2) * X.fOCO t1 tc t2 :=
  thm_2_4_1_gram_laplace_proof X s hs a b

/-- **Theorem 2.4(2)**, unconditional masking: for `t₀ ≥ 0` the masked covariance is the same
expression with `Ṽ`, so `C_OO^{(t₀)} ⪰ 0` and `rank C_OO^{(t₀)} ≤ r_gw − 1`. -/
theorem thm_2_4_2_masked [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) (t0 : ℝ) (ht0 : 0 ≤ t0)
    {m : ℕ} (s : Fin m → ℝ) (hs : ∀ a, 0 ≤ s a) :
    X.covOO (X.VOt t0 s) = X.J⁻¹ • (X.VOt t0 s * (X.KOO - X.J⁻¹ • vecMulVec (X.KOO *ᵥ X.aO)
      (X.KOO *ᵥ X.aO)) * (X.VOt t0 s)ᵀ) ∧
    (X.covOO (X.VOt t0 s)).PosSemidef ∧ (X.covOO (X.VOt t0 s)).rank ≤ X.gatewayRank - 1 :=
  thm_2_4_2_masked_proof X t0 ht0 s hs

/-- **Theorem 2.4(2)**, Laplace link for masking: the masked mean is
`∫_{t₀}^∞ e^{−s_a (t − t₀)} f_O(t) dt` and the masked Gram integrates over `t₁, t₂ ≥ t₀`. -/
theorem thm_2_4_2_masked_laplace [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) (t0 : ℝ)
    (ht0 : 0 ≤ t0) {m : ℕ} (s : Fin m → ℝ) (hs : ∀ a, 0 ≤ s a) (a b : Fin m) :
    X.muO (X.VOt t0 s) a = ∫ t in Set.Ici t0, Real.exp (-s a * (t - t0)) * X.fO t ∧
    X.GOO (X.VOt t0 s) a b = ∫ t1 in Set.Ici t0, ∫ tc in Set.Ioi 0, ∫ t2 in Set.Ici t0,
      Real.exp (-s a * (t1 - t0)) * Real.exp (-s b * (t2 - t0)) * X.fOCO t1 tc t2 :=
  thm_2_4_2_masked_laplace_proof X t0 ht0 s hs a b

/-- **Theorem 2.4(2)**, joint conditioning: `p ≥ ℙ(T^O ≥ t₀)²`, `p > 0`, and
`C_OO^cond(t₀) = (p J)⁻¹ Ṽ (K − K r rᵀ K / (rᵀ K r)) Ṽᵀ ⪰ 0` with rank `≤ r_gw − 1`. -/
theorem thm_2_4_2_joint [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) (t0 : ℝ) (ht0 : 0 ≤ t0)
    {m : ℕ} (s : Fin m → ℝ) (hs : ∀ a, 0 ≤ s a) :
    0 < X.pJoint t0 ∧ X.survO t0 ^ 2 ≤ X.pJoint t0 ∧
    X.covOOcond t0 (X.VOt t0 s) = (X.pJoint t0 * X.J)⁻¹ • (X.VOt t0 s *
      (X.KOO - (X.retO t0 ⬝ᵥ (X.KOO *ᵥ X.retO t0))⁻¹ •
        vecMulVec (X.KOO *ᵥ X.retO t0) (X.KOO *ᵥ X.retO t0)) * (X.VOt t0 s)ᵀ) ∧
    (X.covOOcond t0 (X.VOt t0 s)).PosSemidef ∧
    (X.covOOcond t0 (X.VOt t0 s)).rank ≤ X.gatewayRank - 1 :=
  thm_2_4_2_joint_proof X t0 ht0 s hs

/-- **Theorem 2.4(3)**, the finite-sampling discrete analog: for `h > 0`, `n₀ ≥ 1`,
`z_a ∈ (0,1]`, `C_OO^DT ⪰ 0`, `rank C_OO^DT ≤ r_gw^DT − 1`, and `r_gw^DT = rank P_OC ≤ min(N_O,N_C)`. -/
theorem thm_2_4_3 [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) (h : ℝ) (hh : 0 < h)
    (n0 : ℕ) (hn0 : 1 ≤ n0) {m : ℕ} (z : Fin m → ℝ) (hz : ∀ a, 0 < z a ∧ z a ≤ 1) :
    X.KDT h *ᵥ X.aO = X.uODT h ∧ X.aO ⬝ᵥ (X.KDT h *ᵥ X.aO) = X.JDT h ∧
    (X.covOODT h (X.VODT h n0 z)).PosSemidef ∧
    (X.covOODT h (X.VODT h n0 z)).rank ≤ X.gatewayRankDT h - 1 ∧
    X.gatewayRankDT h = (X.POC h).rank ∧
    X.gatewayRankDT h ≤ min (Fintype.card O) (Fintype.card C) :=
  thm_2_4_3_proof X h hh n0 hn0 z hz

/-- **Theorem 2.4(4)**, box-truncated selection: `K_{L_C} ⪰ 0`, and for `p_box > 0`,
`C_OO^box = (p_box J_DT)⁻¹ V (K − K w wᵀ K / (wᵀ K w)) Vᵀ ⪰ 0` with rank `≤ r_gw^DT − 1`.
(The paper writes the middle factor as `K^{1/2} P_{(K^{1/2}w)^⊥} K^{1/2}`.) -/
theorem thm_2_4_4 [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) (h : ℝ) (hh : 0 < h)
    (n0 LO LC : ℕ) (hn0 : 1 ≤ n0) {m : ℕ} (z : Fin m → ℝ) (hz : ∀ a, 0 < z a ∧ z a ≤ 1)
    (hp : 0 < X.pBox h LO LC) :
    (X.KBox h LC).PosSemidef ∧
    X.covBox h n0 LO LC z = (X.pBox h LO LC * X.JDT h)⁻¹ • (X.VBox h n0 LO z *
      (X.KBox h LC - (X.wBox h LO ⬝ᵥ (X.KBox h LC *ᵥ X.wBox h LO))⁻¹ •
        vecMulVec (X.KBox h LC *ᵥ X.wBox h LO) (X.KBox h LC *ᵥ X.wBox h LO)) *
      (X.VBox h n0 LO z)ᵀ) ∧
    (X.covBox h n0 LO LC z).PosSemidef ∧
    (X.covBox h n0 LO LC z).rank ≤ X.gatewayRankDT h - 1 :=
  thm_2_4_4_proof X h hh n0 LO LC hn0 z hz hp

/-! ## Theorem 2.5: time reversal, one-way rank implications, certificates -/

/-- **Theorem 2.5(1)**, transpose symmetry in continuous and discrete time:
`G_OC = G_COᵀ`, `C_OC = C_COᵀ`, and the same at step `h`. -/
theorem thm_2_5_1_symm (X : ReversibleCTMC O C) {m k : ℕ} (V : Matrix (Fin m) O ℝ)
    (W : Matrix (Fin k) C ℝ) (h : ℝ) :
    X.GOC V W = (X.GCO W V)ᵀ ∧ X.covOC V W = (X.covCO W V)ᵀ ∧
    X.GOCDT h V W = (X.GCODT h W V)ᵀ ∧ X.covOCDT h V W = (X.covCODT h W V)ᵀ :=
  thm_2_5_1_symm_proof X V W h

/-- **Theorem 2.5(1)**, cross-covariance rank: `rank C_OC ≤ r_gw − 1` and, for `h > 0`,
`rank C_OC^DT ≤ rank P_OC − 1`, for all probe matrices. -/
theorem thm_2_5_1_rank [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) {m k : ℕ}
    (V : Matrix (Fin m) O ℝ) (W : Matrix (Fin k) C ℝ) (h : ℝ) (hh : 0 < h) :
    (X.covOC V W).rank ≤ X.gatewayRank - 1 ∧ (X.covOCDT h V W).rank ≤ (X.POC h).rank - 1 :=
  thm_2_5_1_rank_proof X V W h hh

/-- **Theorem 2.5(1)**, one-way implications: `r_gw = 1` forces `C_OO = C_CC = C_OC = 0`, and
`r_gw ≤ k` forces `rank C_OO ≤ k − 1`. -/
theorem thm_2_5_1_oneway [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) {m k : ℕ}
    (s : Fin m → ℝ) (hs : ∀ a, 0 ≤ s a) (s' : Fin k → ℝ) (hs' : ∀ b, 0 ≤ s' b) :
    (X.gatewayRank = 1 → X.covOO (X.VO s) = 0 ∧ X.covCC (X.VC s') = 0 ∧
      X.covOC (X.VO s) (X.VC s') = 0) ∧
    ∀ r : ℕ, X.gatewayRank ≤ r → (X.covOO (X.VO s)).rank ≤ r - 1 :=
  thm_2_5_1_oneway_proof X s hs s' hs'

/-- **Theorem 2.5(1)**, the converse fails: the symmetric 4-state reversible cycle with unit
intra-macrostate edges and `Q_OC = I₂` has `r_gw = 2` and identically vanishing dwell covariances. -/
theorem thm_2_5_1_cycle :
    ∃ X : ReversibleCTMC (Fin 2) (Fin 2), X.Q = cycle4Q ∧ X.gatewayRank = 2 ∧
      ∀ (m k : ℕ) (s : Fin m → ℝ) (s' : Fin k → ℝ), (∀ a, 0 ≤ s a) → (∀ b, 0 ≤ s' b) →
        X.covOO (X.VO s) = 0 ∧ X.covCC (X.VC s') = 0 ∧ X.covOC (X.VO s) (X.VC s') = 0 :=
  thm_2_5_1_cycle_proof

/-- **Theorem 2.5(2)**, the dual witness is valid on every reversible chain: for `Y ⪰ 0`,
`⟨Y, C_OO⟩ ≥ 0` (continuous and discrete time). -/
theorem thm_2_5_2 [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) {m : ℕ}
    (Y : Matrix (Fin m) (Fin m) ℝ) (hY : Y.PosSemidef) (V : Matrix (Fin m) O ℝ) (h : ℝ)
    (hh : 0 < h) :
    0 ≤ (Y * X.covOO V).trace ∧ 0 ≤ (Y * X.covOODT h V).trace :=
  thm_2_5_2_proof X Y hY V h hh

end ReversibleCTMC

/-- **Theorem 2.5(3)**, compression: for `U` with `Uᵀ U = I_k` (`k ≥ 1`) and `C ⪰ 0` with
`rank C ≤ k − 1`, `Uᵀ C U ⪰ 0` is singular (its least eigenvalue is `0`). -/
theorem thm_2_5_3_compress {m k : ℕ} (hk : 1 ≤ k) (U : Matrix (Fin m) (Fin k) ℝ)
    (hU : Uᵀ * U = 1) (Cm : Matrix (Fin m) (Fin m) ℝ) (hC : Cm.PosSemidef) (hr : Cm.rank ≤ k - 1) :
    (Uᵀ * Cm * U).PosSemidef ∧ ∃ v : Fin k → ℝ, v ≠ 0 ∧ (Uᵀ * Cm * U) *ᵥ v = 0 :=
  thm_2_5_3_compress_proof hk U hU Cm hC hr

namespace ReversibleCTMC

variable {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C]

/-- **Theorem 2.5(3)**, the certificate: `Uᵀ C_OO U ≻ 0` certifies `r_gw ≥ k + 1`; at step `h`,
`Uᵀ C_OO^DT U ≻ 0` certifies `r_gw^DT ≥ k + 1` and `min(N_O, N_C) ≥ k + 1`. -/
theorem thm_2_5_3_certificate [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) {m k : ℕ}
    (U : Matrix (Fin m) (Fin k) ℝ) (hU : Uᵀ * U = 1) (V : Matrix (Fin m) O ℝ) (h : ℝ)
    (hh : 0 < h) :
    ((Uᵀ * X.covOO V * U).PosDef → k + 1 ≤ X.gatewayRank) ∧
    ((Uᵀ * X.covOODT h V * U).PosDef →
      k + 1 ≤ X.gatewayRankDT h ∧ k + 1 ≤ min (Fintype.card O) (Fintype.card C)) :=
  thm_2_5_3_certificate_proof X U hU V h hh

/-! ## Theorem 2.6: continuous vs. discrete gateway rank -/

/-- **Theorem 2.6(1).** For `h > 0`: `1 + rank C_OO^DT ≤ r_gw^DT(h) ≤ min(N_O, N_C)`. -/
theorem thm_2_6_1 [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) (h : ℝ) (hh : 0 < h)
    {m : ℕ} (V : Matrix (Fin m) O ℝ) :
    1 + (X.covOODT h V).rank ≤ X.gatewayRankDT h ∧
    X.gatewayRankDT h ≤ min (Fintype.card O) (Fintype.card C) :=
  thm_2_6_1_proof X h hh V

/-- **Theorem 2.6(2).** If `r_gw = 1`, then as `h ↓ 0` every entry of `C_OO^DT` is `O(h⁴)` under
scaled probes `z_a = e^{−s_a h}` (`s_a > 0`) and `O(h⁶)` under fixed probes `z_a ∈ (0,1)`. -/
theorem thm_2_6_2 [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) (hr : X.gatewayRank = 1)
    (n0 : ℕ) (hn0 : 1 ≤ n0) {m : ℕ} (s : Fin m → ℝ) (hs : ∀ a, 0 < s a) (z : Fin m → ℝ)
    (hz : ∀ a, 0 < z a ∧ z a < 1) (a b : Fin m) :
    (fun h => X.covOODT h (X.VODT h n0 (fun c => Real.exp (-s c * h))) a b) =O[𝓝[>] 0]
      (fun h => h ^ 4) ∧
    (fun h => X.covOODT h (X.VODT h n0 z) a b) =O[𝓝[>] 0] (fun h => h ^ 6) :=
  thm_2_6_2_proof X hr n0 hn0 s hs z hz a b

end ReversibleCTMC

/-! ## Theorem 2.7: explicit rational gateway-blindness twins -/

/-- **Theorem 2.7.** `A'` has off-diagonal `59/169`; `a' = R a = (7, 17)/26 > 0`;
`E₂ a' = R (E₁ a)`. The matrices `Q⁽ʲ⁾ = Π_j^{-1/2} S⁽ʲ⁾ Π_j^{1/2}` are irreducible reversible
generators with symmetrizations `S⁽ʲ⁾`, gateway ranks `1` and `2`, identical open and closed dwell
densities for all `t > 0`, and for distinct positive probes `C_OO(Q⁽¹⁾) = 0` while
`rank C_OO(Q⁽²⁾) = 1`. -/
theorem thm_2_7 :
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
        X1.covOO (X1.VO s) = 0 ∧ (X2.covOO (X2.VO s)).rank = 1 :=
  thm_2_7_proof

/-! ## Corollary 2.8: static heterogeneity -/

/-- **Corollary 2.8(1).** For a finite family of reversible molecules with common weights
`α_m ≥ 0`, `∑ α_m = 1`, and a common probe grid: the pooled covariance equals
`∑ α_m C_OO^{(m)} + Cov_m(μ^{(m)}) ⪰ 0`; pooled cross Grams stay transposes; and at step `h` the
pooled conditional open-run sequence stays in the Hausdorff cone. -/
theorem cor_2_8_1 {ι : Type*} [Fintype ι] {O C : ι → Type*} [∀ i, Fintype (O i)]
    [∀ i, Fintype (C i)] [∀ i, DecidableEq (O i)] [∀ i, DecidableEq (C i)]
    [∀ i, Nonempty (O i)] [∀ i, Nonempty (C i)]
    (X : ∀ i, ReversibleCTMC (O i) (C i)) (α : ι → ℝ) (hα : ∀ i, 0 ≤ α i) (hsum : ∑ i, α i = 1)
    {m k : ℕ} (s : Fin m → ℝ) (hs : ∀ a, 0 ≤ s a) (s' : Fin k → ℝ) (h : ℝ) (hh : 0 < h)
    (n0 : ℕ) (hn0 : 1 ≤ n0) :
    (let G := ∑ i, α i • (X i).GOO ((X i).VO s)
     let μ := ∑ i, α i • (X i).muO ((X i).VO s)
     G - vecMulVec μ μ = ∑ i, α i • (X i).covOO ((X i).VO s) +
        ∑ i, α i • vecMulVec ((X i).muO ((X i).VO s) - μ) ((X i).muO ((X i).VO s) - μ) ∧
     (G - vecMulVec μ μ).PosSemidef) ∧
    (∑ i, α i • (X i).GOC ((X i).VO s) ((X i).VC s')) =
      (∑ i, α i • (X i).GCO ((X i).VC s') ((X i).VO s))ᵀ ∧
    ∀ d : ℕ, HausdorffLMI (fun j => ∑ i, α i * (X i).mO h n0 j) d :=
  cor_2_8_1_proof X α hα hsum s hs s' h hh n0 hn0

/-- **Corollary 2.8(2).** Pooling can add rank: two reversible two-state molecules, each with
`r_gw = 1` (so zero within-molecule covariance), pool to a nonzero covariance. -/
theorem cor_2_8_2 :
    ∃ (X1 X2 : ReversibleCTMC (Fin 1) (Fin 1)) (s : Fin 1 → ℝ), (∀ a, 0 ≤ s a) ∧
      X1.gatewayRank = 1 ∧ X2.gatewayRank = 1 ∧
      X1.covOO (X1.VO s) = 0 ∧ X2.covOO (X2.VO s) = 0 ∧
      (let G := (1 / 2 : ℝ) • X1.GOO (X1.VO s) + (1 / 2 : ℝ) • X2.GOO (X2.VO s)
       let μ := (1 / 2 : ℝ) • X1.muO (X1.VO s) + (1 / 2 : ℝ) • X2.muO (X2.VO s)
       G - vecMulVec μ μ ≠ 0) :=
  cor_2_8_2_proof

/-! ## Theorem 2.9: reversible open-channel pore blocker -/

namespace ReversibleCTMC

variable {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C]

/-- **Theorem 2.9(1).** With `k_on[L] > 0`, the augmented generator satisfies detailed balance with
respect to some positive vector if and only if the unblocking rates are a positive common multiple
of the open apo occupancies. -/
theorem thm_2_9_1 [Nonempty O] (X0 : ReversibleCTMC O C) (kon : ℝ) (hkon : 0 < kon)
    (koff : O → ℝ) :
    (∃ p : O ⊕ (C ⊕ Unit) → ℝ, (∀ i, 0 < p i) ∧
      ∀ i j, p i * blockerQ X0.Q kon koff i j = p j * blockerQ X0.Q kon koff j i) ↔
    ∃ c : ℝ, 0 < c ∧ ∀ o, koff o = c * X0.pi (Sum.inl o) :=
  thm_2_9_1_proof X0 kon hkon koff

/-- **Theorem 2.9(2).** Under the reversible blocker `koff = c π_O^apo`: `S_OO([L]) = S_OO(0) − k_on I`,
so the spectrum shifts by `k_on`; `e^{k_on t} f_O([L]; t)` is completely monotone; the flux is
`(J(0) + k_on π_O^tot(0)) / (1 + k_on/c)`; and `π_O^tot / J` obeys
`1/(π_O^tot/J)([L]) = 1/(π_O^tot/J)(0) + k_on`, a strict decrease. -/
theorem thm_2_9_2 [Nonempty O] [Nonempty C] (X0 : ReversibleCTMC O C) (kon c : ℝ) (hkon : 0 < kon)
    (hc : 0 < c) (XL : ReversibleCTMC O (C ⊕ Unit))
    (hQ : XL.Q = blockerQ X0.Q kon (fun o => c * X0.pi (Sum.inl o))) :
    XL.SOO = X0.SOO - kon • (1 : Matrix O O ℝ) ∧
    (∀ μ : ℝ, μ ∈ spectrum ℝ XL.SOO ↔ μ + kon ∈ spectrum ℝ X0.SOO) ∧
    (∃ lam w : O → ℝ, (∀ a, 0 < lam a) ∧ (∀ a, 0 ≤ w a) ∧
      ∀ t : ℝ, Real.exp (kon * t) * XL.fO t = ∑ a, w a * Real.exp (-lam a * t)) ∧
    XL.J = (X0.J + kon * X0.piOtot) / (1 + kon / c) ∧
    XL.piOtot / XL.J = 1 / ((X0.piOtot / X0.J)⁻¹ + kon) ∧
    XL.piOtot / XL.J < X0.piOtot / X0.J :=
  thm_2_9_2_proof X0 kon c hkon hc XL hQ

/-- **Theorem 2.9(2)**, the mean open dwell: `𝔼[T^O] = π_O^tot / J`. -/
theorem thm_2_9_2_mean [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) :
    X.meanO = X.piOtot / X.J :=
  thm_2_9_2_mean_proof X

/-- **Theorem 2.9(3).** `Q_OC([L]) = [Q_OC(0), k_on 𝟙_O]`, so `r_gw([L]) ≤ r_gw(0) + 1`; and if
`N_O = 1` or `u_O(0) ∝ Π_O^{1/2} 𝟙_O`, then `C_OO([L]) = 0` for every probe grid. -/
theorem thm_2_9_3 [Nonempty O] [Nonempty C] (X0 : ReversibleCTMC O C) (kon c : ℝ) (hkon : 0 < kon)
    (hc : 0 < c) (XL : ReversibleCTMC O (C ⊕ Unit))
    (hQ : XL.Q = blockerQ X0.Q kon (fun o => c * X0.pi (Sum.inl o))) :
    XL.QOC = Matrix.fromCols X0.QOC (fun _ _ => kon) ∧
    XL.gatewayRank ≤ X0.gatewayRank + 1 ∧
    ((Fintype.card O = 1 ∨ ∃ κ : ℝ, X0.uO = κ • X0.aO) →
      ∀ (m : ℕ) (s : Fin m → ℝ), (∀ a, 0 ≤ s a) → XL.covOO (XL.VO s) = 0) :=
  thm_2_9_3_proof X0 kon c hkon hc XL hQ

end ReversibleCTMC

/-- **Theorem 2.9(3)**, heterogeneous exit rates: a uniform reversible blocker can raise `r_gw`
from `1` to `2` (two open states, one apo closed state). -/
theorem thm_2_9_3_raise :
    ∃ (X0 : ReversibleCTMC (Fin 2) (Fin 1)) (XL : ReversibleCTMC (Fin 2) (Fin 1 ⊕ Unit))
      (kon c : ℝ), 0 < kon ∧ 0 < c ∧
      XL.Q = blockerQ X0.Q kon (fun o => c * X0.pi (Sum.inl o)) ∧
      X0.gatewayRank = 1 ∧ XL.gatewayRank = 2 :=
  thm_2_9_3_raise_proof

namespace ReversibleCTMC

variable {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C]

/-! ## Proposition 2.11: the large-step flux limit -/

/-- **Proposition 2.11**, the flux limit: `J_DT(h) → π_O^tot π_C^tot` as `h → ∞`. -/
theorem prop_2_11_flux_limit [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) :
    Tendsto (fun h => X.JDT h) atTop (𝓝 (X.piOtot * ∑ c, X.pi (Sum.inr c))) :=
  prop_2_11_flux_limit_proof X

end ReversibleCTMC

end GatingSDP
