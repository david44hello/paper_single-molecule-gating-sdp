-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Defs.Formulas
public import GatingSDP.Proofs.DwellLaw
public import GatingSDP.Proofs.DensityLinks
public import GatingSDP.Proofs.Factor
public import GatingSDP.Proofs.Dwell
public import GatingSDP.Proofs.Bins
public import GatingSDP.Proofs.RunLaw
public import GatingSDP.Proofs.Runs
public import GatingSDP.Proofs.Sampling
public import GatingSDP.Proofs.Transition
public import GatingSDP.Proofs.Examples
public import GatingSDP.Proofs.MomentConverse
public import GatingSDP.Proofs.MomentProgram
import all GatingSDP.Proofs.Dwell
import all GatingSDP.Proofs.RunLaw
import all GatingSDP.Proofs.MomentProgram

/-!
# Theorems 2.2 and 2.3
-/

@[expose] public section

namespace GatingSDP

open Matrix MeasureTheory ProbabilityTheory Asymptotics Filter Topology

universe u

namespace MainCones

/-- Facts about a mixture `f t = ∑_a w_a e^{−λ_a t}` of exponential densities with `λ_a > 0`,
`w_a ≥ 0` and `∑_a w_a/λ_a = 1`: its survival function is positive, and the conditional density and
the conditional bins given a time `≥ t₀` are mixtures with the weights
`w'_a = e^{−λ_a t₀} w_a / S t₀`. -/
private theorem mixture {ι : Type*} [Fintype ι] (lam w : ι → ℝ) (hl : ∀ a, 0 < lam a)
    (hw : ∀ a, 0 ≤ w a) (h1 : ∑ a, w a / lam a = 1) (f : ℝ → ℝ)
    (hf : ∀ t, f t = ∑ a, w a * Real.exp (-lam a * t)) (t0 : ℝ) :
    let S := fun r => ∫ t in Set.Ici r, f t
    let w' := fun a => Real.exp (-lam a * t0) / S t0 * w a
    0 < S t0 ∧ ∑ a, w' a / lam a = 1 ∧
    (∀ r, f (t0 + r) / S t0 = ∑ a, w' a * Real.exp (-lam a * r)) ∧
    ∀ lo, S lo / S t0 = ∑ a, w' a / lam a * Real.exp (-lam a * (lo - t0)) ∧
      ∀ hi, lo ≤ hi → (∫ t in Set.Ico lo hi, f t) / S t0 = ∑ a, w' a / lam a *
        (Real.exp (-lam a * (lo - t0)) - Real.exp (-lam a * (hi - t0))) := by
  intro S w'
  have hS (r : ℝ) : S r = ∑ a, w a * Real.exp (-lam a * r) / lam a :=
    (ReversibleCTMC.surv_eval lam w hl f hf r).2
  have hpos : 0 < S t0 := by
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1.trans_ne one_ne_zero)
    have hwa : 0 < w a := (hw a).lt_of_ne fun h0 => ha (by rw [← h0, zero_div])
    rw [hS]
    exact Finset.sum_pos' (fun b _ => div_nonneg (mul_nonneg (hw b) (Real.exp_pos _).le) (hl b).le)
      ⟨a, Finset.mem_univ a, div_pos (mul_pos hwa (Real.exp_pos _)) (hl a)⟩
  have hexp (a : ι) (r : ℝ) :
      Real.exp (-lam a * r) = Real.exp (-lam a * t0) * Real.exp (-lam a * (r - t0)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have htail (lo : ℝ) :
      S lo / S t0 = ∑ a, w' a / lam a * Real.exp (-lam a * (lo - t0)) := by
    rw [hS lo, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hexp a lo]
    ring
  refine ⟨hpos, ?_, fun r => ?_, fun lo => ⟨htail lo, fun hi hle => ?_⟩⟩
  · have h := htail t0
    rw [div_self hpos.ne'] at h
    simpa only [sub_self, mul_zero, Real.exp_zero, mul_one] using h.symm
  · rw [hf, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hexp a (t0 + r), add_sub_cancel_left]
    ring
  · have hbin : ∫ t in Set.Ico lo hi, f t = S lo - S hi := by
      have hi' := (ReversibleCTMC.surv_eval lam w hl f hf lo).1
      simp only [S]
      rw [integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi,
        intervalIntegral.integral_Ioi_sub_Ioi hi' hle, intervalIntegral.integral_of_le hle,
        integral_Ico_eq_integral_Ioc]
    rw [hbin, sub_div, htail, htail, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => (mul_sub _ _ _).symm

/-- The states that carry a mixture of exponential densities can be numbered. -/
private theorem reindex {ι : Type*} [Fintype ι] (lam w : ι → ℝ) (hl : ∀ a, 0 < lam a)
    (hw : ∀ a, 0 ≤ w a) (h1 : ∑ a, w a / lam a = 1) (f : ℝ → ℝ)
    (hf : ∀ t, f t = ∑ a, w a * Real.exp (-lam a * t)) :
    ∃ (n : ℕ) (lam w : Fin n → ℝ), (∀ a, 0 < lam a) ∧ (∀ a, 0 ≤ w a) ∧
      ∑ a, w a / lam a = 1 ∧ ∀ t, f t = ∑ a, w a * Real.exp (-lam a * t) := by
  let e := (Fintype.equivFin ι).symm
  exact ⟨_, lam ∘ e, w ∘ e, fun a => hl _, fun a => hw _,
    (e.sum_comp fun a => w a / lam a).trans h1,
    fun t => (hf t).trans (e.sum_comp fun a => w a * Real.exp (-lam a * t)).symm⟩

end MainCones

namespace ReversibleCTMC

variable {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C] [Nonempty O]
  [Nonempty C] {Ω : Type*} [MeasurableSpace Ω]

/-- **Theorem 2.2**, the dwell densities. Given an opening between `s` and `s + h`, the channel stays
open for a further time `t` with a probability that tends to `∫_t^∞ f_O` as `h ↓ 0`; the same for
closings and `f_C`. -/
theorem theorem_2_2_density_proof (X : ReversibleCTMC O C) {Pr : Measure Ω} {ξ : ℝ → Ω → O ⊕ C}
    (hξ : X.IsStationaryChain Pr ξ) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Tendsto (fun h => Pr.real (ClosedAt ξ s ∩ OpenOn ξ (s + h) (s + h + t)) /
      Pr.real (ClosedAt ξ s ∩ OpenAt ξ (s + h))) (𝓝[>] 0) (𝓝 (∫ r in Set.Ici t, X.fO r)) ∧
    Tendsto (fun h => Pr.real (OpenAt ξ s ∩ ClosedOn ξ (s + h) (s + h + t)) /
      Pr.real (OpenAt ξ s ∩ ClosedAt ξ (s + h))) (𝓝[>] 0) (𝓝 (∫ r in Set.Ici t, X.fC r)) := by
  exact X.sec_2_1_dwell_law_proof hξ s t hs ht

/-- **Theorem 2.2(1).** With orthonormal eigenvectors `v_a` of `S_OO` for `−λ_a < 0`,
`f_O(t) = ∑_a (u_Oᵀ v_a)²/J · e^{−λ_a t}` and `∫ λ⁻¹ dμ_O = 1`; the same for closed dwells. -/
theorem theorem_2_2_1_proof (X : ReversibleCTMC O C) :
    (∃ (lam : O → ℝ) (v : O → O → ℝ), (∀ a b, v a ⬝ᵥ v b = if a = b then 1 else 0) ∧
      (∀ a, 0 < lam a ∧ X.SOO *ᵥ v a = -lam a • v a) ∧
      (∀ t, 0 ≤ t → X.fO t = ∑ a, (X.uO ⬝ᵥ v a) ^ 2 / X.J * Real.exp (-lam a * t)) ∧
      ∑ a, (X.uO ⬝ᵥ v a) ^ 2 / X.J / lam a = 1) ∧
    ∃ (lam : C → ℝ) (v : C → C → ℝ), (∀ a b, v a ⬝ᵥ v b = if a = b then 1 else 0) ∧
      (∀ a, 0 < lam a ∧ X.SCC *ᵥ v a = -lam a • v a) ∧
      (∀ t, 0 ≤ t → X.fC t = ∑ a, (X.uC ⬝ᵥ v a) ^ 2 / X.J * Real.exp (-lam a * t)) ∧
      ∑ a, (X.uC ⬝ᵥ v a) ^ 2 / X.J / lam a = 1 := by
  obtain ⟨lam, v, hv, he, hl, hf, h1⟩ := X.thm_2_2_1_weights_proof
  obtain ⟨-, hJ, hfC, -⟩ := X.thm_2_2_closed_proof
  obtain ⟨lam', v', hv', he', hl', hf', h1'⟩ := X.swap.thm_2_2_1_weights_proof
  rw [hJ, hfC] at hf'
  rw [hJ] at h1'
  exact ⟨⟨lam, v, hv, fun a => ⟨hl a, he a⟩, fun t _ => hf t, h1⟩,
    lam', v', hv', fun a => ⟨hl' a, he' a⟩, fun t _ => hf' t, h1'⟩

/-- **Theorem 2.2(2), (3)**, for open and for closed dwells. With `S r = ∫_r^∞ f = ℙ(T ≥ r)`, the
density given `T ≥ t₀` has the weights `w'_a = e^{−λ_a t₀} w_a / S t₀ ≥ 0`, and the bins `[lo, hi)`
and `[lo, ∞)` have the conditional probabilities `∑_a (w'_a/λ_a) a(λ_a)`. -/
theorem theorem_2_2_2_proof (X : ReversibleCTMC O C) (f : ℝ → ℝ) (hf : f = X.fO ∨ f = X.fC) :
    ∃ (n : ℕ) (lam w : Fin n → ℝ), (∀ a, 0 < lam a ∧ 0 ≤ w a) ∧ ∑ a, w a / lam a = 1 ∧
      (∀ t, 0 ≤ t → f t = ∑ a, w a * Real.exp (-lam a * t)) ∧ ∀ t0, 0 ≤ t0 →
        let S := fun r => ∫ t in Set.Ici r, f t
        let w' := fun a => Real.exp (-lam a * t0) / S t0 * w a
        0 < S t0 ∧ ∑ a, w' a / lam a = 1 ∧
        (∀ r, 0 ≤ r → f (t0 + r) / S t0 = ∑ a, w' a * Real.exp (-lam a * r)) ∧
        ∀ lo, t0 ≤ lo → S lo / S t0 = ∑ a, w' a / lam a * Real.exp (-lam a * (lo - t0)) ∧
          ∀ hi, lo ≤ hi → (∫ t in Set.Ico lo hi, f t) / S t0 = ∑ a, w' a / lam a *
            (Real.exp (-lam a * (lo - t0)) - Real.exp (-lam a * (hi - t0))) := by
  obtain ⟨n, lam, w, hl, hw, h1, hf'⟩ : ∃ (n : ℕ) (lam w : Fin n → ℝ), (∀ a, 0 < lam a) ∧
      (∀ a, 0 ≤ w a) ∧ ∑ a, w a / lam a = 1 ∧ ∀ t, f t = ∑ a, w a * Real.exp (-lam a * t) := by
    rcases hf with rfl | rfl
    · obtain ⟨lam, w, hl, -, hw, h1, hf'⟩ := X.thm_2_2_1_open_proof
      exact MainCones.reindex lam w hl hw h1 _ hf'
    · obtain ⟨lam, w, hl, -, hw, h1, hf'⟩ := X.thm_2_2_1_closed_proof
      exact MainCones.reindex lam w hl hw h1 _ hf'
  refine ⟨n, lam, w, fun a => ⟨hl a, hw a⟩, h1, fun t _ => hf' t, fun t0 _ => ?_⟩
  obtain ⟨hS, hn, hd, hb⟩ := MainCones.mixture lam w hl hw h1 f hf' t0
  exact ⟨hS, hn, fun r _ => hd r, fun lo _ => hb lo⟩

/-- **Theorem 2.2(3)**, the certificate, for open and for closed dwells. Bins `[τ_k, τ_{k+1})`,
`k < N`, and the tail bin `[τ_N, ∞)`: if `yᵀ a(λ) ≥ 0` for all `λ > 0`, then `yᵀ q ≥ 0`. For bins of
width `Δ`, `yᵀ a(λ) = P_y(e^{−λΔ})` with `P_y(x) = y₀ + ∑_k (y_k − y_{k−1}) x^k`. -/
theorem theorem_2_2_3_proof (X : ReversibleCTMC O C) (f : ℝ → ℝ) (hf : f = X.fO ∨ f = X.fC) (N : ℕ)
    (y : ℕ → ℝ) :
    let ya := fun (τ : ℕ → ℝ) (lam : ℝ) => (∑ k ∈ Finset.range N, y k *
      (Real.exp (-lam * (τ k - τ 0)) - Real.exp (-lam * (τ (k + 1) - τ 0)))) +
        y N * Real.exp (-lam * (τ N - τ 0))
    (∀ τ : ℕ → ℝ, 0 ≤ τ 0 → StrictMono τ → (∀ lam, 0 < lam → 0 ≤ ya τ lam) →
      0 ≤ ((∑ k ∈ Finset.range N, y k * ∫ t in Set.Ico (τ k) (τ (k + 1)), f t) +
        y N * ∫ t in Set.Ici (τ N), f t) / ∫ t in Set.Ici (τ 0), f t) ∧
    ∀ t0 Δ lam : ℝ, 0 ≤ t0 → 0 < Δ → 0 < lam → ya (fun k => t0 + k * Δ) lam =
      y 0 + ∑ k ∈ Finset.Icc 1 N, (y k - y (k - 1)) * Real.exp (-lam * Δ) ^ k := by
  intro ya
  constructor
  · intro τ hτ0 hτ hy
    obtain ⟨n, lam, w, hlw, -, -, hall⟩ := X.theorem_2_2_2_proof f hf
    obtain ⟨hS, -, -, hb⟩ := hall (τ 0) hτ0
    have hle (k : ℕ) : τ 0 ≤ τ k := hτ.monotone (Nat.zero_le k)
    have hbin (k : ℕ) := (hb (τ k) (hle k)).2 (τ (k + 1)) (hτ.monotone k.le_succ)
    have hyq : ((∑ k ∈ Finset.range N, y k * ∫ t in Set.Ico (τ k) (τ (k + 1)), f t) +
        y N * ∫ t in Set.Ici (τ N), f t) / ∫ t in Set.Ici (τ 0), f t =
        ∑ a, Real.exp (-lam a * τ 0) / (∫ t in Set.Ici (τ 0), f t) * w a / lam a *
          ya τ (lam a) := by
      rw [add_div, Finset.sum_div]
      simp only [mul_div_assoc] at hbin ⊢
      have htail := (hb (τ N) (hle N)).1
      simp only [mul_div_assoc] at htail
      simp only [hbin, htail, ya, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      congr 1
      · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => by ring
      · exact Finset.sum_congr rfl fun a _ => by ring
    rw [hyq]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (div_nonneg (mul_nonneg
      (div_nonneg (Real.exp_pos _).le hS.le) (hlw a).2) (hlw a).1.le) (hy _ (hlw a).1)
  · intro t0 Δ lam _ _ _
    rw [← thm_2_2_3_poly_proof N y lam Δ]
    simp only [ya, Nat.cast_zero, zero_mul, add_zero, add_sub_cancel_left, Nat.cast_add,
      Nat.cast_one]

/-- **Theorem 2.3(1).** For every step `h > 0`: `P = e^{Qh}` is stochastic with positive entries and
reversible, `M = Π^{1/2} P Π^{-1/2}` is symmetric, `0 ≺ M ⪯ I`, `0 ≺ M_OO ≺ I`, `0 ≺ M_CC ≺ I`. -/
theorem theorem_2_3_1_proof (X : ReversibleCTMC O C) (h : ℝ) (hh : 0 < h) :
    (∀ i, ∑ j, X.P h i j = 1) ∧ (∀ i j, 0 < X.P h i j) ∧
    (∀ i j, X.pi i * X.P h i j = X.pi j * X.P h j i) ∧
    (∀ i j, X.M h i j = X.sqrtPi i * X.P h i j / X.sqrtPi j) ∧ (X.M h).IsSymm ∧
    (X.M h).PosDef ∧ (1 - X.M h).PosSemidef ∧ (X.MOO h).PosDef ∧ (1 - X.MOO h).PosDef ∧
    (X.MCC h).PosDef ∧ (1 - X.MCC h).PosDef := by
  obtain ⟨h1, h2, -, h4, h5, h6, h7, h8, h9, h10⟩ := X.thm_2_3_1_proof h hh
  exact ⟨h1, X.thm_2_3_1_irreducible_proof h hh, h2, X.M_eq_P h, h4, h5, h6, h7, h8, h9, h10⟩

/-- **Theorem 2.3(2)**, the law of an open run of the frames that starts at frame `s + 1`. It starts
there with probability `J_DT > 0`, and has length `n` with the printed probability
`∑_a ν_a (1 − ρ_a) ρ_a^{n−1}`, `ρ_a ∈ (0, 1)`, `∑_a ν_a = 1`. Given a length `≥ n₀` the weights are
divided by `ℙ(N^O ≥ n₀)`. -/
theorem theorem_2_3_2_proof (X : ReversibleCTMC O C) {Pr : Measure Ω} {ξ : ℝ → Ω → O ⊕ C}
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
          ∑ a, ν a * (1 - ρ a) * ρ a ^ (n0 - 1) / (Pr[|E]).real {ω | n0 ≤ N ω} * ρ a ^ k := by
  intro E N
  have := hξ.isProbabilityMeasure
  obtain ⟨hu, -, hJ, ρ, w, hρ, hw, h1, hp, ht⟩ := X.thm_2_3_2_proof h hh
  obtain ⟨hE, -, hlaw, -, hcond⟩ := X.thm_2_3_2_run_law_proof hξ h hh s
  have := cond_prob (hE ▸ hJ)
  have hO : Measurable N := (hξ.measurable_runs h hh.le s).2.2.1
  -- the weights
  have hν (a : O) : w a / (1 - ρ a) * (1 - ρ a) = w a :=
    div_mul_cancel₀ _ (sub_pos.mpr (hρ a).2).ne'
  -- the probability of a run of length at least `n₀`
  have htail (n0 : ℕ) (hn0 : 1 ≤ n0) : (Pr[|E]).real {ω | n0 ≤ N ω} = X.tailO h n0 := by
    have hs := hasSum_union (μ := Pr[|E]) (s := fun k => {ω | N ω = n0 + k})
      (fun k => hO (measurableSet_singleton _)) fun i j hij =>
        Set.disjoint_left.mpr fun ω hi hj => hij (Nat.add_left_cancel (hi.symm.trans hj))
    have hU : ⋃ k, {ω | N ω = n0 + k} = {ω | n0 ≤ N ω} := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, le_iff_exists_add]
    have hk (k : ℕ) : (Pr[|E]).real {ω | N ω = n0 + k} = X.pO h (n0 + k) :=
      hlaw _ (hn0.trans (Nat.le_add_right n0 k))
    simp only [hU, hk] at hs
    exact hs.tsum_eq.symm
  refine ⟨hu, hE, hJ, ρ, fun a => w a / (1 - ρ a), fun a => ⟨(hρ a).1, (hρ a).2,
    div_nonneg (hw a) (sub_pos.mpr (hρ a).2).le⟩, h1, fun n hn => ⟨hlaw n hn, ?_⟩,
    fun n0 hn0 => ⟨?_, fun k => ?_⟩⟩
  · simp only [hν]
    exact (hlaw n hn).trans (hp n hn)
  · rw [htail n0 hn0]
    exact (ht n0 hn0).1
  · simp only [hν, htail n0 hn0]
    exact (hcond n0 k hn0).trans ((ht n0 hn0).2.2 k)

/-- **Theorem 2.3(3)**, for the chain: the sequence `m_k = ℙ(N^O = n₀ + k ∣ N^O ≥ n₀)` satisfies the
Hausdorff inequalities of every order. -/
theorem theorem_2_3_3_chain_proof (X : ReversibleCTMC O C) {Pr : Measure Ω} {ξ : ℝ → Ω → O ⊕ C}
    (hξ : X.IsStationaryChain Pr ξ) (h : ℝ) (hh : 0 < h) (s n0 : ℕ) (hn0 : 1 ≤ n0) (d : ℕ) :
    HausdorffLMI (fun k => (Pr[|{ω | OpenEntry (frames ξ h ω) s ∧ n0 ≤ runO (frames ξ h ω) s}]).real
      {ω | runO (frames ξ h ω) s = n0 + k}) d := by
  have hm := funext fun k => (X.thm_2_3_2_run_law_proof hξ h hh s).2.2.2.2 n0 k hn0
  rw [hm]
  exact X.thm_2_3_3_chain_proof h hh n0 hn0 d

end ReversibleCTMC

/-- **Theorem 2.3(3)**, the characterization: `m_0, …, m_d` are the moments of a finite measure on
`[0, 1]` if and only if the Hausdorff inequalities of order `d` hold. -/
theorem theorem_2_3_3_proof (m : ℕ → ℝ) (d : ℕ) :
    (∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
      ∀ k ≤ d, m k = ∫ ρ, ρ ^ k ∂μ) ↔ HausdorffLMI m d := by
  exact (thm_2_3_3_characterization_proof m d).symm

/-- **Theorem 2.3(3)**, the cone is an outer one: `m_k = 1/10` satisfies all inequalities, with sum
`≤ 1` for `d ≤ 9`, but is no sum `∑_a w_a ρ_a^k` with `ρ_a ∈ (0, 1)`, `w_a ≥ 0`. And the localizer is
needed: `(1, 0.5, 0.9)` has `H_0 ⪰ 0`, but no measure on `[0, 1]` has these moments. -/
theorem theorem_2_3_3_outer_proof :
    (∀ d, HausdorffLMI (fun _ => 1 / 10) d) ∧
    (∀ d ≤ 9, ∑ _k ∈ Finset.range (d + 1), (1 / 10 : ℝ) ≤ 1) ∧
    (∀ (n : ℕ) (ρ w : Fin n → ℝ), (∀ a, 0 < ρ a ∧ ρ a < 1 ∧ 0 ≤ w a) →
      ¬ ∀ k ≤ 1, (1 / 10 : ℝ) = ∑ a, w a * ρ a ^ k) ∧
    ∀ m : ℕ → ℝ, m 0 = 1 → m 1 = 0.5 → m 2 = 0.9 → (hankel0 m 1).PosSemidef ∧
      ¬ ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
        ∀ k ≤ 2, m k = ∫ ρ, ρ ^ k ∂μ := by
  obtain ⟨h1, h2, h3⟩ := thm_2_3_3_outer_example_proof
  refine ⟨h1, h2, fun n ρ w hw => h3 n ρ w (fun a => ⟨(hw a).1, (hw a).2.1⟩) fun a => (hw a).2.2,
    fun m hm0 hm1 hm2 => ?_⟩
  obtain ⟨hH, hL⟩ := thm_2_3_3_localizer_proof m hm0 hm1 hm2
  exact ⟨hH, fun hμ => hL ((thm_2_3_3_characterization_proof m 2).mpr hμ)⟩

/-- **Theorem 2.3(4)**, the program over `𝒦_HH` with the observed moments `I`: it is convex, the
uniform moments `1/(k+1)` are interior, the infimum is attained if `m_0` is observed, and the program
with `m_0 ≤ R` has a minimum. Without `m_0` the projection need not be closed and the infimum need
not be attained: `d = 2`, `I = {1, 2}`, `Σ = 1`, `m̂ = (1, 0)`. -/
theorem theorem_2_3_4_program_proof :
    (∀ (d : ℕ) (I : Finset ℕ), (∀ i ∈ I, i ≤ d) → ∀ Sig : Matrix I I ℝ, Sig.PosDef →
      ∀ mhat : I → ℝ, Convex ℝ (khh d) ∧ ConvexOn ℝ (khh d) (objHH I Sig mhat) ∧
        (fun k : ℕ => (1 : ℝ) / (k + 1)) ∈ interior (khh d) ∧
        (0 ∈ I → ∃ m ∈ khh d, objHH I Sig mhat m = zHH d I Sig mhat) ∧
        ∀ R : ℝ, 0 ≤ R → ∃ m ∈ khh d, m 0 ≤ R ∧
          ∀ m' ∈ khh d, m' 0 ≤ R → objHH I Sig mhat m ≤ objHH I Sig mhat m') ∧
    ¬ IsClosed ((fun (m : ℕ → ℝ) (i : ({1, 2} : Finset ℕ)) => m i) '' khh 2) ∧
    (let mhat : ({1, 2} : Finset ℕ) → ℝ := fun i => if (i : ℕ) = 1 then 1 else 0
     zHH 2 {1, 2} 1 mhat = 0 ∧ ∀ m ∈ khh 2, 0 < objHH {1, 2} 1 mhat m) := by
  refine ⟨fun d I hI Sig hSig mhat => ?_, thm_2_3_4_not_attained_proof.1,
    thm_2_3_4_not_attained_proof.2⟩
  obtain ⟨hc, -, ho, -, hint⟩ := thm_2_3_4_convex_slater_proof d I Sig hSig mhat
  obtain ⟨hatt, hR⟩ := thm_2_3_4_attained_proof d I hI Sig hSig mhat
  refine ⟨hc, ho, hint, fun h0 => ?_, hR⟩
  obtain ⟨m, hm, hz, -⟩ := hatt h0
  exact ⟨m, hm, hz⟩

/-- **Theorem 2.3(4)**, duality. `z_HH` is the largest `−∑_i y_i m̂_i` over the `y` that vanish on
omitted moments, have `∑_k y_k ρ^k ≥ 0` on `[0, 1]` and `‖Σ^{1/2} y‖₂ ≤ 1`. If `z_HH > z ≥ 0`, such a
`y` separates: `∑_i y_i m_i ≥ 0` on `𝒦_HH` and `< 0` on the ellipsoid of radius `z`, so the ellipsoid
contains no point of `𝒦_HH`, in particular (Theorem 2.3(3)) no run sequence of a reversible chain. -/
theorem theorem_2_3_4_duality_proof (d : ℕ) (I : Finset ℕ) (hI : ∀ i ∈ I, i ≤ d) (Sig : Matrix I I ℝ)
    (hSig : Sig.PosDef) (mhat : I → ℝ) :
    let dual := fun y : ℕ → ℝ => (∀ i, i ∉ I → y i = 0) ∧
      ∀ ρ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ∑ k ∈ Finset.range (d + 1), y k * ρ ^ k
    IsGreatest {r : ℝ | ∃ y, dual y ∧ dualNorm Sig (fun i : I => y i) ≤ 1 ∧
      r = -∑ i : I, y i * mhat i} (zHH d I Sig mhat) ∧
    ∀ z, 0 ≤ z → z < zHH d I Sig mhat → (∃ y, dual y ∧
      ∑ i : I, y i * mhat i < -(z * dualNorm Sig (fun i : I => y i)) ∧
      (∀ m ∈ khh d, 0 ≤ ∑ i : I, y i * m i) ∧
      ∀ m, objHH I Sig mhat m ≤ z → ∑ i : I, y i * m i < 0) ∧
      ∀ m ∈ khh d, z < objHH I Sig mhat m := by
  intro dual
  constructor
  · have hset : {r : ℝ | ∃ y, dual y ∧ dualNorm Sig (fun i : I => y i) ≤ 1 ∧
        r = -∑ i : I, y i * mhat i} = {r : ℝ | ∃ y : ℕ → ℝ, (∀ i, i ∉ I → y i = 0) ∧
        (∀ ρ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ∑ k ∈ Finset.range (d + 1), y k * ρ ^ k) ∧
        dualNorm Sig (fun i : I => y i) ≤ 1 ∧ r = -∑ i : I, y i * mhat i} := by
      simp only [dual, and_assoc]
    rw [hset]
    exact thm_2_3_4_duality_proof d I hI Sig hSig mhat
  · intro z hz hzz
    obtain ⟨⟨y, h0, hp, hlt, hm, he⟩, -⟩ :=
      thm_2_3_4_certificate_proof.{0} d I hI Sig hSig mhat z hz hzz
    exact ⟨⟨y, ⟨h0, hp⟩, hlt, hm, he⟩, fun m hm =>
      hzz.trans_le (MomentProgram.zHH_le I Sig mhat hm)⟩

end GatingSDP
