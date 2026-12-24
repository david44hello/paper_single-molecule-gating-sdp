-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Defs.Formulas
public import GatingSDP.Proofs.BlockedChain
public import GatingSDP.Proofs.Factor
public import GatingSDP.Proofs.BoxPairs
public import GatingSDP.Proofs.Level
public import Mathlib.RingTheory.Polynomial.Bernstein

/-!
# Section 2: factorizations, uniqueness, further links, and the level of the tests

Steps on the way to `GatingSDP.Paper.Theorems`, and some facts that are only here: the stationary law
is unique, detailed balance is the symmetry of `S`, the pooled sampler for pairs of runs, and the
occupancies of the blocked chain.
-/

@[expose] public section

namespace GatingSDP

open Matrix MeasureTheory ProbabilityTheory Filter Topology

namespace ReversibleCTMC

variable {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C]
variable {Ω : Type*} [MeasurableSpace Ω]

/-! ## Section 2.1: the stationary law and the symmetric generator -/

/-- **Section 2.1.** `π` is stationary, and it is the only solution of `pᵀ Q = 0` with sum `1`. -/
theorem sec_2_1_stationary (X : ReversibleCTMC O C) :
    (∀ j, ∑ i, X.pi i * X.Q i j = 0) ∧
    ∀ p : O ⊕ C → ℝ, (∀ j, ∑ i, p i * X.Q i j = 0) → ∑ i, p i = 1 → p = X.pi :=
  sec_2_1_stationary_proof X

/-- **Definition 2.1**, "equivalently": for any matrix `Q` and any positive vector `π`, detailed
balance holds if and only if `Π^{1/2} Q Π^{-1/2}` is symmetric. -/
theorem def_2_1_balance {S : Type*} [Fintype S] (Q : Matrix S S ℝ) (p : S → ℝ)
    (hp : ∀ i, 0 < p i) :
    (∀ i j, p i * Q i j = p j * Q j i) ↔
      (Matrix.of fun i j => √(p i) * Q i j / √(p j)).IsSymm :=
  def_2_1_balance_proof Q p hp

/-! ## Theorem 2.2: the weights, closed runs, and the check of the polynomial -/

/-- **Theorem 2.2(1)**, the weights: with an orthonormal basis of eigenvectors `v_a` of `S_OO`,
`S_OO v_a = −λ_a v_a`, `λ_a > 0`, the open-dwell density is `∑_a (u_Oᵀ v_a)² / J · e^{−λ_a t}`. -/
theorem thm_2_2_1_weights [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) :
    ∃ (lam : O → ℝ) (v : O → O → ℝ), (∀ a b, v a ⬝ᵥ v b = if a = b then 1 else 0) ∧
      (∀ a, X.SOO *ᵥ v a = -lam a • v a) ∧ (∀ a, 0 < lam a) ∧
      (∀ t : ℝ, X.fO t = ∑ a, (X.uO ⬝ᵥ v a) ^ 2 / X.J * Real.exp (-lam a * t)) ∧
      ∑ a, (X.uO ⬝ᵥ v a) ^ 2 / X.J / lam a = 1 :=
  thm_2_2_1_weights_proof X

/-- **Theorem 2.2**, closed dwells as events: if `ξ` is a stationary version of `X`, then `ξ` with
the two classes exchanged is one of `X.swap`, and its open runs are the closed runs of `ξ`. So all
laws of open dwells and open runs hold for closed ones. -/
theorem thm_2_2_closed_process (X : ReversibleCTMC O C) {Pr : Measure Ω} {ξ : ℝ → Ω → O ⊕ C}
    (hξ : X.IsStationaryChain Pr ξ) :
    X.swap.IsStationaryChain Pr (fun t ω => (ξ t ω).swap) ∧
    ∀ (h : ℝ) (ω : Ω) (s : ℕ),
      (OpenEntry (frames (fun t ω => (ξ t ω).swap) h ω) s ↔ ClosedEntry (frames ξ h ω) s) ∧
      runO (frames (fun t ω => (ξ t ω).swap) h ω) s = runC (frames ξ h ω) s ∧
      runOC (frames (fun t ω => (ξ t ω).swap) h ω) s = runCO (frames ξ h ω) s :=
  thm_2_2_closed_process_proof X hξ

end ReversibleCTMC

/-- **Theorem 2.2(3)**, the check of `P_y` without a grid: a real polynomial is nonnegative on
`[0, 1]` if and only if it is nonnegative at `0`, at `1` and at the roots of its derivative in
`(0, 1)`. Nonnegative coefficients in a Bernstein basis are sufficient. -/
theorem thm_2_2_3_check (P : Polynomial ℝ) :
    ((∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ P.eval x) ↔
      0 ≤ P.eval 0 ∧ 0 ≤ P.eval 1 ∧
        ∀ r ∈ Set.Ioo (0 : ℝ) 1, P.derivative.eval r = 0 → 0 ≤ P.eval r) ∧
    ∀ (n : ℕ) (b : ℕ → ℝ), (∀ k, 0 ≤ b k) →
      P = ∑ k ∈ Finset.range (n + 1), Polynomial.C (b k) * bernsteinPolynomial ℝ n k →
        ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ P.eval x :=
  thm_2_2_3_check_proof P

namespace ReversibleCTMC

variable {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C]
variable {Ω : Type*} [MeasurableSpace Ω]

/-! ## Theorem 2.4: the printed factorizations -/

/-- **Theorem 2.4(1), (2)**, the factorization. With the positive definite root `R` of `−S_CC`, `B =
S_OC R⁻¹` and `x = R Π_C^{1/2} 𝟙_C`: `rank B = r_gw`, `B x = u_O`, `‖x‖² = J`, `x = Bᵀ Π_O^{1/2}
𝟙_O`, and `C_OO = J⁻¹ V B (I − x xᵀ/‖x‖²) Bᵀ Vᵀ` for every probe matrix `V`. In the jointly
conditioned case, with `F = V B/√J` and `b = Bᵀ r/√J` for the retention row `r`: `p = ‖b‖²` and
`C_OO^cond = p⁻¹ F (I − b bᵀ/p) Fᵀ`. -/
theorem thm_2_4_1_factor [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) :
    ∃ R : Matrix C C ℝ, R.PosDef ∧ R * R = -X.SCC ∧
      (let B := X.SOC * R⁻¹
       let x := R *ᵥ X.aC
       1 ≤ X.gatewayRank ∧ B.rank = X.gatewayRank ∧ B *ᵥ x = X.uO ∧ x ⬝ᵥ x = X.J ∧ x = Bᵀ *ᵥ X.aO ∧
       (∀ (m : ℕ) (V : Matrix (Fin m) O ℝ),
         X.covOO V = X.J⁻¹ • (V * B * (1 - (x ⬝ᵥ x)⁻¹ • vecMulVec x x) * Bᵀ * Vᵀ)) ∧
       ∀ (t0 : ℝ), 0 ≤ t0 → ∀ (m : ℕ) (V : Matrix (Fin m) O ℝ),
         let F := (√X.J)⁻¹ • (V * B)
         let b := (√X.J)⁻¹ • (Bᵀ *ᵥ X.retO t0)
         X.pJoint t0 = b ⬝ᵥ b ∧
         X.covOOcond t0 V =
           (X.pJoint t0)⁻¹ • (F * (1 - (X.pJoint t0)⁻¹ • vecMulVec b b) * Fᵀ)) :=
  thm_2_4_1_factor_proof X

/-- **Theorem 2.4(2)**, "equality possible": if `r_gw = 1`, or if all open states have the same exit
rate (the open class is lumpable), then the two retention events are uncorrelated,
`p = ℙ(T^O ≥ t₀)²`. -/
theorem thm_2_4_2_equality [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C)
    (hr : X.gatewayRank = 1 ∨ ∃ κ : ℝ, X.uO = κ • X.aO) (t0 : ℝ) (ht0 : 0 ≤ t0) :
    X.pJoint t0 = X.survO t0 ^ 2 :=
  thm_2_4_2_equality_proof X hr t0 ht0

/-- **Theorem 2.4(3), (4)**, the factorizations in the frames. With the positive definite root `R`
of `I − M_CC`, `B = M_OC R⁻¹` and `x = R Π_C^{1/2} 𝟙_C = Bᵀ Π_O^{1/2} 𝟙_O`, the covariance is
`J_DT⁻¹ V B (I − x xᵀ/‖x‖²) Bᵀ Vᵀ`. With the positive semidefinite root `T` of `K_{L_C}` and `t = T
w`, the box covariance is `(p_box J_DT)⁻¹ V T (I − t tᵀ/‖t‖²) T Vᵀ`. -/
theorem thm_2_4_3_factor [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) (h : ℝ) (hh : 0 < h) :
    (∃ R : Matrix C C ℝ, R.PosDef ∧ R * R = 1 - X.MCC h ∧
      (let B := X.MOC h * R⁻¹
       let x := R *ᵥ X.aC
       B.rank = X.gatewayRankDT h ∧ B *ᵥ x = X.uODT h ∧ x ⬝ᵥ x = X.JDT h ∧ x = Bᵀ *ᵥ X.aO ∧
       ∀ (m : ℕ) (V : Matrix (Fin m) O ℝ),
         X.covOODT h V = (X.JDT h)⁻¹ • (V * B * (1 - (x ⬝ᵥ x)⁻¹ • vecMulVec x x) * Bᵀ * Vᵀ))) ∧
    ∀ LO LC : ℕ, 1 ≤ LO → 1 ≤ LC →
      ∃ T : Matrix O O ℝ, T.PosSemidef ∧ T * T = X.KBox h LC ∧
        (let t := T *ᵥ X.wBox h LO
         t ⬝ᵥ t = X.pBox h LO LC * X.JDT h ∧ 0 < t ⬝ᵥ t ∧
         ∀ (m n0 : ℕ) (z : Fin m → ℝ), 1 ≤ n0 →
           X.covBox h n0 LO LC z = (X.pBox h LO LC * X.JDT h)⁻¹ •
             (X.VBox h n0 LO z * T * (1 - (t ⬝ᵥ t)⁻¹ • vecMulVec t t) * T *
               (X.VBox h n0 LO z)ᵀ)) :=
  thm_2_4_3_factor_proof X h hh

/-- **Theorem 2.4(4)**, the pooled sampler for pairs. In a recording of `T > 1 + L_O + L_C` frames,
`L_O, L_C ≥ 1`, keep the entries with `t_start + L_O + L_C < T`. For all probes `f`, `g` the ratio
of the expected totals over the open-closed pairs in the box equals the one over the closed-open
pairs, and both equal the box average at any single entry. -/
theorem thm_2_4_4_pooled_pairs [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) {Pr : Measure Ω}
    {ξ : ℝ → Ω → O ⊕ C} (hξ : X.IsStationaryChain Pr ξ) (h : ℝ) (hh : 0 < h) (T LO LC : ℕ)
    (hLO : 1 ≤ LO) (hLC : 1 ≤ LC) (hT : 1 + LO + LC < T) (f g : ℕ → ℝ) :
    let kept := (Finset.range T).filter (fun s => s + 1 + LO + LC < T)
    let totalOC := fun F : ℕ → ℕ → ℝ => ∫ ω, ∑ s ∈ kept,
      {ω | BoxOC (frames ξ h ω) s LO LC}.indicator
        (fun ω => F (runO (frames ξ h ω) s) (runOC (frames ξ h ω) s)) ω ∂Pr
    let totalCO := fun F : ℕ → ℕ → ℝ => ∫ ω, ∑ s ∈ kept,
      {ω | BoxCO (frames ξ h ω) s LO LC}.indicator
        (fun ω => F (runCO (frames ξ h ω) s) (runC (frames ξ h ω) s)) ω ∂Pr
    0 < totalOC (fun _ _ => 1) ∧ 0 < totalCO (fun _ _ => 1) ∧
    totalOC (fun n c => f n * g c) / totalOC (fun _ _ => 1) =
      totalCO (fun n c => f n * g c) / totalCO (fun _ _ => 1) ∧
    ∀ s : ℕ, totalOC (fun n c => f n * g c) / totalOC (fun _ _ => 1) =
      ∫ ω, f (runO (frames ξ h ω) s) * g (runOC (frames ξ h ω) s)
        ∂Pr[|{ω | BoxOC (frames ξ h ω) s LO LC}] :=
  thm_2_4_4_pooled_pairs_proof X hξ h hh T LO LC hLO hLC hT f g

/-! ## Theorem 2.9: the blocked chain exists, and equal unblocking rates -/

/-- **Theorem 2.9**, the blocked chain: for every apo chain, `k_on > 0` and `c > 0` there is a
reversible chain with the generator of the reversible blocker, so the statements about it are about
something. Its occupancies are the apo ones divided by `1 + k_on/c`, and the blocked state has the
rest. -/
theorem thm_2_9_exists [Nonempty O] (X0 : ReversibleCTMC O C) (kon c : ℝ) (hkon : 0 < kon)
    (hc : 0 < c) :
    ∃ XL : ReversibleCTMC O (C ⊕ Unit),
      XL.Q = blockerQ X0.Q kon (fun o => c * X0.pi (Sum.inl o)) ∧
      (∀ o, XL.pi (Sum.inl o) = X0.pi (Sum.inl o) / (1 + kon / c)) ∧
      (∀ c', XL.pi (Sum.inr (Sum.inl c')) = X0.pi (Sum.inr c') / (1 + kon / c)) ∧
      XL.pi (Sum.inr (Sum.inr ())) = kon / c / (1 + kon / c) :=
  thm_2_9_exists_proof X0 kon c hkon hc

/-- **Theorem 2.9(1)**, equal unblocking rates `k > 0`: detailed balance holds if and only if all
open states have the same apo occupancy. If `π_{o₁} ≠ π_{o₂}`, then there is a path of positive
rates from `o₁` to `o₂`, and along every such path, closed through the blocked state, the products
of the rates in the two directions differ. -/
theorem thm_2_9_1_equal_rates [Nonempty O] (X0 : ReversibleCTMC O C) (kon k : ℝ) (hkon : 0 < kon)
    (hk : 0 < k) :
    ((∃ p : O ⊕ (C ⊕ Unit) → ℝ, (∀ i, 0 < p i) ∧
      ∀ i j, p i * blockerQ X0.Q kon (fun _ => k) i j = p j * blockerQ X0.Q kon (fun _ => k) j i) ↔
      ∀ o o', X0.pi (Sum.inl o) = X0.pi (Sum.inl o')) ∧
    ∀ o1 o2, X0.pi (Sum.inl o1) ≠ X0.pi (Sum.inl o2) →
      (∃ (n : ℕ) (w : ℕ → O ⊕ C), w 0 = Sum.inl o1 ∧ w n = Sum.inl o2 ∧
        ∀ i < n, 0 < X0.Q (w i) (w (i + 1))) ∧
      ∀ (n : ℕ) (w : ℕ → O ⊕ C), w 0 = Sum.inl o1 → w n = Sum.inl o2 →
        (∀ i < n, 0 < X0.Q (w i) (w (i + 1))) →
        (∏ i ∈ Finset.range n, X0.Q (w i) (w (i + 1))) * kon * k ≠
          (∏ i ∈ Finset.range n, X0.Q (w (i + 1)) (w i)) * kon * k :=
  thm_2_9_1_equal_rates_proof X0 kon k hkon hk

/-! ## The level of the tests -/

/-- **Theorems 2.3(4) and 2.5(2), (3)**, the level. The estimates and their covariance matrices are
random. If the ellipsoid of radius `z` contains the true value with probability at least `1 − α`,
then each of three tests errs with probability at most `α`: `z_HH > z` and `z_PSD > z` for a
reversible chain, and a compression that is positive definite on the whole ellipsoid for a chain
with gateway rank `≤ k`. The bounds hold one by one, not for the three tests together. The true
covariance is `C_OO` or the jointly conditioned `C_OO^cond` with `r_gw`, or at step `h` `C_OO^DT` or
the box covariance `C_OO^box` with `r_gw^DT`. -/
theorem test_level [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) (Pr : Measure Ω)
    [IsProbabilityMeasure Pr] (α z : ℝ) :
    (∀ (d : ℕ) (I : Finset ℕ), (∀ i ∈ I, i ≤ d) → ∀ (Sig : Ω → Matrix I I ℝ) (mhat : Ω → I → ℝ)
      (h : ℝ) (n0 : ℕ), 0 < h → 1 ≤ n0 → (∀ ω, (Sig ω).PosDef) →
      MeasurableSet {ω | objHH I (Sig ω) (mhat ω) (X.mO h n0) ≤ z} →
      1 - α ≤ Pr.real {ω | objHH I (Sig ω) (mhat ω) (X.mO h n0) ≤ z} →
      Pr.real {ω | z < zHH d I (Sig ω) (mhat ω)} ≤ α) ∧
    ∀ (m r : ℕ) (Ctrue : Matrix (Fin m) (Fin m) ℝ),
      ((∃ V : Matrix (Fin m) O ℝ, Ctrue = X.covOO V ∧ r = X.gatewayRank) ∨
        (∃ (t0 : ℝ) (s : Fin m → ℝ), 0 ≤ t0 ∧ (∀ a, 0 ≤ s a) ∧
          Ctrue = X.covOOcond t0 (X.VOt t0 s) ∧ r = X.gatewayRank) ∨
        (∃ (h : ℝ) (V : Matrix (Fin m) O ℝ), 0 < h ∧ Ctrue = X.covOODT h V ∧
          r = X.gatewayRankDT h) ∨
        ∃ (h : ℝ) (n0 LO LC : ℕ) (w : Fin m → ℝ), 0 < h ∧ 1 ≤ n0 ∧ 1 ≤ LO ∧ 1 ≤ LC ∧
          (∀ a, 0 < w a ∧ w a ≤ 1) ∧ Ctrue = X.covBox h n0 LO LC w ∧ r = X.gatewayRankDT h) →
      ∀ (Sig : Ω → Matrix (SymIdx m) (SymIdx m) ℝ) (Chat : Ω → Matrix (Fin m) (Fin m) ℝ),
        (∀ ω, (Sig ω).PosDef) → (∀ ω, (Chat ω).IsSymm) →
        MeasurableSet {ω | Ctrue ∈ ellipsoidC (Sig ω) (Chat ω) z} →
        1 - α ≤ Pr.real {ω | Ctrue ∈ ellipsoidC (Sig ω) (Chat ω) z} →
        Pr.real {ω | z < zPSD (Sig ω) (Chat ω)} ≤ α ∧
        ∀ (k : ℕ) (U : Matrix (Fin m) (Fin k) ℝ), Uᵀ * U = 1 → r ≤ k →
          Pr.real {ω | ∀ Cm ∈ ellipsoidC (Sig ω) (Chat ω) z, (Uᵀ * Cm * U).PosDef} ≤ α :=
  test_level_proof X Pr α z

end ReversibleCTMC

end GatingSDP
