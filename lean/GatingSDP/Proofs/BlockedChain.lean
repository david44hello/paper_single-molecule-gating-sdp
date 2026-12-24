-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Defs.Formulas
public import GatingSDP.Proofs.Blocker
public import GatingSDP.Proofs.Transition
public import Mathlib.RingTheory.Polynomial.Bernstein
import all GatingSDP.Proofs.Blocker
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Matrix.Normed

/-!
# Exchanged classes, the check of a polynomial, and the blocked chain
-/

@[expose] public section

namespace GatingSDP

open Matrix MeasureTheory ProbabilityTheory Asymptotics Filter Topology

universe u

namespace BlockedChain

open scoped Matrix.Norms.Operator in
/-- Renaming the states of a square matrix along a bijection commutes with the exponential. -/
private theorem exp_submatrix {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (e : n ≃ m) (A : Matrix m m ℝ) :
    NormedSpace.exp (A.submatrix e e) = (NormedSpace.exp A).submatrix e e := by
  have hc : Continuous (Matrix.reindexAlgEquiv ℝ ℝ e.symm) :=
    continuous_id.matrix_submatrix e e
  exact (NormedSpace.map_exp (Matrix.reindexAlgEquiv ℝ ℝ e.symm) hc A).symm

/-- The transition matrix of the chain with exchanged classes is the one of the chain, with
exchanged names of the states. -/
private theorem swap_P {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C]
    (X : ReversibleCTMC O C) (h : ℝ) (i j : C ⊕ O) :
    X.swap.P h i j = X.P h i.swap j.swap :=
  congrFun (congrFun (exp_submatrix (Equiv.sumComm C O) (h • X.Q)) i) j

/-- Two states that are connected by a chain of steps are the ends of a path that is numbered by
the natural numbers. -/
private theorem exists_path {α : Type*} {r : α → α → Prop} {a b : α}
    (hab : Relation.ReflTransGen r a b) :
    ∃ (n : ℕ) (w : ℕ → α), w 0 = a ∧ w n = b ∧ ∀ i < n, r (w i) (w (i + 1)) := by
  induction hab using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, fun _ => b, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | @head x y hxy _ ih =>
    obtain ⟨n, w, hw0, hwn, hw⟩ := ih
    refine ⟨n + 1, fun i => Nat.casesOn i x w, rfl, hwn, fun i hi => ?_⟩
    cases i with
    | zero =>
      change r x (w 0)
      rwa [hw0]
    | succ i => exact hw i (Nat.lt_of_succ_lt_succ hi)

/-- Detailed balance along a path: the occupancy of the first state times the product of the
forward rates is the occupancy of the last state times the product of the backward rates. -/
private theorem path_products {O C : Type*} [Fintype O] [Fintype C]
    (X : ReversibleCTMC O C) (w : ℕ → O ⊕ C) (n : ℕ) :
    X.pi (w 0) * ∏ i ∈ Finset.range n, X.Q (w i) (w (i + 1)) =
      X.pi (w n) * ∏ i ∈ Finset.range n, X.Q (w (i + 1)) (w i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    linear_combination X.Q (w n) (w (n + 1)) * ih +
      (∏ i ∈ Finset.range n, X.Q (w (i + 1)) (w i)) * X.detailedBalance (w n) (w (n + 1))

end BlockedChain

namespace ReversibleCTMC

variable {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C]
variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Theorem 2.2**, closed dwells as events: if `ξ` is a stationary version of `X`, then `ξ` with
the two classes exchanged is one of `X.swap`, and its open runs are the closed runs of `ξ`. So all
laws of open dwells and open runs hold for closed ones. -/
theorem thm_2_2_closed_process_proof (X : ReversibleCTMC O C) {Pr : Measure Ω} {ξ : ℝ → Ω → O ⊕ C}
    (hξ : X.IsStationaryChain Pr ξ) :
    X.swap.IsStationaryChain Pr (fun t ω => (ξ t ω).swap) ∧
    ∀ (h : ℝ) (ω : Ω) (s : ℕ),
      (OpenEntry (frames (fun t ω => (ξ t ω).swap) h ω) s ↔ ClosedEntry (frames ξ h ω) s) ∧
      runO (frames (fun t ω => (ξ t ω).swap) h ω) s = runC (frames ξ h ω) s ∧
      runOC (frames (fun t ω => (ξ t ω).swap) h ω) s = runCO (frames ξ h ω) s := by
  have hsw : ∀ (x : O ⊕ C) (i : C ⊕ O), x.swap = i ↔ x = i.swap := fun x i =>
    ⟨fun hx => by rw [← hx, Sum.swap_swap], fun hx => by rw [hx, Sum.swap_swap]⟩
  refine ⟨⟨fun t ht i => ?_, fun ω t ht => ?_, fun n t i h0 hmono => ?_⟩, fun h ω s => ?_⟩
  · simpa only [hsw] using hξ.measurable t ht i.swap
  · filter_upwards [hξ.rightContinuous ω t ht] with r hr
    rw [hr]
  · simp only [hsw, BlockedChain.swap_P]
    exact hξ.law n t (fun k => (i k).swap) h0 hmono
  · have hO : ∀ s, openRun (frames (fun t ω => (ξ t ω).swap) h ω) s =
        closedRun (frames ξ h ω) s := fun s => by
      simp only [openRun, closedRun, frames, Sum.isRight_swap]
    have hC : ∀ s, closedRun (frames (fun t ω => (ξ t ω).swap) h ω) s =
        openRun (frames ξ h ω) s := fun s => by
      simp only [openRun, closedRun, frames, Sum.isLeft_swap]
    refine ⟨?_, hO _, ?_⟩
    · simp only [OpenEntry, ClosedEntry, frames, Sum.isRight_swap, Sum.isLeft_swap]
    · simp only [runOC, runCO, runO, runC, hO, hC]

end ReversibleCTMC

/-- **Theorem 2.2(3)**, the check of `P_y` without a grid: a real polynomial is nonnegative on
`[0, 1]` if and only if it is nonnegative at `0`, at `1` and at the roots of its derivative in
`(0, 1)`. Nonnegative coefficients in a Bernstein basis are sufficient. -/
theorem thm_2_2_3_check_proof (P : Polynomial ℝ) :
    ((∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ P.eval x) ↔
      0 ≤ P.eval 0 ∧ 0 ≤ P.eval 1 ∧
        ∀ r ∈ Set.Ioo (0 : ℝ) 1, P.derivative.eval r = 0 → 0 ≤ P.eval r) ∧
    ∀ (n : ℕ) (b : ℕ → ℝ), (∀ k, 0 ≤ b k) →
      P = ∑ k ∈ Finset.range (n + 1), Polynomial.C (b k) * bernsteinPolynomial ℝ n k →
        ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ P.eval x := by
  refine ⟨⟨fun hP => ⟨hP 0 (by simp), hP 1 (by simp), fun r hr _ =>
    hP r (Set.Ioo_subset_Icc_self hr)⟩, ?_⟩, ?_⟩
  · rintro ⟨h0, h1, hroot⟩ x hx
    -- the smallest value on `[0, 1]` is taken at an end or at a root of the derivative
    obtain ⟨r, hr, hmin⟩ := isCompact_Icc.exists_isMinOn
      (Set.nonempty_Icc.2 (zero_le_one (α := ℝ))) P.continuous.continuousOn
    refine le_trans ?_ (hmin hx)
    rcases hr.1.eq_or_lt with rfl | hr0
    · exact h0
    rcases hr.2.eq_or_lt with rfl | hr1
    · exact h1
    refine hroot r ⟨hr0, hr1⟩ ?_
    rw [← P.deriv]
    exact (hmin.isLocalMin (Icc_mem_nhds hr0 hr1)).deriv_eq_zero
  · rintro n b hb rfl x ⟨hx0, hx1⟩
    have hx1' : 0 ≤ 1 - x := sub_nonneg.2 hx1
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_nonneg fun k _ => ?_
    have hbk := hb k
    simp only [bernsteinPolynomial, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_natCast]
    positivity

namespace ReversibleCTMC

variable {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C]
variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Theorem 2.9**, the blocked chain: for every apo chain, `k_on > 0` and `c > 0` there is a
reversible chain with the generator of the reversible blocker, so the statements about it are about
something. Its occupancies are the apo ones divided by `1 + k_on/c`, and the blocked state has the
rest. -/
theorem thm_2_9_exists_proof [Nonempty O] (X0 : ReversibleCTMC O C) (kon c : ℝ) (hkon : 0 < kon)
    (hc : 0 < c) :
    ∃ XL : ReversibleCTMC O (C ⊕ Unit),
      XL.Q = blockerQ X0.Q kon (fun o => c * X0.pi (Sum.inl o)) ∧
      (∀ o, XL.pi (Sum.inl o) = X0.pi (Sum.inl o) / (1 + kon / c)) ∧
      (∀ c', XL.pi (Sum.inr (Sum.inl c')) = X0.pi (Sum.inr c') / (1 + kon / c)) ∧
      XL.pi (Sum.inr (Sum.inr ())) = kon / c / (1 + kon / c) :=
  ⟨Blocker.blockerCTMC X0 kon c hkon hc, rfl, fun _ => rfl, fun _ => rfl, rfl⟩

/-- **Theorem 2.9(1)**, equal unblocking rates `k > 0`: detailed balance holds if and only if all
open states have the same apo occupancy. If `π_{o₁} ≠ π_{o₂}`, then there is a path of positive
rates from `o₁` to `o₂`, and along every such path, closed through the blocked state, the products
of the rates in the two directions differ. -/
theorem thm_2_9_1_equal_rates_proof [Nonempty O] (X0 : ReversibleCTMC O C) (kon k : ℝ)
    (hkon : 0 < kon) (hk : 0 < k) :
    ((∃ p : O ⊕ (C ⊕ Unit) → ℝ, (∀ i, 0 < p i) ∧
      ∀ i j, p i * blockerQ X0.Q kon (fun _ => k) i j = p j * blockerQ X0.Q kon (fun _ => k) j i) ↔
      ∀ o o', X0.pi (Sum.inl o) = X0.pi (Sum.inl o')) ∧
    ∀ o1 o2, X0.pi (Sum.inl o1) ≠ X0.pi (Sum.inl o2) →
      (∃ (n : ℕ) (w : ℕ → O ⊕ C), w 0 = Sum.inl o1 ∧ w n = Sum.inl o2 ∧
        ∀ i < n, 0 < X0.Q (w i) (w (i + 1))) ∧
      ∀ (n : ℕ) (w : ℕ → O ⊕ C), w 0 = Sum.inl o1 → w n = Sum.inl o2 →
        (∀ i < n, 0 < X0.Q (w i) (w (i + 1))) →
        (∏ i ∈ Finset.range n, X0.Q (w i) (w (i + 1))) * kon * k ≠
          (∏ i ∈ Finset.range n, X0.Q (w (i + 1)) (w i)) * kon * k := by
  refine ⟨(X0.thm_2_9_1_proof kon hkon fun _ => k).trans ⟨?_, fun heq => ?_⟩, ?_⟩
  · rintro ⟨c, hc, hck⟩ o o'
    exact mul_left_cancel₀ hc.ne' ((hck o).symm.trans (hck o'))
  · have hpos := X0.pi_pos (Sum.inl (Classical.arbitrary O))
    refine ⟨k / X0.pi (Sum.inl (Classical.arbitrary O)), div_pos hk hpos, fun o => ?_⟩
    rw [heq o (Classical.arbitrary O), div_mul_cancel₀ _ hpos.ne']
  · intro o1 o2 hne
    refine ⟨BlockedChain.exists_path (X0.irreducible _ _), fun n w hw0 hwn hw hprod => hne ?_⟩
    have hfwd : 0 < ∏ i ∈ Finset.range n, X0.Q (w i) (w (i + 1)) :=
      Finset.prod_pos fun i hi => hw i (Finset.mem_range.1 hi)
    have hbal := BlockedChain.path_products X0 w n
    rw [← mul_right_cancel₀ hkon.ne' (mul_right_cancel₀ hk.ne' hprod), hw0, hwn] at hbal
    exact mul_right_cancel₀ hfwd.ne' hbal

end ReversibleCTMC

end GatingSDP
