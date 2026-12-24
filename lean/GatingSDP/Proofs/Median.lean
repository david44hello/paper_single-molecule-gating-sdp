-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Defs.Formulas
public import GatingSDP.Proofs.Blocker
public import GatingSDP.Proofs.Dwell
public import GatingSDP.Proofs.Mean
import all GatingSDP.Proofs.Blocker
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The median of the open dwell can increase under block
-/

@[expose] public section

namespace GatingSDP

open Matrix MeasureTheory ProbabilityTheory Asymptotics Filter Topology

universe u

namespace Median

section TwoStates

variable {C : Type*} [Fintype C]

/-- Two open states without a direct transition between them: the open block of the symmetrized
generator is diagonal, with minus the exit rates on the diagonal. -/
private theorem SOO_diag (X : ReversibleCTMC (Fin 2) C)
    (h01 : X.Q (Sum.inl 0) (Sum.inl 1) = 0) (r : Fin 2 → ℝ)
    (hr : ∀ o, ∑ c, X.Q (Sum.inl o) (Sum.inr c) = r o) :
    X.SOO = Matrix.diagonal (fun o => -r o) := by
  have h10 : X.Q (Sum.inl 1) (Sum.inl 0) = 0 := by
    have hdb := X.detailedBalance (Sum.inl 0) (Sum.inl 1)
    rw [h01, mul_zero] at hdb
    exact (mul_eq_zero.mp hdb.symm).resolve_left (X.pi_pos _).ne'
  have h00 : X.Q (Sum.inl 0) (Sum.inl 0) = -r 0 := by
    have hrow := X.rowSum_zero (Sum.inl 0)
    rw [Fintype.sum_sum_type, Fin.sum_univ_two, h01, hr 0] at hrow
    linarith
  have h11 : X.Q (Sum.inl 1) (Sum.inl 1) = -r 1 := by
    have hrow := X.rowSum_zero (Sum.inl 1)
    rw [Fintype.sum_sum_type, Fin.sum_univ_two, h10, hr 1] at hrow
    linarith
  have hentry (o o' : Fin 2) : X.SOO o o' =
      X.sqrtPi (Sum.inl o) * X.Q (Sum.inl o) (Sum.inl o') / X.sqrtPi (Sum.inl o') := rfl
  have hne (o : Fin 2) : X.sqrtPi (Sum.inl o) ≠ 0 := (X.sqrt_pos _).ne'
  ext o o'
  rw [hentry]
  fin_cases o <;> fin_cases o'
  · simp [h00, neg_div, mul_div_cancel_left₀ _ (hne 0)]
  · simp [h01]
  · simp [h10]
  · simp [h11, neg_div, mul_div_cancel_left₀ _ (hne 1)]

/-- The open-to-closed flux is the sum of occupancy times exit rate. -/
private theorem J_two (X : ReversibleCTMC (Fin 2) C) (r : Fin 2 → ℝ)
    (hr : ∀ o, ∑ c, X.Q (Sum.inl o) (Sum.inr c) = r o) :
    X.J = ∑ o, X.pi (Sum.inl o) * r o :=
  Finset.sum_congr rfl fun o _ => by rw [← Finset.mul_sum, hr o]

/-- The open-dwell density of two uncoupled open states is a mixture of two exponentials with the
exit rates as decay rates. -/
private theorem fO_two (X : ReversibleCTMC (Fin 2) C)
    (h01 : X.Q (Sum.inl 0) (Sum.inl 1) = 0) (r : Fin 2 → ℝ)
    (hr : ∀ o, ∑ c, X.Q (Sum.inl o) (Sum.inr c) = r o) (t : ℝ) :
    X.fO t = X.J⁻¹ * ∑ o, X.pi (Sum.inl o) * r o ^ 2 * Real.exp (-r o * t) := by
  have hS := SOO_diag X h01 r hr
  have hu (o : Fin 2) : X.uO o = r o * X.sqrtPi (Sum.inl o) := by
    rw [X.uO_eq, hS, Pi.neg_apply, mulVec_diagonal, neg_mul, neg_neg]
    rfl
  have he : NormedSpace.exp (t • X.SOO) = Matrix.diagonal (fun o => Real.exp (-r o * t)) := by
    rw [hS, ← diagonal_smul, Matrix.exp_diagonal]
    congr 1
    ext o
    rw [Pi.coe_exp, ← Real.exp_eq_exp_ℝ, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [ReversibleCTMC.fO, he, dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [mulVec_diagonal, hu, ← X.sqrt_sq (Sum.inl o)]
  ring

/-- The open survival function of two uncoupled open states, with the conditional occupancies `p`
and the exit rates `r`. -/
private theorem survO_two [Nonempty C] (X : ReversibleCTMC (Fin 2) C)
    (h01 : X.Q (Sum.inl 0) (Sum.inl 1) = 0) (r p : Fin 2 → ℝ)
    (hr : ∀ o, ∑ c, X.Q (Sum.inl o) (Sum.inr c) = r o) (hpos : ∀ o, 0 < r o)
    (hp : ∀ o, X.pi (Sum.inl o) / X.piOtot = p o) (t : ℝ) :
    X.survO t = (p 0 * r 0 * Real.exp (-r 0 * t) + p 1 * r 1 * Real.exp (-r 1 * t)) /
      (p 0 * r 0 + p 1 * r 1) := by
  have hP : 0 < X.piOtot := Finset.sum_pos (fun o _ => X.pi_pos _) Finset.univ_nonempty
  have hpi (o : Fin 2) : X.pi (Sum.inl o) = X.piOtot * p o := by
    rw [← hp o, mul_div_cancel₀ _ hP.ne']
  have hi (o : Fin 2) : IntegrableOn
      (fun s => X.pi (Sum.inl o) * r o ^ 2 * Real.exp (-r o * s)) (Set.Ioi t) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (hpos o)) t).const_mul _
  have hv (o : Fin 2) : (∫ s in Set.Ioi t, X.pi (Sum.inl o) * r o ^ 2 * Real.exp (-r o * s)) =
      X.piOtot * (p o * r o * Real.exp (-r o * t)) := by
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr (hpos o)), neg_div_neg_eq, hpi]
    have hne := (hpos o).ne'
    field_simp
  have hJ : X.J = X.piOtot * (p 0 * r 0 + p 1 * r 1) := by
    rw [J_two X r hr, Fin.sum_univ_two, hpi, hpi]
    ring
  rw [ReversibleCTMC.survO, integral_Ici_eq_integral_Ioi]
  simp_rw [fO_two X h01 r hr]
  rw [integral_const_mul, integral_finsetSum _ fun o _ => hi o, Fin.sum_univ_two, hv, hv, hJ,
    ← mul_add, ← div_eq_inv_mul, mul_div_mul_left _ _ hP.ne']

/-- The mean open dwell of two open states is the inverse of the mean exit rate. -/
private theorem meanO_two [Nonempty C] (X : ReversibleCTMC (Fin 2) C) (r p : Fin 2 → ℝ)
    (hr : ∀ o, ∑ c, X.Q (Sum.inl o) (Sum.inr c) = r o)
    (hp : ∀ o, X.pi (Sum.inl o) / X.piOtot = p o) :
    X.meanO = 1 / (p 0 * r 0 + p 1 * r 1) := by
  have hP : 0 < X.piOtot := Finset.sum_pos (fun o _ => X.pi_pos _) Finset.univ_nonempty
  have hpi (o : Fin 2) : X.pi (Sum.inl o) = X.piOtot * p o := by
    rw [← hp o, mul_div_cancel₀ _ hP.ne']
  have hJ : X.J = X.piOtot * (p 0 * r 0 + p 1 * r 1) := by
    rw [J_two X r hr, Fin.sum_univ_two, hpi, hpi]
    ring
  rw [X.thm_2_9_2_mean_proof, hJ, ← div_div, div_self hP.ne']

/-- The spectrum of the open block of two uncoupled open states: minus the two exit rates. -/
private theorem spectrum_two (X : ReversibleCTMC (Fin 2) C)
    (h01 : X.Q (Sum.inl 0) (Sum.inl 1) = 0) (r : Fin 2 → ℝ)
    (hr : ∀ o, ∑ c, X.Q (Sum.inl o) (Sum.inr c) = r o) (μ : ℝ) :
    μ ∈ spectrum ℝ X.SOO ↔ μ = -r 0 ∨ μ = -r 1 := by
  rw [SOO_diag X h01 r hr, spectrum_diagonal, Set.mem_range, Fin.exists_fin_two, eq_comm,
    @eq_comm ℝ (-r 1)]

end TwoStates

/-- A mixture of two decaying exponentials that is above `1/2` at `a` and below `1/2` at `b` takes
the value `1/2` exactly once, and this happens between `a` and `b`. -/
private theorem unique_median (f : ℝ → ℝ) (w0 w1 r0 r1 : ℝ) (hw0 : 0 < w0) (hw1 : 0 < w1)
    (hr0 : 0 < r0) (hr1 : 0 < r1)
    (hf : ∀ t, f t = w0 * Real.exp (-r0 * t) + w1 * Real.exp (-r1 * t))
    (a b : ℝ) (hab : a ≤ b) (ha : 1 / 2 < f a) (hb : f b < 1 / 2) :
    ∃ m, a < m ∧ m < b ∧ ∀ t, f t = 1 / 2 ↔ t = m := by
  have hanti : StrictAnti f := by
    intro s t hst
    rw [hf, hf]
    have h0 : Real.exp (-r0 * t) < Real.exp (-r0 * s) := Real.exp_lt_exp.mpr (by nlinarith)
    have h1 : Real.exp (-r1 * t) < Real.exp (-r1 * s) := Real.exp_lt_exp.mpr (by nlinarith)
    exact add_lt_add (mul_lt_mul_of_pos_left h0 hw0) (mul_lt_mul_of_pos_left h1 hw1)
  have hcont : Continuous f := by
    rw [funext hf]
    fun_prop
  obtain ⟨m, -, hm⟩ := intermediate_value_Icc' hab hcont.continuousOn ⟨hb.le, ha.le⟩
  refine ⟨m, hanti.lt_iff_gt.mp (hm ▸ ha), hanti.lt_iff_gt.mp (hm ▸ hb), fun t => ?_⟩
  rw [← hm]
  exact hanti.injective.eq_iff

/-! ## Numerical bounds -/

/-- The unblocked survival function is above `1/2` at `0.007025`. -/
private theorem apo_lower : (1 : ℝ) / 2 < (99 / 100 * (1 / 100) * Real.exp (-(1 / 100) * 0.007025) +
    1 / 100 * 100 * Real.exp (-100 * 0.007025)) / (99 / 100 * (1 / 100) + 1 / 100 * 100) := by
  have h0 := Real.add_one_le_exp (-(1 / 100) * 0.007025 : ℝ)
  have h1 := (abs_le.mp (Real.exp_bound (x := -100 * 0.007025)
    (by rw [abs_le]; constructor <;> norm_num) (n := 8) (by norm_num))).1
  rw [show |(-100 * 0.007025 : ℝ)| = 0.7025 by rw [abs_of_neg] <;> norm_num] at h1
  norm_num [Finset.sum_range_succ, Nat.factorial] at h0 h1 ⊢
  linarith

/-- The unblocked survival function is below `1/2` at `0.007035`. -/
private theorem apo_upper : (99 / 100 * (1 / 100) * Real.exp (-(1 / 100) * 0.007035) +
    1 / 100 * 100 * Real.exp (-100 * 0.007035)) / (99 / 100 * (1 / 100) + 1 / 100 * 100) <
      (1 : ℝ) / 2 := by
  have h0 : Real.exp (-(1407 / 20000000) : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have h1 := (abs_le.mp (Real.exp_bound (x := -100 * 0.007035)
    (by rw [abs_le]; constructor <;> norm_num) (n := 8) (by norm_num))).2
  rw [show |(-100 * 0.007035 : ℝ)| = 0.7035 by rw [abs_of_neg] <;> norm_num] at h1
  norm_num [Finset.sum_range_succ, Nat.factorial] at h1 ⊢
  linarith

/-- The blocked survival function is above `1/2` at `0.138965`. -/
private theorem block_lower : (1 : ℝ) / 2 <
    (99 / 100 * (1 / 100 + 2) * Real.exp (-(1 / 100 + 2) * 0.138965) +
      1 / 100 * (100 + 2) * Real.exp (-(100 + 2) * 0.138965)) /
      (99 / 100 * (1 / 100 + 2) + 1 / 100 * (100 + 2)) := by
  have h0 := Real.exp_pos (-(100 + 2) * 0.138965 : ℝ)
  have h1 := (abs_le.mp (Real.exp_bound (x := -(1 / 100 + 2) * 0.138965)
    (by rw [abs_le]; constructor <;> norm_num) (n := 8) (by norm_num))).1
  rw [show |(-(1 / 100 + 2) * 0.138965 : ℝ)| = 0.27931965 by
    rw [abs_of_neg] <;> norm_num] at h1
  norm_num [Finset.sum_range_succ, Nat.factorial] at h0 h1 ⊢
  linarith

/-- The blocked survival function is below `1/2` at `0.138975`. -/
private theorem block_upper :
    (99 / 100 * (1 / 100 + 2) * Real.exp (-(1 / 100 + 2) * 0.138975) +
      1 / 100 * (100 + 2) * Real.exp (-(100 + 2) * 0.138975)) /
      (99 / 100 * (1 / 100 + 2) + 1 / 100 * (100 + 2)) < (1 : ℝ) / 2 := by
  have h0 : Real.exp (-(100 + 2) * 0.138975 : ℝ) ≤ 0.000001 := by
    have hs : Real.exp (-14 : ℝ) = Real.exp (-1) ^ 14 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have hle : Real.exp (-(100 + 2) * 0.138975 : ℝ) ≤ Real.exp (-14) :=
      Real.exp_le_exp.mpr (by norm_num)
    have hone : Real.exp (-1 : ℝ) ≤ 0.368 := by
      have := Real.exp_neg_one_lt_d9
      norm_num at this ⊢
      linarith
    refine hle.trans (hs.le.trans ((pow_le_pow_left₀ (Real.exp_pos _).le hone 14).trans ?_))
    norm_num
  have h1 := (abs_le.mp (Real.exp_bound (x := -(1 / 100 + 2) * 0.138975)
    (by rw [abs_le]; constructor <;> norm_num) (n := 8) (by norm_num))).2
  rw [show |(-(1 / 100 + 2) * 0.138975 : ℝ)| = 0.27933975 by
    rw [abs_of_neg] <;> norm_num] at h1
  norm_num [Finset.sum_range_succ, Nat.factorial] at h0 h1 ⊢
  linarith

/-! ## The example chain -/

/-- Generator of the example: open states `0, 1` with exit rates `1/100` and `100`, one closed
state. -/
noncomputable def exQ : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks !![-(1 / 100), 0; 0, -100] !![1 / 100; 100] !![99 / 10000, 1]
    !![-(10099 / 10000)]

/-- Stationary occupancies of the example. -/
noncomputable def exPi : Fin 2 ⊕ Fin 1 → ℝ := Sum.elim ![99 / 200, 1 / 200] ![1 / 2]

/-- The example as a reversible chain. -/
noncomputable def exX0 : ReversibleCTMC (Fin 2) (Fin 1) where
  Q := exQ
  pi := exPi
  offDiag_nonneg := by
    intro i j hij
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | norm_num [exQ]
  rowSum_zero := by
    intro i
    rcases i with i | i <;> fin_cases i <;>
      norm_num [exQ, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one]
  pi_pos := by
    intro i
    rcases i with i | i <;> fin_cases i <;> norm_num [exPi]
  pi_sum_one := by
    norm_num [exPi, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one]
  detailedBalance := by
    intro i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      norm_num [exQ, exPi]
  irreducible := by
    have hub : ∀ i : Fin 2 ⊕ Fin 1,
        Relation.ReflTransGen (fun a b => 0 < exQ a b) i (Sum.inr 0) ∧
        Relation.ReflTransGen (fun a b => 0 < exQ a b) (Sum.inr 0) i := by
      intro i
      rcases i with i | i <;> fin_cases i
      · exact ⟨.single (by norm_num [exQ]), .single (by norm_num [exQ])⟩
      · exact ⟨.single (by norm_num [exQ]), .single (by norm_num [exQ])⟩
      · exact ⟨.refl, .refl⟩
    intro i j
    exact (hub i).1.trans (hub j).2

end Median

namespace ReversibleCTMC

variable {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C]
variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Remark 2.10.** Two open states without a direct transition between them, with conditional apo
occupancies `(0.99, 0.01)` and exit rates `(0.01, 100)`, and the reversible blocker with
`k_on[L] = 2`. Each open dwell has exactly one median; it rises from `0.00703` to `0.13897`, while
both decay rates increase by `2` and the mean falls from `0.9902` to `0.3322`. -/
theorem rem_2_10_proof {C : Type*} [Fintype C] [DecidableEq C] (X0 : ReversibleCTMC (Fin 2) C)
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
    |X0.meanO - 0.9902| ≤ 0.00005 ∧ |XL.meanO - 0.3322| ≤ 0.00005 ∧ XL.meanO < X0.meanO := by
  have hC : Nonempty C := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hr0
    norm_num at hr0
  obtain ⟨ρ, hρ, -, hpi⟩ := Blocker.blocker_pi X0 2 c hc XL hQ
  have hPL := Blocker.piOtot_blocker X0 2 c XL ρ hpi
  -- the data of the two chains: exit rates and conditional occupancies
  let p : Fin 2 → ℝ := ![99 / 100, 1 / 100]
  let r : Fin 2 → ℝ := ![1 / 100, 100]
  let rL : Fin 2 → ℝ := ![1 / 100 + 2, 100 + 2]
  have hr : ∀ o, ∑ c, X0.Q (Sum.inl o) (Sum.inr c) = r o := Fin.forall_fin_two.mpr ⟨hr0, hr1⟩
  have hp : ∀ o, X0.pi (Sum.inl o) / X0.piOtot = p o := Fin.forall_fin_two.mpr ⟨hp0, hp1⟩
  have hrL : ∀ o, ∑ c, XL.Q (Sum.inl o) (Sum.inr c) = rL o := by
    have hstep (o : Fin 2) : ∑ c, XL.Q (Sum.inl o) (Sum.inr c) = r o + 2 := by
      rw [hQ, Fintype.sum_sum_type, ← hr o]
      simp [blockerQ]
    exact Fin.forall_fin_two.mpr ⟨hstep 0, hstep 1⟩
  have hpL (o : Fin 2) : XL.pi (Sum.inl o) / XL.piOtot = p o := by
    rw [hPL, hpi, ← hp o]
    exact mul_div_mul_left _ _ hρ.ne'
  have h01L : XL.Q (Sum.inl 0) (Sum.inl 1) = 0 := by
    rw [hQ]
    simp [blockerQ, h01]
  have hpos : ∀ o, 0 < r o := Fin.forall_fin_two.mpr ⟨by norm_num [r], by norm_num [r]⟩
  have hposL : ∀ o, 0 < rL o := Fin.forall_fin_two.mpr ⟨by norm_num [rL], by norm_num [rL]⟩
  have hs0 (t : ℝ) : X0.survO t = (99 / 100 * (1 / 100) * Real.exp (-(1 / 100) * t) +
      1 / 100 * 100 * Real.exp (-100 * t)) / (99 / 100 * (1 / 100) + 1 / 100 * 100) :=
    Median.survO_two X0 h01 r p hr hpos hp t
  have hsL (t : ℝ) : XL.survO t = (99 / 100 * (1 / 100 + 2) * Real.exp (-(1 / 100 + 2) * t) +
      1 / 100 * (100 + 2) * Real.exp (-(100 + 2) * t)) /
      (99 / 100 * (1 / 100 + 2) + 1 / 100 * (100 + 2)) :=
    Median.survO_two XL h01L rL p hrL hposL hpL t
  have hm0 : X0.meanO = 10000 / 10099 := by
    have h : X0.meanO = 1 / (99 / 100 * (1 / 100) + 1 / 100 * 100) :=
      Median.meanO_two X0 r p hr hp
    rw [h]
    norm_num
  have hmL : XL.meanO = 10000 / 30099 := by
    have h : XL.meanO = 1 / (99 / 100 * (1 / 100 + 2) + 1 / 100 * (100 + 2)) :=
      Median.meanO_two XL rL p hrL hpL
    rw [h]
    norm_num
  obtain ⟨t0, ha0, hb0, ht0⟩ := Median.unique_median X0.survO
    (99 / 100 * (1 / 100) / (99 / 100 * (1 / 100) + 1 / 100 * 100))
    (1 / 100 * 100 / (99 / 100 * (1 / 100) + 1 / 100 * 100)) (1 / 100) 100
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun t => by rw [hs0]; ring)
    0.007025 0.007035 (by norm_num) (by rw [hs0]; exact Median.apo_lower)
    (by rw [hs0]; exact Median.apo_upper)
  obtain ⟨tL, haL, hbL, htL⟩ := Median.unique_median XL.survO
    (99 / 100 * (1 / 100 + 2) / (99 / 100 * (1 / 100 + 2) + 1 / 100 * (100 + 2)))
    (1 / 100 * (100 + 2) / (99 / 100 * (1 / 100 + 2) + 1 / 100 * (100 + 2))) (1 / 100 + 2)
    (100 + 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun t => by rw [hsL]; ring)
    0.138965 0.138975 (by norm_num) (by rw [hsL]; exact Median.block_lower)
    (by rw [hsL]; exact Median.block_upper)
  norm_num at ha0 hb0 haL hbL
  refine ⟨⟨t0, tL, fun t _ => ht0 t, fun t _ => htL t, ?_, ?_, ?_⟩,
    Median.spectrum_two X0 h01 r hr, Median.spectrum_two XL h01L rL hrL, hm0, hmL, ?_, ?_, ?_⟩
  · rw [abs_le]
    norm_num
    constructor <;> linarith
  · rw [abs_le]
    norm_num
    constructor <;> linarith
  · linarith
  · rw [hm0, abs_le]
    norm_num
  · rw [hmL, abs_le]
    norm_num
  · rw [hm0, hmL]
    norm_num

/-- **Remark 2.10**, the example exists: a chain with these data and its reversible blocker. -/
theorem rem_2_10_exists_proof :
    ∃ (X0 : ReversibleCTMC (Fin 2) (Fin 1)) (c : ℝ) (XL : ReversibleCTMC (Fin 2) (Fin 1 ⊕ Unit)),
      X0.Q (Sum.inl 0) (Sum.inl 1) = 0 ∧ ∑ c, X0.Q (Sum.inl 0) (Sum.inr c) = 1 / 100 ∧
      ∑ c, X0.Q (Sum.inl 1) (Sum.inr c) = 100 ∧ X0.pi (Sum.inl 0) / X0.piOtot = 99 / 100 ∧
      X0.pi (Sum.inl 1) / X0.piOtot = 1 / 100 ∧ 0 < c ∧
      XL.Q = blockerQ X0.Q 2 (fun o => c * X0.pi (Sum.inl o)) := by
  have hP : Median.exX0.piOtot = 1 / 2 := by
    norm_num [piOtot, Median.exX0, Median.exPi, Fin.sum_univ_two]
  refine ⟨Median.exX0, 1, Blocker.blockerCTMC Median.exX0 2 1 two_pos one_pos,
    ?_, ?_, ?_, ?_, ?_, one_pos, rfl⟩
  · simp [Median.exX0, Median.exQ]
  · simp [Median.exX0, Median.exQ]
  · simp [Median.exX0, Median.exQ]
  · rw [hP]
    norm_num [Median.exX0, Median.exPi]
  · rw [hP]
    norm_num [Median.exX0, Median.exPi]

end ReversibleCTMC

end GatingSDP
