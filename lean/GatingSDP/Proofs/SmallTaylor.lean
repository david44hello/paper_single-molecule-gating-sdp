-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Proofs.Discrete
public import GatingSDP.Proofs.Laplace
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.UniformSpace.Matrix
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Module

/-! # Cubic remainder of the sampled semigroup at time zero -/

open Matrix Filter Topology NormedSpace Asymptotics
namespace GatingSDP.SmallStep
noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.Operator

/-- A continuous extension of the rescaled third-order error. -/
public theorem exp_expansion (A : Matrix n n ℝ) :
    ∃ R : ℝ → Matrix n n ℝ, ContinuousAt R 0 ∧ ∀ h : ℝ,
      exp (h • A) = 1 + h • (A + h • ((2 : ℝ)⁻¹ • (A * A)) + h ^ 2 • R h) := by
  let B (k : ℕ) := (↑k.factorial : ℝ)⁻¹ • A ^ k
  let R (h : ℝ) := ∑' k : ℕ, h ^ k • B (k + 3)
  refine ⟨R, ?_, ?_⟩
  · have hs : Summable fun k => ‖B (k + 3)‖ :=
      (summable_nat_add_iff 3).2 (norm_expSeries_summable' (𝕂 := ℝ) A)
    refine tendsto_tsum_of_dominated_convergence
      (f := fun h : ℝ => fun k : ℕ => h ^ k • B (k + 3)) hs ?_ ?_
    · intro k
      exact (continuousAt_id.pow k).smul continuousAt_const
    · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with h hh k
      rw [Metric.mem_ball, dist_zero_right] at hh
      rw [norm_smul, norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hh.le)
  intro h
  let f (k : ℕ) := h ^ k • B k
  have hf (k : ℕ) : (↑k.factorial : ℝ)⁻¹ • (h • A) ^ k = f k := by
    rw [smul_pow, smul_comm]
  have hs : Summable f := by
    simpa only [hf] using! expSeries_summable' (𝕂 := ℝ) (h • A)
  have he : exp (h • A) = ∑' k, f k := by
    rw [exp_eq_tsum ℝ]
    exact tsum_congr hf
  have hr : (∑' k, f (k + 3)) = h ^ 3 • R h := by
    dsimp only [R]
    rw [← tsum_const_smul'']
    apply tsum_congr
    intro k
    dsimp only [f]
    rw [pow_add, mul_comm, smul_smul (h^3) (h^k)]
  rw [he, ← hs.sum_add_tsum_nat_add 3, hr]
  norm_num [Finset.sum_range_succ, f, B, Nat.factorial, pow_two]
  module

end
end GatingSDP.SmallStep
