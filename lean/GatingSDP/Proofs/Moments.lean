-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.ByContra
public import Mathlib.Algebra.BigOperators.Field

/-! # Truncation and finite-interval moment constraints -/

open Matrix
namespace GatingSDP
noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Conditioning on survival changes only the weights. -/
public theorem survival_tilt (w r : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    (hr : ∀ i, 0 < r i) (k : ℕ) :
    0 < ∑ i, w i * r i ^ k ∧
    ∃ w' : ι → ℝ, (∀ i, 0 ≤ w' i) ∧ ∑ i, w' i = 1 ∧
      ∀ j : ℕ, (∑ i, w i * (1 - r i) * r i ^ (k + j)) / (∑ i, w i * r i ^ k) =
        ∑ i, w' i * (1 - r i) * r i ^ j := by
  have he : ∃ i, 0 < w i := by
    by_contra! h
    have hz := Finset.sum_nonpos (s := Finset.univ) fun i _ => h i
    exact one_pos.not_ge (hn ▸ hz)
  have hp (i : ι) := pow_pos (hr i) k
  have hpos : 0 < ∑ i, w i * r i ^ k := by
    obtain ⟨i, hi⟩ := he
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hw j) (hp j).le)
      ⟨i, Finset.mem_univ i, mul_pos hi (hp i)⟩
  refine ⟨hpos, fun i => w i * r i ^ k / (∑ j, w j * r j ^ k), ?_, ?_, ?_⟩
  · exact fun i => div_nonneg (mul_nonneg (hw i) (hp i).le) hpos.le
  · rw [← Finset.sum_div, div_self hpos.ne']
  · intro j
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_add]
    ring

public theorem hankel_psd (w r : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (d : ℕ) :
    (Matrix.of fun i j : Fin d => ∑ a, w a * r a ^ (i.val + j.val)).PosSemidef := by
  let v (a : ι) : Fin d → ℝ := fun i => r a ^ i.val
  have he :
      (Matrix.of fun i j : Fin d => ∑ a, w a * r a ^ (i.val + j.val)) =
      ∑ a, w a • vecMulVec (v a) (star (v a)) := by
    ext i j
    rw [Matrix.of_apply, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro a _
    simp [v, pow_add, vecMulVec_apply]
  rw [he]
  exact posSemidef_sum _ fun a _ => (posSemidef_vecMulVec_self_star _).smul (hw a)

public theorem moment_constraints (w r : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) (s : ℕ → ℝ) (hs : ∀ k, s k = ∑ i, w i * r i ^ k)
    (d k : ℕ) :
    (Matrix.of fun i j : Fin d => s (i.val + j.val + k)).PosSemidef ∧
    (Matrix.of fun i j : Fin d => s (i.val + j.val + k) -
      s (i.val + j.val + k + 1)).PosSemidef := by
  have ht (i : ι) := mul_nonneg (hw i) (pow_nonneg (hr i).1 k)
  constructor
  · have he (l : ℕ) : s (l + k) = ∑ i, (w i * r i ^ k) * r i ^ l := by
      rw [hs]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_add]
      ring
    simp_rw [he]
    exact hankel_psd _ _ ht d
  · have he (l : ℕ) : s (l + k) - s (l + k + 1) =
        ∑ i, (w i * r i ^ k * (1 - r i)) * r i ^ l := by
      rw [hs, hs, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ, pow_add]
      ring
    simp_rw [he]
    exact hankel_psd _ _ (fun i => mul_nonneg (ht i) (sub_nonneg.mpr (hr i).2)) d

end
end GatingSDP
