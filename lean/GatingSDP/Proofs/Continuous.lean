-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Proofs.Stroboscopic
public import Mathlib.Tactic.FieldSimp

/-! # Killed semigroups, exponential dwell mixtures, and left truncation -/

open Matrix Unitary
namespace GatingSDP
noncomputable section

variable {n : Type*} [Fintype n]

/-- The killed generator is -A. The positive decay rates and normalized
weights are obtained from A and the boundary flux vector u = A a. -/
public theorem continuous_mixture [DecidableEq n] (A : Matrix n n ℝ) (a u : n → ℝ) (J : ℝ)
    (hA : A.PosDef) (hu : A *ᵥ a = u) (hflux : a ⬝ᵥ u = J) (hJ : 0 < J) :
    ∃ r w : n → ℝ, (∀ i, 0 < r i) ∧ (∀ i, r i ∈ spectrum ℝ A) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∀ t : ℝ, (u ⬝ᵥ (NormedSpace.exp ((-t) • A) *ᵥ u)) / J =
        ∑ i, w i * r i * Real.exp (-(r i * t)) := by
  let U := hA.1.eigenvectorUnitary
  let r := hA.1.eigenvalues
  have hr : ∀ i, 0 < r i := hA.eigenvalues_pos
  have hd : A = conjStarAlgAut ℝ _ U (diagonal r) := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using hA.1.spectral_theorem
  have hU : U.valᵀ * U.val = 1 := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      coe_star_mul_self U
  have hu' (i : n) : (U.valᵀ *ᵥ u) i = r i * (U.valᵀ *ᵥ a) i := by
    rw [← hu, hd, conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, mulVec_mulVec, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hU, Matrix.one_mul, ← mulVec_mulVec, mulVec_diagonal]
  refine ⟨r, fun i => (U.valᵀ *ᵥ a) i ^ 2 * r i / J, hr, hA.1.eigenvalues_mem_spectrum_real, ?_, ?_, ?_⟩
  · exact fun i => div_nonneg (mul_nonneg (sq_nonneg _) (hr i).le) hJ.le
  · rw [← Finset.sum_div, div_eq_one_iff_eq hJ.ne', ← hflux]
    have hp : (U.valᵀ *ᵥ a) ⬝ᵥ (U.valᵀ *ᵥ u) = a ⬝ᵥ u := by
      rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mul_eq_one_comm.mp hU, one_mulVec]
    rw [← hp, dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    rw [hu']
    ring
  · intro t
    rw [exp_in_basis U A r hd, conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec, ← mulVec_transpose, dotProduct, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [mulVec_diagonal, hu', neg_mul, mul_comm t]
    ring

end
end GatingSDP
