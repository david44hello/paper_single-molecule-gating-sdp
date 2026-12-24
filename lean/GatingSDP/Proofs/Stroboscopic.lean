-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Proofs.Spectral
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Tactic.Linarith

/-! # Exponentiation and strict contraction on a principal block -/

open Matrix Unitary
namespace GatingSDP
noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

public theorem exp_in_basis (U : unitary (Matrix n n ℝ)) (A : Matrix n n ℝ)
    (r : n → ℝ) (hA : A = conjStarAlgAut ℝ _ U (diagonal r)) (t : ℝ) :
    NormedSpace.exp (t • A) = conjStarAlgAut ℝ _ U
      (diagonal (fun i => Real.exp (t * r i))) := by
  have invU : U.val⁻¹ = star U.val := Matrix.inv_eq_left_inv (coe_star_mul_self U)
  have he : NormedSpace.exp (t • r) = fun i => Real.exp (t * r i) := by
    funext i
    rw [Pi.coe_exp, Pi.smul_apply, smul_eq_mul, Real.exp_eq_exp_ℝ]
  rw [hA, ← map_smul, ← diagonal_smul, conjStarAlgAut_apply, ← invU,
    Matrix.exp_conj _ _ (show IsUnit U.val from Unitary.isUnit_coe), Matrix.exp_diagonal, he,
    conjStarAlgAut_apply, invU]

/-- A common strictly positive lower slope on any bounded spectral interval. -/
public theorem exp_slope (r R t : ℝ) (hr : 0 ≤ r) (hrR : r ≤ R) (ht : 0 < t) :
    0 ≤ 1 - Real.exp (-t * r) - t / Real.exp (t * R) * r := by
  have hp := Real.exp_pos (t * r)
  have hmon : Real.exp (t * r) ≤ Real.exp (t * R) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrR ht.le)
  rw [neg_mul, Real.exp_neg, sub_nonneg, div_mul_eq_mul_div]
  apply (div_le_div_of_nonneg_left (mul_nonneg ht.le hr) hp hmon).trans
  rw [div_le_iff₀ hp, sub_mul, one_mul, inv_mul_cancel₀ hp.ne']
  linarith [Real.add_one_le_exp (t * r)]

/-- For a symmetric nonnegative matrix A, the defect of exp(-t A) dominates
a strictly positive multiple of A, including when A has a kernel. -/
public theorem exp_spectral_gap (A : Matrix n n ℝ) (hA : A.PosSemidef)
    (t : ℝ) (ht : 0 < t) :
    (NormedSpace.exp ((-t) • A)).PosDef ∧
    ∃ c : ℝ, 0 < c ∧ (1 - NormedSpace.exp ((-t) • A) - c • A).PosSemidef := by
  let U := hA.1.eigenvectorUnitary
  let r := hA.1.eigenvalues
  have hr : ∀ i, 0 ≤ r i := hA.eigenvalues_nonneg
  have hd : A = conjStarAlgAut ℝ _ U (diagonal r) := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using hA.1.spectral_theorem
  rw [exp_in_basis U A r hd]
  constructor
  · rw [conjStarAlgAut_apply, (show IsUnit U.val from Unitary.isUnit_coe).posDef_star_right_conjugate_iff]
    exact PosDef.diagonal fun _ => Real.exp_pos _
  · let R := ∑ i, r i
    let c := t / Real.exp (t * R)
    refine ⟨c, div_pos ht (Real.exp_pos _), ?_⟩
    rw [hd, ← map_smul, ← map_one (conjStarAlgAut ℝ _ U), ← map_sub, ← map_sub,
      conjStarAlgAut_apply, (show IsUnit U.val from Unitary.isUnit_coe).posSemidef_star_right_conjugate_iff,
      ← diagonal_one, ← diagonal_smul, diagonal_sub, diagonal_sub]
    exact PosSemidef.diagonal fun i =>
      exp_slope (r i) R t (hr i) (Finset.single_le_sum (fun j _ => hr j)
        (Finset.mem_univ i)) ht

public theorem sampled_block {m : Type*} [DecidableEq m]
    (A : Matrix n n ℝ) (hA : A.PosSemidef) (e : m → n) (he : Function.Injective e)
    (hblock : (A.submatrix e e).PosDef) (t : ℝ) (ht : 0 < t) :
    ((NormedSpace.exp ((-t) • A)).submatrix e e).PosDef ∧
    (1 - (NormedSpace.exp ((-t) • A)).submatrix e e).PosDef := by
  obtain ⟨hpos, c, hc, hbound⟩ := exp_spectral_gap A hA t ht
  refine ⟨hpos.submatrix he, ?_⟩
  have hs := hbound.submatrix e
  change ((1 : Matrix n n ℝ).submatrix e e -
    (NormedSpace.exp ((-t) • A)).submatrix e e - c • A.submatrix e e).PosSemidef at hs
  rw [submatrix_one e he] at hs
  have hadd := PosDef.posSemidef_add hs (hblock.smul hc)
  rwa [sub_add_cancel] at hadd

end
end GatingSDP
