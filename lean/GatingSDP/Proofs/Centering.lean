-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # Centering a transition matrix

The rank loss is exactly one before testing against probes. The same argument
works for a rectangular transition block and for a projected Gram factor.
-/

open Matrix
namespace GatingSDP
noncomputable section

variable {m n p q : Type*} [Fintype n] [Fintype p] [Fintype q]

public theorem rank_sum_bound (A B : Matrix m n ℝ) :
    (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [mulVecLin_add]
  refine (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans ?_
  exact (Nat.le_add_right _ _).trans
    (Submodule.finrank_sup_add_finrank_inf_eq A.mulVecLin.range B.mulVecLin.range).le

public theorem matrix_zero_of_rank_zero (A : Matrix m n ℝ) (h : A.rank = 0) : A = 0 := by
  rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h
  apply Matrix.mulVec_injective
  funext x
  simpa only [mulVecLin_apply, LinearMap.zero_apply, zero_mulVec] using
    congrArg (fun f : (n → ℝ) →ₗ[ℝ] (m → ℝ) => f x) h

public theorem outer_apply (x : m → ℝ) (u v : n → ℝ) :
    vecMulVec x u *ᵥ v = (u ⬝ᵥ v) • x := by
  ext i
  simp only [mulVec, vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul, mul_assoc]
  apply Finset.sum_congr rfl
  intros
  ring

variable [Fintype m]

/-- A nonzero pivot makes a rank-one subtraction remove exactly one dimension. -/
public theorem center_drop (A : Matrix m n ℝ) (a : m → ℝ) (b : n → ℝ) (J : ℝ)
    (hJ : J ≠ 0) (h : a ⬝ᵥ (A *ᵥ b) = J) :
    (A - J⁻¹ • vecMulVec (A *ᵥ b) (Aᵀ *ᵥ a)).rank + 1 = A.rank := by
  let D := J⁻¹ • vecMulVec (A *ᵥ b) (Aᵀ *ᵥ a)
  let C := A - D
  have hc (v : n → ℝ) : C *ᵥ v = A *ᵥ v - (J⁻¹ * (a ⬝ᵥ (A *ᵥ v))) • (A *ᵥ b) := by
    dsimp only [C, D]
    rw [sub_mulVec, smul_mulVec, outer_apply, mulVec_transpose,
      ← dotProduct_mulVec, smul_smul]
  have hker : A.mulVecLin.ker < C.mulVecLin.ker := by
    constructor
    · intro v hv
      rw [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
      simp [hc, hv]
    · intro hle
      have hb : b ∈ C.mulVecLin.ker := by
        rw [LinearMap.mem_ker, mulVecLin_apply, hc, h, inv_mul_cancel₀ hJ, one_smul, sub_self]
      have hAb := hle hb
      rw [LinearMap.mem_ker, mulVecLin_apply] at hAb
      exact hJ (by simpa [hAb] using h.symm)
  have hup : C.rank < A.rank := by
    have ha := A.mulVecLin.finrank_range_add_finrank_ker
    have hc' := C.mulVecLin.finrank_range_add_finrank_ker
    have hlt := Submodule.finrank_lt_finrank_of_lt hker
    unfold Matrix.rank
    omega
  have hlo := rank_sum_bound C D
  rw [show C + D = A from sub_add_cancel A D] at hlo
  have hd : D.rank ≤ 1 := by
    dsimp only [D]
    rw [← smul_vecMulVec]
    exact rank_vecMulVec_le _ _
  exact Nat.le_antisymm hup (hlo.trans (Nat.add_le_add_left hd _))

variable [DecidableEq n]

/-- Row-space centering of the Gram factor, with a nonzero centering vector. -/
public theorem projected_rank (B : Matrix m n ℝ) (x : n → ℝ) (J : ℝ)
    (hJ : J ≠ 0) (hx : x ⬝ᵥ x = J) (hrow : ∃ a, Bᵀ *ᵥ a = x) :
    (B * (1 - J⁻¹ • vecMulVec x x)).rank + 1 = B.rank := by
  obtain ⟨a, ha⟩ := hrow
  have hp : a ⬝ᵥ (B *ᵥ x) = J := by
    rw [dotProduct_mulVec, ← mulVec_transpose, ha, hx]
  have hr := center_drop B a x J hJ hp
  rw [ha] at hr
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, mul_vecMulVec]
  exact hr

public theorem projected_psd (x : n → ℝ) (J : ℝ) (hJ : J ≠ 0) (hx : x ⬝ᵥ x = J) :
    (1 - J⁻¹ • vecMulVec x x).PosSemidef := by
  let P := (1 : Matrix n n ℝ) - J⁻¹ • vecMulVec x x
  have hxP : x ᵥ* P = 0 := by
    dsimp only [P]
    rw [vecMul_sub, vecMul_one, vecMul_smul, vecMul_vecMulVec, hx,
        inv_smul_smul₀ hJ, sub_self]
  have hsym : Pᴴ = P := by
    rw [conjTranspose_eq_transpose_of_trivial]
    simp only [P, transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]
  have hidem : P * Pᴴ = P := by
    rw [hsym, show P * P = P - J⁻¹ • vecMulVec x (x ᵥ* P) by
      change (1 - J⁻¹ • vecMulVec x x) * P = _
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, vecMulVec_mul],
      hxP, vecMulVec_zero, smul_zero, sub_zero]
  have hP := posSemidef_self_mul_conjTranspose P
  rw [hidem] at hP
  exact hP

end
end GatingSDP
