-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Proofs.Dwell
public import GatingSDP.Proofs.Kernel

/-! # Laplace integral of a killed symmetric semigroup -/

open Matrix MeasureTheory Unitary
namespace GatingSDP
noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

public theorem probe_invertible (S : Matrix n n ℝ) (hs : (-S).PosDef)
    (s : ℝ) (hs' : 0 ≤ s) : IsUnit (s • (1 : Matrix n n ℝ) - S).det := by
  rw [sub_eq_add_neg, ← Matrix.isUnit_iff_isUnit_det]
  exact (PosDef.posSemidef_add (PosSemidef.one.smul hs') hs).isUnit

public theorem eigen_action (S : Matrix n n ℝ) (hs : (-S).PosDef) (v : n → ℝ) (i : n) :
    let U := hs.1.eigenvectorUnitary.val
    (Uᵀ *ᵥ ((-S) *ᵥ v)) i = hs.1.eigenvalues i * (Uᵀ *ᵥ v) i := by
  let U := hs.1.eigenvectorUnitary
  have hd : -S = U.val * diagonal hs.1.eigenvalues * U.valᵀ := by
    simpa only [conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
      star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hs.1.spectral_theorem
  have hU : U.valᵀ * U.val = 1 := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      coe_star_mul_self U
  change (U.valᵀ *ᵥ ((-S) *ᵥ v)) i = _
  conv_lhs => rw [hd]
  rw [mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul,
    ← mulVec_mulVec, mulVec_diagonal]

public theorem exp_bilinear (S : Matrix n n ℝ) (hs : (-S).PosDef) (u v : n → ℝ) (t : ℝ) :
    let U := hs.1.eigenvectorUnitary.val
    u ⬝ᵥ (NormedSpace.exp (t • S) *ᵥ v) = ∑ i, (Uᵀ *ᵥ u) i *
      (Real.exp (-hs.1.eigenvalues i * t) * (Uᵀ *ᵥ v) i) := by
  let U := hs.1.eigenvectorUnitary
  have hd : -S = conjStarAlgAut ℝ _ U (diagonal hs.1.eigenvalues) := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using hs.1.spectral_theorem
  have he := exp_in_basis _ _ _ hd (-t)
  rw [smul_neg, neg_smul, neg_neg, conjStarAlgAut_apply, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial] at he
  dsimp only
  rw [he, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  rw [mulVec_diagonal, neg_mul, mul_comm t, ← neg_mul]

private theorem probe_integral_aux (s r t₀ x y : ℝ) (hs : 0 ≤ s) (hr : 0 < r) :
    let g (t : ℝ) := Real.exp (-s * (t - t₀)) * (x * (Real.exp (-r * t) * y))
    IntegrableOn g (Set.Ioi t₀) ∧
      (∫ t in Set.Ioi t₀, g t) = x * (Real.exp (-r * t₀) * (y / (s+r))) := by
  have hp := add_pos_of_nonneg_of_pos hs hr
  have he (t : ℝ) : Real.exp (-s * (t - t₀)) * (x * (Real.exp (-r * t) * y)) =
      (x * y * Real.exp (s * t₀)) * Real.exp (-(s+r) * t) := by
    rw [show -s * (t - t₀) = s*t₀ - s*t by ring, Real.exp_sub,
      show -(s+r)*t = -r*t - s*t by ring, Real.exp_sub]
    ring
  dsimp only
  simp_rw [he]
  refine ⟨(integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hp) t₀).const_mul _, ?_⟩
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hp), neg_div_neg_eq,
    ← mul_div_assoc, mul_assoc (x*y), ← Real.exp_add,
    show s*t₀ + -(s+r)*t₀ = -r*t₀ by ring]
  ring

public theorem probe_integral (S : Matrix n n ℝ) (hS : (-S).PosDef) (u v : n → ℝ)
    (t₀ s : ℝ) (hs : 0 ≤ s) :
    (∫ t in Set.Ici t₀, Real.exp (-s * (t - t₀)) * (u ⬝ᵥ NormedSpace.exp (t • S) *ᵥ v)) =
      (u ᵥ* NormedSpace.exp (t₀ • S) ᵥ* (s • (1 : Matrix n n ℝ) - S)⁻¹) ⬝ᵥ v := by
  let U := hS.1.eigenvectorUnitary.val
  let D := s • (1 : Matrix n n ℝ) - S
  let w := D⁻¹ *ᵥ v
  have hw : D *ᵥ w = v := by
    dsimp only [w]
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (probe_invertible S hS s hs), one_mulVec]
  have he (i : n) : (Uᵀ *ᵥ w) i = (Uᵀ *ᵥ v) i / (s + hS.1.eigenvalues i) := by
    rw [eq_div_iff (add_pos_of_nonneg_of_pos hs (hS.eigenvalues_pos i)).ne']
    conv_rhs => rw [← hw]
    dsimp only [D]
    rw [sub_eq_add_neg, add_mulVec, smul_mulVec, one_mulVec, mulVec_add, mulVec_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    change _ = s * (Uᵀ *ᵥ w) i + (Uᵀ *ᵥ ((-S) *ᵥ w)) i
    rw [show (Uᵀ *ᵥ ((-S) *ᵥ w)) i = hS.1.eigenvalues i * (Uᵀ *ᵥ w) i from
      eigen_action S hS w i]
    ring
  rw [integral_Ici_eq_integral_Ioi, ← dotProduct_mulVec, ← dotProduct_mulVec]
  simp_rw [exp_bilinear S hS, Finset.mul_sum]
  have hi (i : n) := probe_integral_aux s (hS.1.eigenvalues i) t₀ ((Uᵀ *ᵥ u) i)
    ((Uᵀ *ᵥ v) i) hs (hS.eigenvalues_pos i)
  rw [integral_finsetSum _ fun i _ => (hi i).1]
  apply Finset.sum_congr rfl
  intro i _
  exact (hi i).2.trans (by rw [← he i])

public theorem plain_integral (S : Matrix n n ℝ) (hS : (-S).PosDef) (u v : n → ℝ) (s : ℝ)
    (hs : 0 ≤ s) :
    (∫ t in Set.Ioi 0, Real.exp (-s * t) * (u ⬝ᵥ NormedSpace.exp (t • S) *ᵥ v)) =
      (u ᵥ* (s • (1 : Matrix n n ℝ) - S)⁻¹) ⬝ᵥ v := by
  simpa only [integral_Ici_eq_integral_Ioi, sub_zero, zero_smul, NormedSpace.exp_zero, vecMul_one]
    using probe_integral S hS u v 0 s hs

end
end GatingSDP
