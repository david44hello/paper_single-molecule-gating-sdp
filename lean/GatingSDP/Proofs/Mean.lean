-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Proofs.Laplace
import Mathlib.MeasureTheory.Integral.Gamma

/-! # Mean open dwell time from the boundary flux -/

open Matrix MeasureTheory
namespace GatingSDP
noncomputable section

private theorem first_integral (r : ℝ) (hr : 0 < r) :
    (∫ t in Set.Ioi 0, t * Real.exp (-r * t)) = (r ^ 2)⁻¹ := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := 1)
    one_pos (by norm_num) hr
  have hg : Real.Gamma (1 + 1) = 1 := by
    rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, one_mul]
  rw [one_add_one_eq_two] at hg
  simpa only [Real.rpow_one, div_one, hg, mul_one, Real.rpow_neg hr.le, one_add_one_eq_two,
    Real.rpow_two] using h

private theorem mean_atom (r a : ℝ) (hr : 0 < r) :
    let f (t : ℝ) := t * (r * a * (Real.exp (-r * t) * (r * a)))
    IntegrableOn f (Set.Ioi 0) ∧ (∫ t in Set.Ioi 0, f t) = a * a := by
  have hi : IntegrableOn (fun t => t * Real.exp (-r * t)) (Set.Ioi 0) := by
    by_contra hn
    exact (inv_ne_zero (pow_ne_zero 2 hr.ne')) ((first_integral r hr).symm.trans (integral_undef hn))
  have he (t : ℝ) : t * (r * a * (Real.exp (-r * t) * (r * a))) =
      (r ^ 2 * (a*a)) * (t * Real.exp (-r * t)) := by ring
  dsimp only
  simp_rw [he]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, first_integral _ hr]
  field_simp

namespace ReversibleCTMC
variable {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O]

public theorem thm_2_9_2_mean_proof [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) :
    X.meanO = X.piOtot / X.J := by
  let U := X.open_pd.1.eigenvectorUnitary.val
  let r := X.open_pd.1.eigenvalues
  let a := Uᵀ *ᵥ X.aO
  have hU : U * Uᵀ = 1 := by
    apply mul_eq_one_comm.mp
    simpa only [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self X.open_pd.1.eigenvectorUnitary
  have hnorm : ∑ i, a i * a i = X.piOtot := by
    have he : a ⬝ᵥ a = X.aO ⬝ᵥ X.aO := by
      dsimp only [a]
      rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hU, one_mulVec]
    refine he.trans ?_
    exact Finset.sum_congr rfl fun i _ => (sq (X.aO i)).symm.trans (X.sqrt_sq (Sum.inl i))
  have hu (i : O) : (Uᵀ *ᵥ X.uO) i = r i * a i := by
    rw [← X.uO_flux]
    exact eigen_action _ X.open_pd X.aO i
  have he (t : ℝ) : t * X.fO t = X.J⁻¹ *
      ∑ i, t * (r i * a i * (Real.exp (-r i * t) * (r i * a i))) := by
    rw [fO, mul_left_comm, exp_bilinear _ X.open_pd, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by
      change t * ((Uᵀ *ᵥ X.uO) i * (_ * (Uᵀ *ᵥ X.uO) i)) = _
      rw [hu]
  have ha (i : O) := mean_atom (r i) (a i) (X.open_pd.eigenvalues_pos i)
  simp_rw [meanO, he, integral_const_mul]
  rw [integral_finsetSum _ fun i _ => (ha i).1, div_eq_inv_mul, ← hnorm]
  exact congrArg (X.J⁻¹ * ·) (Finset.sum_congr rfl fun i _ => (ha i).2)

end ReversibleCTMC
end
end GatingSDP
