-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Defs.Formulas
public import GatingSDP.Proofs.ConeProjection
public import Mathlib.Analysis.Convex.Function

/-!
# Distance from a point to a convex cone in the norm of an ellipsoid

For a positive definite matrix `Σ` the two norms `‖Σ^{-1/2} x‖₂` and `‖Σ^{1/2} y‖₂` are dual to each
other, and the distance from a point to a convex cone is the largest value of a linear functional
that is nonnegative on the cone.
-/

@[expose] public section

namespace GatingSDP

open Matrix

open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- For a symmetric matrix `R`, the square root of `x · R R x` is the Euclidean norm of `R x`. -/
private lemma sqrt_quadratic_eq_norm (R : Matrix ι ι ℝ) (hR : Rᵀ = R) (x : ι → ℝ) :
    √(x ⬝ᵥ ((R * R) *ᵥ x)) = ‖WithLp.toLp 2 (R *ᵥ x)‖ := by
  rw [EuclideanSpace.norm_eq, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hR]
  congr 1
  simp only [dotProduct, Real.norm_eq_abs, sq_abs, ← sq]

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- A positive definite matrix has a positive definite square root. -/
private lemma exists_posDef_sqrt (Sig : Matrix ι ι ℝ) (hSig : Sig.PosDef) :
    ∃ R : Matrix ι ι ℝ, R.PosDef ∧ R * R = Sig :=
  ⟨CFC.sqrt Sig, (IsStrictlyPositive.sqrt Sig hSig.isStrictlyPositive).posDef,
    CFC.sqrt_mul_sqrt_self Sig hSig.posSemidef.nonneg⟩

/-- The Mahalanobis norms are the norms with the positive definite square root of `Σ`:
`mahal Σ x = ‖Σ^{-1/2} x‖₂` and `dualNorm Σ y = ‖Σ^{1/2} y‖₂`. -/
theorem mahal_eq_norm_proof {ι : Type*} [Fintype ι] [DecidableEq ι] (Sig : Matrix ι ι ℝ)
    (hSig : Sig.PosDef) :
    ∃ R : Matrix ι ι ℝ, R.PosDef ∧ R * R = Sig ∧
      (∀ x, mahal Sig x = ‖WithLp.toLp 2 (R⁻¹ *ᵥ x)‖) ∧
      ∀ y, dualNorm Sig y = ‖WithLp.toLp 2 (R *ᵥ y)‖ := by
  obtain ⟨R, hR, hRR⟩ := exists_posDef_sqrt Sig hSig
  have hsymm : Rᵀ = R := by simpa using hR.isHermitian.eq
  have hsymm' : R⁻¹ᵀ = R⁻¹ := by rw [transpose_nonsing_inv, hsymm]
  refine ⟨R, hR, hRR, fun x => ?_, fun y => ?_⟩
  · rw [mahal, ← hRR, Matrix.mul_inv_rev, sqrt_quadratic_eq_norm _ hsymm']
  · rw [dualNorm, ← hRR, sqrt_quadratic_eq_norm _ hsymm]

/-- The two norms in coordinates: there are linear bijections `W` (the matrix `Σ^{-1/2}`) and `V`
(the matrix `Σ^{1/2}`) onto the Euclidean space with `mahal Σ x = ‖W x‖`, `dualNorm Σ y = ‖V y‖`
and `y · x = ⟪V y, W x⟫`. -/
private lemma exists_coordinates (Sig : Matrix ι ι ℝ) (hSig : Sig.PosDef) :
    ∃ W V : (ι → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ ι, (∀ x, mahal Sig x = ‖W x‖) ∧
      (∀ y, dualNorm Sig y = ‖V y‖) ∧ ∀ y x, y ⬝ᵥ x = ⟪V y, W x⟫ := by
  obtain ⟨R, hR, -, hm, hd⟩ := mahal_eq_norm_proof Sig hSig
  have hsymm : Rᵀ = R := by simpa using hR.isHermitian.eq
  have hdet : IsUnit R.det := (isUnit_iff_isUnit_det R).1 hR.isUnit
  have h1 : R * R⁻¹ = 1 := mul_nonsing_inv R hdet
  have h2 : R⁻¹ * R = 1 := nonsing_inv_mul R hdet
  refine ⟨(toLin'OfInv h1 h2).trans (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm,
    (toLin'OfInv h2 h1).trans (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm, hm, hd, fun y x => ?_⟩
  change y ⬝ᵥ x = (R⁻¹ *ᵥ x) ⬝ᵥ (R *ᵥ y)
  rw [dotProduct_mulVec, ← mulVec_transpose, hsymm, mulVec_mulVec, h1, one_mulVec,
    dotProduct_comm]

/-- Basic facts about `mahal`: continuous, nonnegative, zero only at zero, positively homogeneous,
subadditive, and it bounds every coordinate. -/
theorem mahal_basic (Sig : Matrix ι ι ℝ) (hSig : Sig.PosDef) :
    Continuous (mahal Sig) ∧ (∀ x, 0 ≤ mahal Sig x) ∧ (∀ x, mahal Sig x = 0 ↔ x = 0) ∧
    (∀ (c : ℝ) (x : ι → ℝ), mahal Sig (c • x) = |c| * mahal Sig x) ∧
    (∀ x y, mahal Sig (x + y) ≤ mahal Sig x + mahal Sig y) ∧
    ∃ B : ℝ, 0 < B ∧ ∀ x i, |x i| ≤ B * mahal Sig x := by
  obtain ⟨W, -, hW, -, -⟩ := exists_coordinates Sig hSig
  have hWc : Continuous W := W.toLinearMap.continuous_of_finiteDimensional
  have hfun : mahal Sig = fun x => ‖W x‖ := funext hW
  rw [hfun]
  refine ⟨hWc.norm, fun x => norm_nonneg _, fun x => by simp, fun c x => ?_, fun x y => ?_, ?_⟩
  · simp only [map_smul, norm_smul, Real.norm_eq_abs]
  · simpa only [map_add] using norm_add_le (W x) (W y)
  · -- the inverse of `W` is a bounded linear map
    let S := LinearMap.toContinuousLinearMap W.symm.toLinearMap
    refine ⟨‖S‖ + 1, by positivity, fun x i => ?_⟩
    have h1 : S (W x) = x := W.symm_apply_apply x
    calc |x i| ≤ ‖x‖ := norm_le_pi_norm x i
      _ = ‖S (W x)‖ := by rw [h1]
      _ ≤ ‖S‖ * ‖W x‖ := S.le_opNorm _
      _ ≤ (‖S‖ + 1) * ‖W x‖ := by gcongr; linarith

/-- `dualNorm` is positive outside zero, continuous and positively homogeneous. -/
theorem dualNorm_basic (Sig : Matrix ι ι ℝ) (hSig : Sig.PosDef) :
    Continuous (dualNorm Sig) ∧ (∀ y, 0 ≤ dualNorm Sig y) ∧ (∀ y, dualNorm Sig y = 0 ↔ y = 0) ∧
    ∀ (c : ℝ) (y : ι → ℝ), dualNorm Sig (c • y) = |c| * dualNorm Sig y := by
  obtain ⟨-, V, -, hV, -⟩ := exists_coordinates Sig hSig
  have hVc : Continuous V := V.toLinearMap.continuous_of_finiteDimensional
  have hfun : dualNorm Sig = fun y => ‖V y‖ := funext hV
  rw [hfun]
  refine ⟨hVc.norm, fun y => norm_nonneg _, fun y => by simp, fun c y => ?_⟩
  simp only [map_smul, norm_smul, Real.norm_eq_abs]

/-- The distance to a point is a convex function. -/
theorem convexOn_mahal (Sig : Matrix ι ι ℝ) (hSig : Sig.PosDef) (b : ι → ℝ) :
    ConvexOn ℝ Set.univ (fun x => mahal Sig (x - b)) := by
  obtain ⟨-, -, -, hsmul, hadd, -⟩ := mahal_basic Sig hSig
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst => ?_⟩
  have h1 : s • x + t • y - b = s • (x - b) + t • (y - b) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hst, one_smul]
  calc mahal Sig (s • x + t • y - b) ≤ mahal Sig (s • (x - b)) + mahal Sig (t • (y - b)) := by
        rw [h1]; exact hadd _ _
    _ = s • mahal Sig (x - b) + t • mahal Sig (y - b) := by
        rw [hsmul, hsmul, abs_of_nonneg hs, abs_of_nonneg ht, smul_eq_mul, smul_eq_mul]

/-- **Cauchy–Schwarz inequality** for the two norms. -/
theorem dotProduct_le_dualNorm_mul_mahal (Sig : Matrix ι ι ℝ) (hSig : Sig.PosDef) (y x : ι → ℝ) :
    |y ⬝ᵥ x| ≤ dualNorm Sig y * mahal Sig x := by
  obtain ⟨W, V, hW, hV, hVW⟩ := exists_coordinates Sig hSig
  rw [hVW, hV, hW]
  exact abs_real_inner_le_norm _ _

/-- The inequality is sharp: in the ball of radius `z` a linear functional takes the value
`−z ‖Σ^{1/2} y‖₂`. -/
theorem exists_mahal_le_dotProduct_eq (Sig : Matrix ι ι ℝ) (hSig : Sig.PosDef) (y : ι → ℝ) (z : ℝ)
    (hz : 0 ≤ z) : ∃ x : ι → ℝ, mahal Sig x ≤ z ∧ y ⬝ᵥ x = -(z * dualNorm Sig y) := by
  obtain ⟨W, V, hW, hV, hVW⟩ := exists_coordinates Sig hSig
  -- the point is `-(z / ‖V y‖) V y` in coordinates; for `y = 0` the quotient is `0`
  refine ⟨W.symm (-(z * ‖V y‖⁻¹) • V y), ?_, ?_⟩
  · rw [hW, LinearEquiv.apply_symm_apply, norm_smul, norm_neg, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), mul_assoc]
    exact mul_le_of_le_one_right hz inv_mul_le_one
  · rw [hVW, LinearEquiv.apply_symm_apply, inner_smul_right, real_inner_self_eq_norm_sq, hV]
    rcases eq_or_ne ‖V y‖ 0 with h | h
    · simp [h]
    · field_simp

/-- In the coordinates `W`, the infimum of `mahal Σ (x - b)` over `x ∈ K` is the Euclidean distance
from `W b` to the image of `K`. -/
private lemma iInf_mahal_eq_infDist (Sig : Matrix ι ι ℝ)
    (W : (ι → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ ι) (hW : ∀ x, mahal Sig x = ‖W x‖) (K : Set (ι → ℝ))
    (b : ι → ℝ) : ⨅ x : K, mahal Sig (x.1 - b) = Metric.infDist (W b) (W '' K) := by
  rw [Metric.infDist_eq_iInf, ← (Set.imageFactorization_surjective (f := W) (s := K)).iInf_comp]
  refine iInf_congr fun x => ?_
  rw [hW, map_sub, ← dist_eq_norm, dist_comm]
  rfl

/-- **Strong duality for the distance to a cone.** Let `K` be a convex cone. The infimum of
`‖Σ^{-1/2}(x − b)‖₂` over `x ∈ K` is the largest value of `−y · b` over the vectors `y` that are
nonnegative on `K` and have `‖Σ^{1/2} y‖₂ ≤ 1`. -/
theorem cone_duality (Sig : Matrix ι ι ℝ) (hSig : Sig.PosDef) (K : Set (ι → ℝ)) (hK : Convex ℝ K)
    (h0 : (0 : ι → ℝ) ∈ K) (hs : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K) (b : ι → ℝ) :
    IsGreatest {r : ℝ | ∃ y : ι → ℝ, (∀ x ∈ K, 0 ≤ y ⬝ᵥ x) ∧ dualNorm Sig y ≤ 1 ∧ r = -(y ⬝ᵥ b)}
      (⨅ x : K, mahal Sig (x.1 - b)) := by
  obtain ⟨W, V, hW, hV, hVW⟩ := exists_coordinates Sig hSig
  constructor
  · -- the vector from `W b` to its nearest point in the closure of the cone `W K`
    obtain ⟨u, -, -, hnonneg, -, hinner, hdist⟩ := cone_projection_dual (K := W '' K)
      (hK.linear_image W.toLinearMap) ⟨0, h0, map_zero W⟩
      (by
        rintro c hc _ ⟨x, hx, rfl⟩
        exact ⟨c • x, hs c hc x hx, map_smul W c x⟩) (W b)
    rw [iInf_mahal_eq_infDist Sig W hW, ← hdist]
    refine ⟨V.symm (‖u - W b‖⁻¹ • (u - W b)), fun x hx => ?_, ?_, ?_⟩
    · rw [hVW, LinearEquiv.apply_symm_apply, real_inner_smul_left]
      exact mul_nonneg (by positivity) (hnonneg _ (subset_closure ⟨x, hx, rfl⟩))
    · rw [hV, LinearEquiv.apply_symm_apply, norm_smul, norm_inv, norm_norm]
      exact inv_mul_le_one
    · rw [hVW, LinearEquiv.apply_symm_apply, real_inner_smul_left, hinner]
      rcases eq_or_ne ‖u - W b‖ 0 with h | h
      · simp [h]
      · field_simp
  · -- weak duality from the Cauchy–Schwarz inequality
    rintro r ⟨y, hy, hy1, rfl⟩
    have : Nonempty K := ⟨⟨0, h0⟩⟩
    refine le_ciInf fun x => ?_
    have h1 := (abs_le.1 (dotProduct_le_dualNorm_mul_mahal Sig hSig y (x.1 - b))).2
    have h2 : dualNorm Sig y * mahal Sig (x.1 - b) ≤ mahal Sig (x.1 - b) :=
      mul_le_of_le_one_left (Real.sqrt_nonneg _) hy1
    have h3 := hy x.1 x.2
    rw [dotProduct_sub] at h1
    linarith

/-- If the cone is closed, then the infimum is attained. -/
theorem cone_attained (Sig : Matrix ι ι ℝ) (hSig : Sig.PosDef) (K : Set (ι → ℝ)) (hcl : IsClosed K)
    (hne : K.Nonempty) (b : ι → ℝ) :
    ∃ x ∈ K, mahal Sig (x - b) = ⨅ x : K, mahal Sig (x.1 - b) := by
  obtain ⟨W, -, hW, -, -⟩ := exists_coordinates Sig hSig
  have hclW : IsClosed (W '' K) :=
    W.toContinuousLinearEquiv.toHomeomorph.isClosedMap K hcl
  obtain ⟨_, ⟨x, hx, rfl⟩, hdist⟩ := hclW.exists_infDist_eq_dist (hne.image W) (W b)
  refine ⟨x, hx, ?_⟩
  rw [iInf_mahal_eq_infDist Sig W hW, hdist, hW, map_sub, dist_comm, dist_eq_norm]

end GatingSDP
