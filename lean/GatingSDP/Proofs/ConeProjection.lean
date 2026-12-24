-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Projection onto the closure of a convex cone
-/

@[expose] public section

namespace GatingSDP

open scoped RealInnerProductSpace

/-- **Projection onto a convex cone.** Let `K` be a convex cone with apex `0` in a
finite-dimensional Euclidean space. Every point `b` has a nearest point `u` in the closure of `K`.
The vector `w = u - b` is nonnegative on `K` and orthogonal to `u`, its norm is the distance of `b`
to `K`, and `⟪w, b⟫ = -‖w‖ ^ 2`. -/
theorem cone_projection_dual {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hK : Convex ℝ K) (h0 : (0 : E) ∈ K)
    (hs : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K) (b : E) :
    ∃ u ∈ closure K, (∀ x ∈ closure K, ‖u - b‖ ≤ ‖x - b‖) ∧ (∀ x ∈ closure K, 0 ≤ ⟪u - b, x⟫) ∧
      ⟪u - b, u⟫ = 0 ∧ ⟪u - b, b⟫ = -‖u - b‖ ^ 2 ∧ ‖u - b‖ = Metric.infDist b K := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hsL : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ closure K, c • x ∈ closure K := fun c hc x hx =>
    map_mem_closure (continuous_const_smul c) hx fun y hy => hs c hc y hy
  have h0L : (0 : E) ∈ closure K := subset_closure h0
  -- the nearest point and its variational inequality
  obtain ⟨u, hu, hmin⟩ := exists_norm_eq_iInf_of_complete_convex ⟨0, h0L⟩
    isClosed_closure.isComplete hK.closure b
  have hvar := (norm_eq_iInf_iff_real_inner_le_zero hK.closure hu).1 hmin
  -- the points `0` and `2 u` of the cone show that `u - b` is orthogonal to `u`
  have horth : ⟪u - b, u⟫ = 0 := by
    have h1 := hvar 0 h0L
    have h2 := hvar ((2 : ℝ) • u) (hsL 2 (by norm_num) u hu)
    have e2 : (2 : ℝ) • u - u = u := by rw [two_smul, add_sub_cancel_right]
    rw [zero_sub, inner_neg_right] at h1
    rw [e2] at h2
    rw [← neg_sub b u, inner_neg_left]
    linarith
  have hnonneg : ∀ x ∈ closure K, 0 ≤ ⟪u - b, x⟫ := by
    intro x hx
    have h1 := hvar x hx
    rw [← neg_sub u b, inner_neg_left, inner_sub_right, horth] at h1
    linarith
  have hle : ∀ x ∈ closure K, ‖u - b‖ ≤ ‖x - b‖ := by
    intro x hx
    rw [norm_sub_rev u b, norm_sub_rev x b, hmin]
    exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => norm_nonneg _⟩ (⟨x, hx⟩ : closure K)
  refine ⟨u, hu, hle, hnonneg, horth, ?_, ?_⟩
  · have h1 : ⟪u - b, u - b⟫ = ‖u - b‖ ^ 2 := real_inner_self_eq_norm_sq _
    rw [inner_sub_right, horth] at h1
    linarith
  · rw [← Metric.infDist_closure, Metric.infDist_eq_iInf, norm_sub_rev, hmin]
    simp only [dist_eq_norm]

/-- **Separation of an ellipsoid from a cone.** Let `K` be a convex cone with apex `0`, let `W` be
an invertible symmetric linear map, and let the distance of `W b` to `W K` be larger than `z ≥ 0`.
Then there is `y` with `⟪y, x⟫ ≥ 0` for all `x` in `K` and `⟪y, x⟫ < 0` for all `x` with
`‖W (x - b)‖ ≤ z`. -/
theorem cone_ellipsoid_separation {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hK : Convex ℝ K) (h0 : (0 : E) ∈ K)
    (hs : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K) (W : E ≃ₗ[ℝ] E) (hW : ∀ x y, ⟪W x, y⟫ = ⟪x, W y⟫)
    (b : E) {z : ℝ} (hz : 0 ≤ z) (hd : ∀ u ∈ closure K, z < ‖W (u - b)‖) :
    ∃ y : E, y ≠ 0 ∧ (∀ x ∈ K, 0 ≤ ⟪y, x⟫) ∧ (∀ x, ‖W (x - b)‖ ≤ z → ⟪y, x⟫ < 0) ∧
      ⟪y, b⟫ < -(z * ‖W.symm y‖) := by
  have hWsc : Continuous W.symm := W.symm.toLinearMap.continuous_of_finiteDimensional
  -- the projection of `W b` onto the closure of the cone `W K`
  obtain ⟨v, hv, -, hnonneg, -, hinner, -⟩ := cone_projection_dual (K := W '' K)
    (hK.linear_image W.toLinearMap) ⟨0, h0, map_zero W⟩
    (by
      rintro c hc _ ⟨x, hx, rfl⟩
      exact ⟨c • x, hs c hc x hx, map_smul W c x⟩) (W b)
  -- its preimage lies in the closure of `K`, so its distance to `W b` is larger than `z`
  have hu : W.symm v ∈ closure K := map_mem_closure hWsc hv (by
    rintro _ ⟨x, hx, rfl⟩
    rwa [W.symm_apply_apply])
  have hlt : z < ‖v - W b‖ := by
    have h1 := hd _ hu
    rwa [map_sub, W.apply_symm_apply] at h1
  have hpos : 0 < ‖v - W b‖ := hz.trans_lt hlt
  have hb : ⟪W (v - W b), b⟫ < -(z * ‖v - W b‖) := by
    rw [hW, hinner]
    nlinarith
  refine ⟨W (v - W b), ?_, ?_, ?_, ?_⟩
  · intro h
    rw [(map_eq_zero_iff W W.injective).1 h, norm_zero] at hpos
    exact lt_irrefl _ hpos
  · intro x hx
    rw [hW]
    exact hnonneg _ (subset_closure ⟨x, hx, rfl⟩)
  · intro x hx
    have h1 : ⟪W (v - W b), x - b⟫ ≤ ‖v - W b‖ * z := by
      rw [hW]
      exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hx hpos.le)
    rw [inner_sub_right] at h1
    linarith
  · rwa [W.symm_apply_apply]

end GatingSDP
