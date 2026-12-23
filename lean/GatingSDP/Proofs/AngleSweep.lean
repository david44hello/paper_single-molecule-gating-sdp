-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Proofs.Ellipsoid
public import GatingSDP.Proofs.Certificates
public import GatingSDP.Proofs.Covariance

/-!
# Compression over the whole ellipsoid and the angle sweep
-/

@[expose] public section

namespace GatingSDP

open Matrix MeasureTheory ProbabilityTheory Asymptotics Filter Topology

universe u

/-! ## The coordinates `svec` of a symmetric matrix -/

/-- A sum over the pairs `i ≤ j`, with off-diagonal terms counted twice, is the sum over all pairs
when the summand is symmetric. -/
private theorem sweep_sum_symIdx {m : ℕ} (g : Fin m → Fin m → ℝ) (hg : ∀ i j, g i j = g j i) :
    ∑ p : SymIdx m, (if p.1.1 = p.1.2 then g p.1.1 p.1.2 else 2 * g p.1.1 p.1.2) =
      ∑ i, ∑ j, g i j := by
  have h1 : ∑ p : SymIdx m, (if p.1.1 = p.1.2 then g p.1.1 p.1.2 else 2 * g p.1.1 p.1.2) =
      ∑ i, ∑ j, if i ≤ j then (if i = j then g i j else 2 * g i j) else 0 := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
    exact (Finset.sum_subtype (Finset.univ.filter fun q : Fin m × Fin m => q.1 ≤ q.2)
      (fun q => by simp) fun q => if q.1 = q.2 then g q.1 q.2 else 2 * g q.1 q.2).symm
  have h2 : ∑ i, ∑ j, (if i ≤ j then g i j else 0) = ∑ i, ∑ j, if j ≤ i then g i j else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hg j i]
  have h3 : ∀ i j, (if i ≤ j then (if i = j then g i j else 2 * g i j) else 0) - g i j =
      (if i ≤ j then g i j else 0) - if j ≤ i then g i j else 0 := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp only [h.le, h.ne, not_le.2 h, ite_true, ite_false]
      ring
    · simp [h]
    · simp only [h.le, not_le.2 h, ite_true, ite_false]
  rw [h1, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib, h3]
  simp only [Finset.sum_sub_distrib, h2, sub_self]

/-- `svec A · svec B` is the sum of the products of all entries, for symmetric `A` and `B`. -/
private theorem sweep_svec_dot {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) (hA : A.IsSymm)
    (hB : B.IsSymm) : svec A ⬝ᵥ svec B = ∑ i, ∑ j, A i j * B i j := by
  rw [← sweep_sum_symIdx (fun i j => A i j * B i j) fun i j => by rw [hA.apply i j, hB.apply i j]]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold svec
  split_ifs
  · rfl
  · linear_combination (A p.1.1 p.1.2 * B p.1.1 p.1.2) * Real.mul_self_sqrt (zero_le_two (α := ℝ))

/-- Every vector is `svec` of a symmetric matrix. -/
private theorem sweep_svec_surj {m : ℕ} (x : SymIdx m → ℝ) :
    ∃ A : Matrix (Fin m) (Fin m) ℝ, A.IsSymm ∧ svec A = x := by
  refine ⟨Matrix.of fun i j => if i = j then x ⟨(min i j, max i j), min_le_max⟩ else
    x ⟨(min i j, max i j), min_le_max⟩ / √2, ?_, ?_⟩
  · refine Matrix.IsSymm.ext fun i j => ?_
    simp only [Matrix.of_apply, min_comm j i, max_comm j i, eq_comm (a := j) (b := i)]
  · funext p
    obtain ⟨⟨i, j⟩, hij⟩ := p
    have hij' : i ≤ j := hij
    have h2 : √(2 : ℝ) ≠ 0 := by positivity
    simp only [svec, Matrix.of_apply, min_eq_left hij', max_eq_right hij']
    split_ifs
    · rfl
    · field_simp

/-- The matrix `w wᵀ` has the coordinates `svec` equal to zero only for `w = 0`. -/
private theorem sweep_svec_ne_zero {m : ℕ} (w : Fin m → ℝ) (hw : w ≠ 0) :
    svec (vecMulVec w w) ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hw
  intro h
  have h1 := congrFun h ⟨(i, i), le_rfl⟩
  simp only [svec, vecMulVec_apply, ite_true, Pi.zero_apply, mul_self_eq_zero] at h1
  exact hi h1

/-- `svec (w wᵀ) · svec C = wᵀ C w` for symmetric `C`. -/
private theorem sweep_svec_quad {m : ℕ} (w : Fin m → ℝ) (Cm : Matrix (Fin m) (Fin m) ℝ)
    (hC : Cm.IsSymm) : svec (vecMulVec w w) ⬝ᵥ svec Cm = w ⬝ᵥ (Cm *ᵥ w) := by
  rw [sweep_svec_dot _ _ (Matrix.IsSymm.ext fun i j => by
    simp only [vecMulVec_apply, mul_comm]) hC]
  simp only [dotProduct, mulVec, Finset.mul_sum, vecMulVec_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-! ## Numerator and denominator of the sweep in terms of `w = U v` -/

/-- The quadratic form of `Uᵀ C U` at `v` is the one of `C` at `U v`. -/
private theorem sweep_quad {m k : ℕ} (Cm : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin m) (Fin k) ℝ)
    (v : Fin k → ℝ) : v ⬝ᵥ ((Uᵀ * Cm * U) *ᵥ v) = (U *ᵥ v) ⬝ᵥ (Cm *ᵥ (U *ᵥ v)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- `U v vᵀ Uᵀ = w wᵀ` for `w = U v`. -/
private theorem sweep_outer {m k : ℕ} (U : Matrix (Fin m) (Fin k) ℝ) (v : Fin k → ℝ) :
    U * vecMulVec v v * Uᵀ = vecMulVec (U *ᵥ v) (U *ᵥ v) := by
  rw [mul_vecMulVec, vecMulVec_mul, vecMul_transpose]

/-- A matrix with orthonormal columns is injective. -/
private theorem sweep_ne_zero {m k : ℕ} (U : Matrix (Fin m) (Fin k) ℝ) (hU : Uᵀ * U = 1)
    (v : Fin k → ℝ) (hv : v ≠ 0) : U *ᵥ v ≠ 0 := by
  intro h
  apply hv
  rw [← one_mulVec v, ← hU, ← mulVec_mulVec, h, mulVec_zero]

/-- The denominator of the sweep is positive. -/
private theorem sweep_D_pos {m k : ℕ} (Sig : Matrix (SymIdx m) (SymIdx m) ℝ) (hSig : Sig.PosDef)
    (U : Matrix (Fin m) (Fin k) ℝ) (hU : Uᵀ * U = 1) (v : Fin k → ℝ) (hv : v ≠ 0) :
    0 < sweepD Sig U v := by
  obtain ⟨-, hnn, hz, -⟩ := dualNorm_basic Sig hSig
  refine lt_of_le_of_ne (hnn _) fun h => ?_
  have h1 := (hz _).1 h.symm
  rw [sweep_outer] at h1
  exact sweep_svec_ne_zero _ (sweep_ne_zero U hU v hv) h1

/-- The numerator is homogeneous of degree two. -/
private theorem sweep_N_smul {m k : ℕ} (Chat : Matrix (Fin m) (Fin m) ℝ)
    (U : Matrix (Fin m) (Fin k) ℝ) (c : ℝ) (v : Fin k → ℝ) :
    sweepN Chat U (c • v) = c ^ 2 * sweepN Chat U v := by
  simp only [sweepN, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- The denominator is homogeneous of degree two. -/
private theorem sweep_D_smul {m k : ℕ} (Sig : Matrix (SymIdx m) (SymIdx m) ℝ) (hSig : Sig.PosDef)
    (U : Matrix (Fin m) (Fin k) ℝ) (c : ℝ) (v : Fin k → ℝ) :
    sweepD Sig U (c • v) = c ^ 2 * sweepD Sig U v := by
  have h1 : svec (U * vecMulVec (c • v) (c • v) * Uᵀ) =
      (c ^ 2) • svec (U * vecMulVec v v * Uᵀ) := by
    funext p
    simp only [sweep_outer, svec, mulVec_smul, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [sweepD, h1, (dualNorm_basic Sig hSig).2.2.2, abs_of_nonneg (sq_nonneg c), sweepD]

/-- **Theorem 2.5(3)**, exactness over the ellipsoid. For `Uᵀ U = I_k`, the compression `Uᵀ C U` is
positive definite for every `C` in the ellipsoid of radius `z` if and only if
`vᵀ Uᵀ Ĉ U v > z ‖Σ_C^{1/2} svec(U v vᵀ Uᵀ)‖₂` for every `v ≠ 0`; the norm on the right is
positive. -/
theorem thm_2_5_3_ellipsoid_proof {m k : ℕ} (Sig : Matrix (SymIdx m) (SymIdx m) ℝ)
    (hSig : Sig.PosDef) (Chat : Matrix (Fin m) (Fin m) ℝ) (hC : Chat.IsSymm)
    (U : Matrix (Fin m) (Fin k) ℝ) (hU : Uᵀ * U = 1) (z : ℝ) (hz : 0 ≤ z) :
    (∀ v, v ≠ 0 → 0 < sweepD Sig U v) ∧
    ((∀ Cm ∈ ellipsoidC Sig Chat z, (Uᵀ * Cm * U).PosDef) ↔
      ∀ v, v ≠ 0 → z * sweepD Sig U v < sweepN Chat U v) := by
  refine ⟨sweep_D_pos Sig hSig U hU, fun h v hv => ?_, fun h Cm hCm => ?_⟩
  · -- the point of the ellipsoid with the smallest value of the form at `v`
    obtain ⟨x, hx, hval⟩ := exists_mahal_le_dotProduct_eq Sig hSig
      (svec (U * vecMulVec v v * Uᵀ)) z hz
    obtain ⟨A, hA, rfl⟩ := sweep_svec_surj x
    have h1 := (h (Chat + A) ⟨hC.add hA, by rwa [add_sub_cancel_left]⟩).dotProduct_mulVec_pos hv
    rw [star_trivial, sweep_quad, add_mulVec, dotProduct_add] at h1
    rw [sweep_outer, sweep_svec_quad _ _ hA, ← sweep_outer] at hval
    rw [hval] at h1
    rw [sweepN, sweep_quad, sweepD]
    linarith
  · obtain ⟨hCs, hd⟩ := hCm
    have hsym : (Uᵀ * Cm * U).IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul,
        transpose_transpose, hCs.eq, Matrix.mul_assoc]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hsym fun v hv => ?_
    have h1 := h v hv
    have h2 := dotProduct_le_dualNorm_mul_mahal Sig hSig (svec (U * vecMulVec v v * Uᵀ))
      (svec (Cm - Chat))
    have h3 : dualNorm Sig (svec (U * vecMulVec v v * Uᵀ)) * mahal Sig (svec (Cm - Chat)) ≤
        sweepD Sig U v * z :=
      mul_le_mul_of_nonneg_left hd (sweep_D_pos Sig hSig U hU v hv).le
    have h4 := (abs_le.1 (h2.trans h3)).1
    rw [sweep_outer, sweep_svec_quad _ _ (hCs.sub hC), sub_mulVec, dotProduct_sub] at h4
    rw [sweepN, sweep_quad] at h1
    rw [star_trivial, sweep_quad]
    linarith

/-- **Theorem 2.5(3)**, the certificate. If `Uᵀ C U ≻ 0` on the whole ellipsoid (or only on its
positive semidefinite part) and the covariance of a reversible chain lies in the ellipsoid, then
`r_gw ≥ k + 1`, and at step `h` `r_gw^DT ≥ k + 1` and `min(N_O, N_C) ≥ k + 1`. If `0` is not in the
ellipsoid and the covariance is, then `r_gw ≥ 2`, and the same at step `h`. -/
theorem thm_2_5_3_rank_proof {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C]
    [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) {m k : ℕ}
    (Sig : Matrix (SymIdx m) (SymIdx m) ℝ) (Chat : Matrix (Fin m) (Fin m) ℝ) (z : ℝ)
    (U : Matrix (Fin m) (Fin k) ℝ) (hU : Uᵀ * U = 1) (V : Matrix (Fin m) O ℝ) (h : ℝ)
    (hh : 0 < h) :
    ((∀ Cm ∈ ellipsoidC Sig Chat z, Cm.PosSemidef → (Uᵀ * Cm * U).PosDef) →
      (∀ Cm ∈ ellipsoidC Sig Chat z, Cm.PosSemidef → k ≤ Cm.rank) ∧
      (X.covOO V ∈ ellipsoidC Sig Chat z → k + 1 ≤ X.gatewayRank) ∧
      (X.covOODT h V ∈ ellipsoidC Sig Chat z →
        k + 1 ≤ X.gatewayRankDT h ∧ k + 1 ≤ min (Fintype.card O) (Fintype.card C))) ∧
    (0 ∉ ellipsoidC Sig Chat z →
      (X.covOO V ∈ ellipsoidC Sig Chat z → 2 ≤ X.gatewayRank) ∧
      (X.covOODT h V ∈ ellipsoidC Sig Chat z → 2 ≤ X.gatewayRankDT h)) := by
  refine ⟨fun hp => ⟨fun Cm hCm hpsd => ?_, fun hmem => ?_, fun hmem => ?_⟩,
    fun h0 => ⟨fun hmem => ?_, fun hmem => ?_⟩⟩
  · simpa only [Fintype.card_fin] using compress_rank Cm U (hp Cm hCm hpsd)
  · exact (X.thm_2_5_3_certificate_proof U hU V h hh).1 (hp _ hmem (X.covariance_bounds V).2.1)
  · exact (X.thm_2_5_3_certificate_proof U hU V h hh).2 (hp _ hmem (X.dt_bounds h hh V).1)
  · by_contra hlt
    have h1 := (X.covariance_bounds V).2.2
    have h2 := matrix_zero_of_rank_zero (X.covOO V) (by omega)
    exact h0 (h2 ▸ hmem)
  · by_contra hlt
    have h1 := (X.dt_bounds h hh V).2
    have h2 := matrix_zero_of_rank_zero (X.covOODT h V) (by omega)
    exact h0 (h2 ▸ hmem)

/-! ## The ratio as a function of the angle -/

/-- The direction of an angle is not zero. -/
private theorem sweep_angleVec_ne_zero (θ : ℝ) : angleVec θ ≠ 0 := by
  intro h
  have h0 : Real.cos θ = 0 := congrFun h 0
  have h1 : Real.sin θ = 0 := congrFun h 1
  have h2 := Real.sin_sq_add_cos_sq θ
  rw [h0, h1] at h2
  norm_num at h2

/-- The ratio is unchanged when the direction is multiplied by a number other than zero. -/
private theorem sweep_ratio_smul {m : ℕ} (Sig : Matrix (SymIdx m) (SymIdx m) ℝ) (hSig : Sig.PosDef)
    (Chat : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin m) (Fin 2) ℝ) (c : ℝ) (hc : c ≠ 0)
    (v : Fin 2 → ℝ) :
    sweepN Chat U (c • v) / sweepD Sig U (c • v) = sweepN Chat U v / sweepD Sig U v := by
  rw [sweep_N_smul, sweep_D_smul Sig hSig, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- The ratio has period `π`. -/
private theorem sweep_periodic {m : ℕ} (Sig : Matrix (SymIdx m) (SymIdx m) ℝ) (hSig : Sig.PosDef)
    (Chat : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin m) (Fin 2) ℝ) :
    Function.Periodic (sweepRatio Sig Chat U) Real.pi := by
  intro θ
  have h1 : angleVec (θ + Real.pi) = (-1 : ℝ) • angleVec θ := by
    funext i
    fin_cases i <;> simp [angleVec, Real.cos_add_pi, Real.sin_add_pi]
  rw [sweepRatio, h1, sweep_ratio_smul Sig hSig Chat U _ (by norm_num), sweepRatio]

/-- The ratio is a continuous function of the angle. -/
private theorem sweep_continuous {m : ℕ} (Sig : Matrix (SymIdx m) (SymIdx m) ℝ) (hSig : Sig.PosDef)
    (Chat : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin m) (Fin 2) ℝ) (hU : Uᵀ * U = 1) :
    Continuous (sweepRatio Sig Chat U) := by
  have ha : Continuous angleVec := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact Real.continuous_cos
    · exact Real.continuous_sin
  have hw : Continuous fun θ => U *ᵥ angleVec θ := continuous_const.matrix_mulVec ha
  have hN : Continuous fun θ => sweepN Chat U (angleVec θ) :=
    ha.dotProduct (continuous_const.matrix_mulVec ha)
  have hD : Continuous fun θ => sweepD Sig U (angleVec θ) := by
    refine (dualNorm_basic Sig hSig).1.comp (continuous_pi fun p => ?_)
    simp only [sweep_outer, svec, vecMulVec_apply]
    have h1 := ((continuous_apply p.1.1).comp hw).mul ((continuous_apply p.1.2).comp hw)
    split_ifs
    · exact h1
    · exact continuous_const.mul h1
  exact hN.div hD fun θ => (sweep_D_pos Sig hSig U hU _ (sweep_angleVec_ne_zero θ)).ne'

/-- Every real number is the tangent of an angle in `[0, π)`. -/
private theorem sweep_exists_tan (t : ℝ) :
    ∃ θ ∈ Set.Ico (0 : ℝ) Real.pi, Real.cos θ ≠ 0 ∧ Real.tan θ = t := by
  have hp := Real.pi_pos
  have h1 := Real.arctan_lt_pi_div_two t
  have h2 := Real.neg_pi_div_two_lt_arctan t
  rcases le_or_gt 0 (Real.arctan t) with h | h
  · exact ⟨Real.arctan t, ⟨h, by linarith⟩, (Real.cos_arctan_pos t).ne', Real.tan_arctan t⟩
  · refine ⟨Real.arctan t + Real.pi, ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · rw [Real.cos_add_pi]
      exact neg_ne_zero.2 (Real.cos_arctan_pos t).ne'
    · rw [Real.tan_add_pi, Real.tan_arctan]

/-- Every vector of the plane other than zero is a multiple of a direction with an angle in
`[0, π)`. -/
private theorem sweep_polar (v : Fin 2 → ℝ) (hv : v ≠ 0) :
    ∃ θ ∈ Set.Ico (0 : ℝ) Real.pi, ∃ c : ℝ, c ≠ 0 ∧ v = c • angleVec θ := by
  have hp := Real.pi_pos
  by_cases h0 : v 0 = 0
  · refine ⟨Real.pi / 2, ⟨by linarith, by linarith⟩, v 1, fun h1 => hv ?_, ?_⟩
    · funext i
      fin_cases i
      · exact h0
      · exact h1
    · funext i
      fin_cases i <;> simp [angleVec, h0]
  · obtain ⟨θ, hθ, hc, ht⟩ := sweep_exists_tan (v 1 / v 0)
    refine ⟨θ, hθ, v 0 / Real.cos θ, div_ne_zero h0 hc, ?_⟩
    rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hc h0] at ht
    funext i
    fin_cases i
    · simp [angleVec, div_mul_cancel₀ _ hc]
    · simp only [angleVec, Fin.mk_one, Pi.smul_apply, cons_val_one, cons_val_fin_one, smul_eq_mul]
      field_simp
      linarith

/-- A continuous function with period `π` attains its infimum over `[0, π)`. -/
private theorem sweep_min (ρ : ℝ → ℝ) (hc : Continuous ρ) (hper : Function.Periodic ρ Real.pi) :
    ∃ θ ∈ Set.Ico (0 : ℝ) Real.pi, ρ θ = (⨅ θ' : Set.Ico (0 : ℝ) Real.pi, ρ θ') ∧
      ∀ θ' ∈ Set.Ico (0 : ℝ) Real.pi, ρ θ ≤ ρ θ' := by
  have hp := Real.pi_pos
  obtain ⟨θ₁, hθ₁, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 hp.le) hc.continuousOn
  obtain ⟨θ₀, hθ₀, heq⟩ := hper.exists_mem_Ico₀ hp θ₁
  have hle : ∀ θ' ∈ Set.Ico (0 : ℝ) Real.pi, ρ θ₀ ≤ ρ θ' := fun θ' hθ' =>
    heq ▸ hmin (Set.Ico_subset_Icc_self hθ')
  refine ⟨θ₀, hθ₀, le_antisymm ?_ ?_, hle⟩
  · have : Nonempty (Set.Ico (0 : ℝ) Real.pi) := ⟨⟨θ₀, hθ₀⟩⟩
    exact le_ciInf fun θ' => hle θ' θ'.2
  · exact ciInf_le ⟨ρ θ₀, by rintro _ ⟨θ', rfl⟩; exact hle θ' θ'.2⟩
      (⟨θ₀, hθ₀⟩ : Set.Ico (0 : ℝ) Real.pi)

/-- The infimum is above `z` if and only if all values are. -/
private theorem sweep_lt_iff (ρ : ℝ → ℝ) (hc : Continuous ρ) (hper : Function.Periodic ρ Real.pi)
    (z : ℝ) : z < (⨅ θ : Set.Ico (0 : ℝ) Real.pi, ρ θ) ↔
      ∀ θ ∈ Set.Ico (0 : ℝ) Real.pi, z < ρ θ := by
  obtain ⟨θ₀, hθ₀, heq, hle⟩ := sweep_min ρ hc hper
  rw [← heq]
  exact ⟨fun h θ hθ => h.trans_le (hle θ hθ), fun h => h θ₀ hθ₀⟩

/-- **Theorem 2.5(3)**, `k = 2`: the minimum `z_{r ≤ 2}(U)` over the angles `[0, π)` is attained,
and `z_{r ≤ 2}(U) > z` holds if and only if `Uᵀ C U ≻ 0` on the whole ellipsoid of radius `z`. -/
theorem thm_2_5_3_angle_proof {m : ℕ} (Sig : Matrix (SymIdx m) (SymIdx m) ℝ) (hSig : Sig.PosDef)
    (Chat : Matrix (Fin m) (Fin m) ℝ) (hC : Chat.IsSymm) (U : Matrix (Fin m) (Fin 2) ℝ)
    (hU : Uᵀ * U = 1) (z : ℝ) (hz : 0 ≤ z) :
    (∃ θ ∈ Set.Ico (0 : ℝ) Real.pi, sweepRatio Sig Chat U θ = zAngle Sig Chat U ∧
      ∀ θ' ∈ Set.Ico (0 : ℝ) Real.pi, sweepRatio Sig Chat U θ ≤ sweepRatio Sig Chat U θ') ∧
    (z < zAngle Sig Chat U ↔ ∀ Cm ∈ ellipsoidC Sig Chat z, (Uᵀ * Cm * U).PosDef) := by
  have hc := sweep_continuous Sig hSig Chat U hU
  have hper := sweep_periodic Sig hSig Chat U
  refine ⟨sweep_min _ hc hper, ?_⟩
  rw [(thm_2_5_3_ellipsoid_proof Sig hSig Chat hC U hU z hz).2, zAngle, sweep_lt_iff _ hc hper]
  constructor
  · intro h v hv
    obtain ⟨θ, hθ, c, hc0, rfl⟩ := sweep_polar v hv
    have h1 := h θ hθ
    rw [sweepRatio, lt_div_iff₀ (sweep_D_pos Sig hSig U hU _ (sweep_angleVec_ne_zero θ))] at h1
    rw [sweep_N_smul, sweep_D_smul Sig hSig]
    have h2 : 0 < c ^ 2 := by positivity
    nlinarith
  · intro h θ _
    rw [sweepRatio, lt_div_iff₀ (sweep_D_pos Sig hSig U hU _ (sweep_angleVec_ne_zero θ))]
    exact h _ (sweep_angleVec_ne_zero θ)

/-! ## The ratio as a function of the tangent -/

open Polynomial in
/-- For `N` of degree two and `D` of degree four the coefficients of `t⁵` in `2 N' D` and `N D'` are
equal, so the difference has degree at most four. -/
private theorem sweep_G_natDegree (n0 n1 n2 d0 d1 d2 d3 d4 : ℝ) :
    let N : ℝ[X] := C n0 + C n1 * X + C n2 * X ^ 2
    let D : ℝ[X] := C d0 + C d1 * X + C d2 * X ^ 2 + C d3 * X ^ 3 + C d4 * X ^ 4
    (2 * derivative N * D - N * derivative D).natDegree ≤ 4 := by
  intro N D
  have h1 : 2 * derivative N * D - N * derivative D =
      C (2 * n1 * d0 - n0 * d1) + C (4 * n2 * d0 + n1 * d1 - 2 * n0 * d2) * X +
      C (3 * n2 * d1 - 3 * n0 * d3) * X ^ 2 +
      C (2 * n2 * d2 - n1 * d3 - 4 * n0 * d4) * X ^ 3 +
      C (n2 * d3 - 2 * n1 * d4) * X ^ 4 := by
    refine Polynomial.funext fun t => ?_
    simp only [N, D, derivative_add, derivative_mul, derivative_C, derivative_X, derivative_X_pow,
      eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow, eval_ofNat, eval_zero, eval_one]
    push_cast
    ring
  rw [h1]
  compute_degree

open Polynomial in
/-- The derivative of `N / √D` for `D > 0`. -/
private theorem sweep_hasDerivAt (N D : ℝ[X]) (hD : ∀ t, 0 < D.eval t) (t : ℝ) :
    HasDerivAt (fun r => N.eval r / √(D.eval r))
      ((2 * derivative N * D - N * derivative D).eval t / (2 * D.eval t * √(D.eval t))) t := by
  have hs : 0 < √(D.eval t) := Real.sqrt_pos.2 (hD t)
  have h1 := (N.hasDerivAt t).div ((D.hasDerivAt t).sqrt (hD t).ne') hs.ne'
  convert h1 using 1
  have h2 : √(D.eval t) ^ 2 = D.eval t := Real.sq_sqrt (hD t).le
  simp only [eval_sub, eval_mul, eval_ofNat]
  rw [h2, div_eq_div_iff (mul_pos (mul_pos two_pos (hD t)) hs).ne' (hD t).ne']
  field_simp
  rw [h2]

open Polynomial in
/-- Critical points of a continuous function with period `π` that is `N / √D` in the tangent. -/
private theorem sweep_tangent (ρ : ℝ → ℝ) (hc : Continuous ρ) (hper : Function.Periodic ρ Real.pi)
    (N D G : ℝ[X]) (hD : ∀ t, 0 < D.eval t)
    (hρ : ∀ θ, Real.cos θ ≠ 0 → ρ θ = N.eval (Real.tan θ) / √(D.eval (Real.tan θ)))
    (hG : G = 2 * derivative N * D - N * derivative D) (hdeg : G.natDegree ≤ 4) :
    (∀ t, deriv (fun r => N.eval r / √(D.eval r)) t = 0 ↔ G.eval t = 0) ∧
    (G ≠ 0 → G.roots.toFinset.card ≤ 4) ∧
    (G = 0 → ∀ θ, ρ θ = ρ (Real.pi / 2)) ∧
    (∃ θ ∈ Set.Ico (0 : ℝ) Real.pi, ρ θ = (⨅ θ' : Set.Ico (0 : ℝ) Real.pi, ρ θ') ∧
      (θ = Real.pi / 2 ∨ G.eval (Real.tan θ) = 0)) ∧
    ∀ z : ℝ, z < (⨅ θ' : Set.Ico (0 : ℝ) Real.pi, ρ θ') ↔ z < ρ (Real.pi / 2) ∧
      ∀ t, G.eval t = 0 → z < N.eval t / √(D.eval t) := by
  have hp := Real.pi_pos
  have hder := sweep_hasDerivAt N D hD
  rw [← hG] at hder
  have hcrit : ∀ t, deriv (fun r => N.eval r / √(D.eval r)) t = 0 ↔ G.eval t = 0 := by
    intro t
    have h1 : 2 * D.eval t * √(D.eval t) ≠ 0 :=
      (mul_pos (mul_pos two_pos (hD t)) (Real.sqrt_pos.2 (hD t))).ne'
    rw [(hder t).deriv, div_eq_zero_iff, or_iff_left h1]
  -- the minimum is at `π / 2` or at a critical point
  have hmin : ∃ θ ∈ Set.Ico (0 : ℝ) Real.pi, ρ θ = (⨅ θ' : Set.Ico (0 : ℝ) Real.pi, ρ θ') ∧
      (θ = Real.pi / 2 ∨ Real.cos θ ≠ 0 ∧ G.eval (Real.tan θ) = 0) := by
    obtain ⟨θ₀, hθ₀, heq, hle⟩ := sweep_min ρ hc hper
    refine ⟨θ₀, hθ₀, heq, ?_⟩
    by_cases hcos : Real.cos θ₀ = 0
    · left
      refine Real.injOn_cos ⟨hθ₀.1, hθ₀.2.le⟩ ⟨by linarith, by linarith⟩ ?_
      rw [hcos, Real.cos_pi_div_two]
    · refine Or.inr ⟨hcos, (hcrit _).1 (IsLocalMin.deriv_eq_zero (Eventually.of_forall ?_))⟩
      intro t
      obtain ⟨θ, hθ, hcθ, rfl⟩ := sweep_exists_tan t
      have h1 := hle θ hθ
      rwa [hρ _ hcos, hρ _ hcθ] at h1
  refine ⟨hcrit, fun _ => ?_, fun h0 => ?_, ?_, fun z => ?_⟩
  · exact (Multiset.toFinset_card_le _).trans ((card_roots' G).trans hdeg)
  · -- the ratio is constant in the tangent, and at `π / 2` by continuity
    have hconst : ∀ t, N.eval t / √(D.eval t) = N.eval 0 / √(D.eval 0) := fun t =>
      is_const_of_deriv_eq_zero (fun r => (hder r).differentiableAt)
        (fun r => (hcrit r).2 (by rw [h0, eval_zero])) t 0
    have hhalf : ρ (Real.pi / 2) = N.eval 0 / √(D.eval 0) := by
      refine tendsto_nhds_unique (hc.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Iio (Real.pi / 2)))) (tendsto_const_nhds.congr' ?_)
      filter_upwards [Ioo_mem_nhdsLT (show -(Real.pi / 2) < Real.pi / 2 by linarith)] with θ hθ
      rw [hρ θ (Real.cos_pos_of_mem_Ioo hθ).ne', hconst (Real.tan θ)]
    intro θ
    by_cases hcos : Real.cos θ = 0
    · obtain ⟨j, hj⟩ := Real.cos_eq_zero_iff.1 hcos
      have h1 := hper.int_mul j (Real.pi / 2)
      rw [← h1, hj]
      congr 1
      ring
    · rw [hρ θ hcos, hconst, hhalf]
  · obtain ⟨θ, hθ, heq, h | h⟩ := hmin
    · exact ⟨θ, hθ, heq, Or.inl h⟩
    · exact ⟨θ, hθ, heq, Or.inr h.2⟩
  · constructor
    · intro h
      have h1 := (sweep_lt_iff ρ hc hper z).1 h
      refine ⟨h1 _ ⟨by linarith, by linarith⟩, fun t _ => ?_⟩
      obtain ⟨θ, hθ, hcθ, rfl⟩ := sweep_exists_tan t
      rw [← hρ θ hcθ]
      exact h1 θ hθ
    · rintro ⟨h1, h2⟩
      obtain ⟨θ, hθ, heq, rfl | ⟨hcos, hroot⟩⟩ := hmin
      · rwa [← heq]
      · rw [← heq, hρ θ hcos]
        exact h2 _ hroot

open Polynomial in
/-- The numerator at the direction `(1, t)` is a polynomial in `t` of degree at most two. -/
private theorem sweep_N_poly {m : ℕ} (Chat : Matrix (Fin m) (Fin m) ℝ)
    (U : Matrix (Fin m) (Fin 2) ℝ) :
    ∃ n0 n1 n2 : ℝ, ∀ t : ℝ, sweepN Chat U ![1, t] = n0 + n1 * t + n2 * t ^ 2 := by
  refine ⟨sweepN Chat U ![1, 0], (Uᵀ * Chat * U) 0 1 + (Uᵀ * Chat * U) 1 0,
    (Uᵀ * Chat * U) 1 1, fun t => ?_⟩
  simp only [sweepN, dotProduct, mulVec, Fin.sum_univ_two, cons_val_zero, cons_val_one,
    cons_val_fin_one]
  ring

/-- The square of the denominator at the direction `(1, t)` is a polynomial in `t` of degree at most
four. -/
private theorem sweep_D_poly {m : ℕ} (Sig : Matrix (SymIdx m) (SymIdx m) ℝ) (hSig : Sig.PosDef)
    (U : Matrix (Fin m) (Fin 2) ℝ) :
    ∃ d0 d1 d2 d3 d4 : ℝ, ∀ t : ℝ,
      sweepD Sig U ![1, t] ^ 2 = d0 + d1 * t + d2 * t ^ 2 + d3 * t ^ 3 + d4 * t ^ 4 := by
  let cc : Fin 2 → Fin m → ℝ := fun i a => U a i
  let pp := svec (vecMulVec (cc 0) (cc 0))
  let qq := svec (vecMulVec (cc 0) (cc 1) + vecMulVec (cc 1) (cc 0))
  let rr := svec (vecMulVec (cc 1) (cc 1))
  have hvec : ∀ t : ℝ, svec (U * vecMulVec ![1, t] ![1, t] * Uᵀ) = pp + t • qq + t ^ 2 • rr := by
    intro t
    funext p
    simp only [sweep_outer, pp, qq, rr, cc, svec, vecMulVec_apply, mulVec, dotProduct,
      Fin.sum_univ_two, cons_val_zero, cons_val_one, cons_val_fin_one, Pi.add_apply, Pi.smul_apply,
      Matrix.add_apply, smul_eq_mul]
    split_ifs <;> ring
  refine ⟨pp ⬝ᵥ (Sig *ᵥ pp), pp ⬝ᵥ (Sig *ᵥ qq) + qq ⬝ᵥ (Sig *ᵥ pp),
    pp ⬝ᵥ (Sig *ᵥ rr) + qq ⬝ᵥ (Sig *ᵥ qq) + rr ⬝ᵥ (Sig *ᵥ pp),
    qq ⬝ᵥ (Sig *ᵥ rr) + rr ⬝ᵥ (Sig *ᵥ qq), rr ⬝ᵥ (Sig *ᵥ rr), fun t => ?_⟩
  have hnn : 0 ≤ (pp + t • qq + t ^ 2 • rr) ⬝ᵥ (Sig *ᵥ (pp + t • qq + t ^ 2 • rr)) := by
    simpa only [star_trivial] using
      hSig.posSemidef.dotProduct_mulVec_nonneg (pp + t • qq + t ^ 2 • rr)
  rw [sweepD, hvec, dualNorm, Real.sq_sqrt hnn]
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  ring

open Polynomial in
/-- **Theorem 2.5(3)**, the sweep. In `t = tan θ` the ratio is `N(t)/√D(t)` with polynomials `N` of
degree `≤ 2` and `D > 0` of degree `≤ 4`. Its critical points are the real roots of
`G = 2 N' D − N D'`, which has degree `≤ 4`. If `G ≠ 0`, there are at most four of them, and if
`G = 0`, the ratio is constant. In both cases the minimum over `[0, π)` is taken at `θ = π/2` or at
an angle whose tangent is a root of `G`, so it is enough to test these. -/
theorem thm_2_5_3_sweep_proof {m : ℕ} (Sig : Matrix (SymIdx m) (SymIdx m) ℝ) (hSig : Sig.PosDef)
    (Chat : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin m) (Fin 2) ℝ) (hU : Uᵀ * U = 1) :
    ∃ N D : ℝ[X], N.natDegree ≤ 2 ∧ D.natDegree ≤ 4 ∧ (∀ t, 0 < D.eval t) ∧
      (∀ θ, Real.cos θ ≠ 0 →
        sweepRatio Sig Chat U θ = N.eval (Real.tan θ) / √(D.eval (Real.tan θ))) ∧
      (let G := 2 * derivative N * D - N * derivative D
       G.natDegree ≤ 4 ∧ (∀ t, deriv (fun r => N.eval r / √(D.eval r)) t = 0 ↔ G.eval t = 0) ∧
       (G ≠ 0 → G.roots.toFinset.card ≤ 4) ∧
       (G = 0 → ∀ θ, sweepRatio Sig Chat U θ = sweepRatio Sig Chat U (Real.pi / 2)) ∧
       (∃ θ ∈ Set.Ico (0 : ℝ) Real.pi, sweepRatio Sig Chat U θ = zAngle Sig Chat U ∧
         (θ = Real.pi / 2 ∨ G.eval (Real.tan θ) = 0)) ∧
       ∀ z : ℝ, z < zAngle Sig Chat U ↔ z < sweepRatio Sig Chat U (Real.pi / 2) ∧
         ∀ t, G.eval t = 0 → z < N.eval t / √(D.eval t)) := by
  obtain ⟨n0, n1, n2, hN⟩ := sweep_N_poly Chat U
  obtain ⟨d0, d1, d2, d3, d4, hD⟩ := sweep_D_poly Sig hSig U
  have hNe : ∀ t, (C n0 + C n1 * X + C n2 * X ^ 2 : ℝ[X]).eval t = sweepN Chat U ![1, t] := by
    intro t
    simp only [hN, eval_add, eval_mul, eval_C, eval_X, eval_pow]
  have hDe : ∀ t, (C d0 + C d1 * X + C d2 * X ^ 2 + C d3 * X ^ 3 + C d4 * X ^ 4 : ℝ[X]).eval t =
      sweepD Sig U ![1, t] ^ 2 := by
    intro t
    simp only [hD, eval_add, eval_mul, eval_C, eval_X, eval_pow]
  have hpos : ∀ t : ℝ, 0 < sweepD Sig U ![1, t] := fun t =>
    sweep_D_pos Sig hSig U hU _ fun h => one_ne_zero (congrFun h 0)
  have hDpos : ∀ t, 0 <
      (C d0 + C d1 * X + C d2 * X ^ 2 + C d3 * X ^ 3 + C d4 * X ^ 4 : ℝ[X]).eval t := fun t => by
    rw [hDe]
    exact pow_pos (hpos t) 2
  have hρ : ∀ θ, Real.cos θ ≠ 0 → sweepRatio Sig Chat U θ =
      (C n0 + C n1 * X + C n2 * X ^ 2 : ℝ[X]).eval (Real.tan θ) /
      √((C d0 + C d1 * X + C d2 * X ^ 2 + C d3 * X ^ 3 + C d4 * X ^ 4 : ℝ[X]).eval
        (Real.tan θ)) := by
    intro θ hcos
    have h1 : angleVec θ = Real.cos θ • ![1, Real.tan θ] := by
      funext i
      fin_cases i
      · simp [angleVec]
      · simp [angleVec, mul_comm (Real.cos θ), Real.tan_mul_cos hcos]
    rw [hNe, hDe, Real.sqrt_sq (hpos _).le, sweepRatio, h1,
      sweep_ratio_smul Sig hSig Chat U _ hcos]
  exact ⟨_, _, by compute_degree, by compute_degree, hDpos, hρ,
    sweep_G_natDegree n0 n1 n2 d0 d1 d2 d3 d4,
    sweep_tangent _ (sweep_continuous Sig hSig Chat U hU) (sweep_periodic Sig hSig Chat U) _ _ _
      hDpos hρ rfl (sweep_G_natDegree n0 n1 n2 d0 d1 d2 d3 d4)⟩

end GatingSDP
