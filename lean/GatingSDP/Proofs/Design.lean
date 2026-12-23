-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Defs.Formulas

/-!
# The one-sided Gaussian test
-/

@[expose] public section

namespace GatingSDP

open Matrix MeasureTheory ProbabilityTheory Asymptotics Filter Topology

universe u

namespace Design

/-- `Φ(x)` is the standard Gaussian mass of the half line up to `x`. -/
private lemma phi_eq (x : ℝ) : Phi x = (gaussianReal 0 1).real (Set.Iic x) :=
  cdf_eq_real _ x

/-- `Φ` is strictly increasing, because the Gaussian density is positive. -/
private lemma phi_strictMono : StrictMono Phi := by
  intro x y hxy
  have hpos : 0 < (gaussianReal 0 1).real (Set.Ioc x y) := by
    refine ENNReal.toReal_pos (fun h0 => ?_) (measure_ne_top _ _)
    have hvol := gaussianReal_absolutelyContinuous' 0 one_ne_zero h0
    rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at hvol
    linarith
  have hunion : (gaussianReal 0 1).real (Set.Iic y) =
      (gaussianReal 0 1).real (Set.Iic x) + (gaussianReal 0 1).real (Set.Ioc x y) := by
    rw [← Set.Iic_union_Ioc_eq_Iic hxy.le]
    refine measureReal_union ?_ measurableSet_Ioc
    exact Set.disjoint_left.2 fun z hz hz' => not_lt.2 hz hz'.1
  rw [phi_eq, phi_eq, hunion]
  linarith

/-- `Φ` is continuous, because the Gaussian law gives no mass to a point. -/
private lemma phi_continuous : Continuous Phi := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hmono : Monotone (cdf (gaussianReal 0 1)) := monotone_cdf _
  refine (hmono.continuousAt_iff_leftLim_eq_rightLim).2 ?_
  rw [StieltjesFunction.rightLim_eq]
  have h0 : (cdf (gaussianReal 0 1)).measure {x} = 0 := by
    rw [measure_cdf]
    exact measure_singleton x
  rw [StieltjesFunction.measure_singleton, ENNReal.ofReal_eq_zero] at h0
  exact le_antisymm (hmono.leftLim_le le_rfl) (by linarith)

/-- The mass above `x` is `1 − Φ(x)`. -/
private lemma real_Ioi (x : ℝ) : (gaussianReal 0 1).real (Set.Ioi x) = 1 - Phi x := by
  rw [phi_eq, ← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]

/-- The symmetry `Φ(−x) = 1 − Φ(x)`. -/
private lemma phi_neg (x : ℝ) : Phi (-x) = 1 - Phi x := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hmap : (gaussianReal 0 1).map (fun y : ℝ => -y) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  have hpre : (fun y : ℝ => -y) ⁻¹' Set.Iic (-x) = Set.Ici x := by
    ext y
    simp
  rw [← real_Ioi, phi_eq, measureReal_congr (Ioi_ae_eq_Ici (a := x)), ← hpre,
    ← map_measureReal_apply measurable_neg measurableSet_Iic, hmap]

/-- `Φ(0) = 1/2`. -/
private lemma phi_zero : Phi 0 = 1 / 2 := by
  have h0 := phi_neg 0
  rw [neg_zero] at h0
  linarith

/-- The tail of a Gaussian law of mean `m` and variance one. -/
private lemma tail (m x : ℝ) : (gaussianReal m 1).real (Set.Ioi x) = 1 - Phi (x - m) := by
  have hmap : (gaussianReal 0 1).map (fun y : ℝ => y + m) = gaussianReal m 1 := by
    rw [gaussianReal_map_add_const, zero_add]
  have hpre : (fun y : ℝ => y + m) ⁻¹' Set.Ioi x = Set.Ioi (x - m) := by
    ext y
    simp [sub_lt_iff_lt_add]
  rw [← hmap, map_measureReal_apply (measurable_add_const m) measurableSet_Ioi, hpre, real_Ioi]

/-- The power `1 − Φ(z_{1−α} − κ)` is at least `1 − β` exactly when `κ ≥ z_{1−α} + z_{1−β}`. -/
private lemma power_iff {β zb : ℝ} (hzb : Phi zb = 1 - β) (za κ : ℝ) :
    1 - β ≤ 1 - Phi (za - κ) ↔ za + zb ≤ κ := by
  have hβ : β = Phi (-zb) := by
    rw [phi_neg, hzb]
    ring
  rw [sub_le_sub_iff_left, hβ, phi_strictMono.le_iff_le]
  constructor <;> intro h <;> linarith

/-- For `s ≥ 0` and `δ > 0`: `s ≤ √N δ` exactly when `N` is at least the ceiling of `s² / δ²`. -/
private lemma le_sqrt_mul_iff {s δ : ℝ} (hs : 0 ≤ s) (hδ : 0 < δ) (N : ℕ) :
    s ≤ √N * δ ↔ ⌈s ^ 2 / δ ^ 2⌉₊ ≤ N := by
  rw [Nat.ceil_le, ← div_pow, ← Real.le_sqrt (div_nonneg hs hδ.le) (Nat.cast_nonneg N),
    div_le_iff₀ hδ]

/-- The rounding up is lost in the limit: `⌈t / δ²⌉ δ² → t` as `δ → 0`. -/
private lemma tendsto_ceil_mul {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun δ : ℝ => (⌈t / δ ^ 2⌉₊ : ℝ) * δ ^ 2) (𝓝[>] 0) (𝓝 t) := by
  have hup : Tendsto (fun δ : ℝ => t + δ ^ 2) (𝓝[>] 0) (𝓝 t) := by
    have hcont : Continuous fun δ : ℝ => t + δ ^ 2 := by fun_prop
    have hlim := hcont.tendsto 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hlim
    exact hlim.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hsq : 0 < δ ^ 2 := pow_pos hδ 2
    exact (div_le_iff₀ hsq).1 (Nat.le_ceil _)
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hsq : 0 < δ ^ 2 := pow_pos hδ 2
    have hlt := (Nat.ceil_lt_add_one (div_nonneg ht hsq.le)).le
    calc (⌈t / δ ^ 2⌉₊ : ℝ) * δ ^ 2 ≤ (t / δ ^ 2 + 1) * δ ^ 2 :=
          mul_le_mul_of_nonneg_right hlt hsq.le
      _ = t + δ ^ 2 := by
          rw [add_mul, div_mul_cancel₀ _ hsq.ne', one_mul]

/-- If monotone functions `F_N` tend to `Φ` at every point and `x_N → x`, then
`F_N(x_N) → Φ(x)`. -/
private lemma tendsto_moving {F : ℕ → ℝ → ℝ} (hmono : ∀ N, Monotone (F N))
    (hF : ∀ x, Tendsto (fun N => F N x) atTop (𝓝 (Phi x))) {xs : ℕ → ℝ} {x : ℝ}
    (hx : Tendsto xs atTop (𝓝 x)) : Tendsto (fun N => F N (xs N)) atTop (𝓝 (Phi x)) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨y, hy, hyx⟩ := (((phi_continuous.tendsto x).eventually_const_lt ha).filter_mono
      nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Set.Iio x))).exists
    filter_upwards [(hF y).eventually_const_lt hy, hx.eventually_const_lt hyx] with N h1 h2
    exact h1.trans_le (hmono N h2.le)
  · obtain ⟨y, hy, hyx⟩ := (((phi_continuous.tendsto x).eventually_lt_const ha).filter_mono
      nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Set.Ioi x))).exists
    filter_upwards [(hF y).eventually_lt_const hy, hx.eventually_lt_const hyx] with N h1 h2
    exact (hmono N h2.le).trans_lt h1

/-- The probability of a large deviation on one of the two sides, from the distribution function. -/
private lemma two_sided {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    {X : Ω → ℝ} (hX : Measurable X) {c ε R : ℝ} (hc : 0 < c) (hR : R ≤ ε * c) :
    Pr.real {ω | ε < |X ω / c - 1|} ≤
      1 - Pr.real {ω | X ω - c ≤ R} + Pr.real {ω | X ω - c ≤ -R} := by
  have hmeas : MeasurableSet {ω | X ω - c ≤ R} :=
    measurableSet_le (hX.sub_const c) measurable_const
  rw [← probReal_compl_eq_one_sub hmeas]
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro ω hω
  have hω' : ε < |X ω / c - 1| := hω
  have heq : X ω / c - 1 = (X ω - c) / c := by
    rw [sub_div, div_self hc.ne']
  rw [heq, abs_div, abs_of_pos hc, lt_div_iff₀ hc] at hω'
  rcases lt_abs.1 (hR.trans_lt hω') with h | h
  · exact Or.inl (not_le.2 h)
  · exact Or.inr (by change X ω - c ≤ -R; linarith)

/-- The mass outside of `[−R, R]` is as small as we want. -/
private lemma exists_small_tail {a : ℝ} (ha : 0 < a) : ∃ R : ℝ, 1 - Phi R + Phi (-R) < a := by
  have htop : Tendsto Phi atTop (𝓝 1) := tendsto_cdf_atTop _
  obtain ⟨R, hR⟩ := (htop.eventually_const_lt (show 1 - a / 2 < 1 by linarith)).exists
  refine ⟨R, ?_⟩
  rw [phi_neg]
  linarith

end Design

/-- **Proposition 2.11**, the pair count of the one-sided Gaussian test. Let `Φ(z_{1−α}) = 1 − α`,
`Φ(z_{1−β}) = 1 − β`. The test `Z > z_{1−α}` has level `α`, and for `Z ~ N(√N δ, 1)` its power is at
least `1 − β` if and only if `√N δ ≥ z_{1−α} + z_{1−β}`. If this sum is not negative, the least such
`N` is `⌈(z_{1−α} + z_{1−β})² / δ²⌉`. For `β = 1/2`, `z_{1−β} = 0`. -/
theorem prop_2_11_pair_count_proof (α β za zb : ℝ) (hza : Phi za = 1 - α) (hzb : Phi zb = 1 - β) :
    (gaussianReal 0 1).real (Set.Ioi za) = α ∧
    (∀ (δ : ℝ) (N : ℕ), 1 - β ≤ (gaussianReal (√N * δ) 1).real (Set.Ioi za) ↔
      za + zb ≤ √N * δ) ∧
    (0 ≤ za + zb → ∀ δ : ℝ, 0 < δ →
      IsLeast {N : ℕ | 1 - β ≤ (gaussianReal (√N * δ) 1).real (Set.Ioi za)}
        ⌈(za + zb) ^ 2 / δ ^ 2⌉₊) ∧
    (0 ≤ za + zb → Tendsto (fun δ : ℝ => (⌈(za + zb) ^ 2 / δ ^ 2⌉₊ : ℝ) * δ ^ 2) (𝓝[>] 0)
      (𝓝 ((za + zb) ^ 2))) ∧
    (β = 1 / 2 → zb = 0) := by
  refine ⟨?_, fun δ N => ?_, fun hs δ hδ => ?_, fun _ => Design.tendsto_ceil_mul (sq_nonneg _),
    fun hβ => ?_⟩
  · rw [Design.real_Ioi, hza]
    ring
  · rw [Design.tail]
    exact Design.power_iff hzb za _
  · have hset : {N : ℕ | 1 - β ≤ (gaussianReal (√N * δ) 1).real (Set.Ioi za)} =
        Set.Ici ⌈(za + zb) ^ 2 / δ ^ 2⌉₊ := by
      ext N
      rw [Set.mem_ofPred_eq, Design.tail, Design.power_iff hzb, Design.le_sqrt_mul_iff hs hδ,
        Set.mem_Ici]
    rw [hset]
    exact isLeast_Ici
  · apply Design.phi_strictMono.injective
    rw [hzb, Design.phi_zero, hβ]
    norm_num

/-- **Proposition 2.11**, under a central limit theorem. Let the whitened statistic `W_N` of `N`
pairs satisfy `W_N − √N δ_N → N(0, 1)` in distribution. If `√N δ_N → κ`, then the power of the test
`W_N > z_{1−α}` tends to `1 − Φ(z_{1−α} − κ)`, and this limit is at least `1 − β` if and only if
`κ ≥ z_{1−α} + z_{1−β}`. If `δ_N = δ > 0` is fixed, then `W_N / (√N δ) → 1` in probability: the
signal grows as `√N δ`. -/
theorem prop_2_11_clt_proof {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (W : ℕ → Ω → ℝ) (hW : ∀ N, Measurable (W N)) (δ : ℕ → ℝ)
    (hclt : ∀ x : ℝ, Tendsto (fun N : ℕ => Pr.real {ω | W N ω - √N * δ N ≤ x}) atTop (𝓝 (Phi x)))
    (α β za zb : ℝ) (hza : Phi za = 1 - α) (hzb : Phi zb = 1 - β) :
    (∀ κ : ℝ, Tendsto (fun N : ℕ => √N * δ N) atTop (𝓝 κ) →
      Tendsto (fun N : ℕ => Pr.real {ω | za < W N ω}) atTop (𝓝 (1 - Phi (za - κ))) ∧
      (1 - β ≤ 1 - Phi (za - κ) ↔ za + zb ≤ κ)) ∧
    ∀ δ0 : ℝ, 0 < δ0 → (∀ N, δ N = δ0) → ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N : ℕ => Pr.real {ω | ε < |W N ω / (√N * δ0) - 1|}) atTop (𝓝 0) := by
  have hmono : ∀ N : ℕ, Monotone fun x : ℝ => Pr.real {ω | W N ω - √N * δ N ≤ x} :=
    fun N x y hxy => measureReal_mono fun ω hω => le_trans hω hxy
  refine ⟨fun κ hκ => ⟨?_, Design.power_iff hzb za κ⟩, fun δ0 hδ0 hδ ε hε => ?_⟩
  · have hlim := (Design.tendsto_moving hmono hclt (hκ.const_sub za)).const_sub 1
    refine hlim.congr fun N => ?_
    have hmeas : MeasurableSet {ω | W N ω - √N * δ N ≤ za - √N * δ N} :=
      measurableSet_le ((hW N).sub_const _) measurable_const
    rw [← probReal_compl_eq_one_sub hmeas]
    congr 1
    ext ω
    simp
  · refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun N =>
      ha.trans_le measureReal_nonneg, fun a ha => ?_⟩
    obtain ⟨R, hR⟩ := Design.exists_small_tail ha
    have hlim := ((hclt R).const_sub 1).add (hclt (-R))
    have hgrow : Tendsto (fun N : ℕ => ε * (√N * δ0)) atTop atTop :=
      ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const
        hδ0).const_mul_atTop hε
    filter_upwards [hlim.eventually_lt_const hR, hgrow.eventually_ge_atTop R,
      eventually_gt_atTop 0] with N h1 h2 hN
    have hc : 0 < √(N : ℝ) * δ0 := mul_pos (Real.sqrt_pos.2 (Nat.cast_pos.2 hN)) hδ0
    rw [hδ N] at h1
    exact (Design.two_sided Pr (hW N) hc h2).trans_lt h1

end GatingSDP
