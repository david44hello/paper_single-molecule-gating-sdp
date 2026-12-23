-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Proofs.Ellipsoid
public import GatingSDP.Proofs.MomentConverse
public import GatingSDP.Proofs.Moments
public import GatingSDP.Proofs.Discrete
public import GatingSDP.Proofs.Runs

/-!
# The program over the moment cone
-/

@[expose] public section

namespace GatingSDP

open Matrix MeasureTheory ProbabilityTheory Asymptotics Filter Topology

universe u

namespace MomentProgram

/-! ### The truncated moment cone -/

/-- Membership in the cone depends only on the entries `m_0, …, m_d`. -/
private theorem khh_congr {d : ℕ} {m m' : ℕ → ℝ} (h : ∀ k ≤ d, m k = m' k) (hm : m ∈ khh d) :
    m' ∈ khh d := by
  obtain ⟨μ, hf, h0, hk⟩ := (thm_2_3_3_characterization_proof m d).mp hm
  exact (thm_2_3_3_characterization_proof m' d).mpr
    ⟨μ, hf, h0, fun k hkd => by rw [← h k hkd, hk k hkd]⟩

/-- The cone is closed under sums: the matrices are linear in `m`. -/
private theorem khh_add {d : ℕ} {m m' : ℕ → ℝ} (hm : m ∈ khh d) (hm' : m' ∈ khh d) :
    m + m' ∈ khh d := by
  have e0 : ∀ K, hankel0 (m + m') K = hankel0 m K + hankel0 m' K := fun K => by ext i j; rfl
  have e1 : ∀ K, hankel1 (m + m') K = hankel1 m K + hankel1 m' K := fun K => by ext i j; rfl
  have eL : ∀ K, hankelL (m + m') K = hankelL m K + hankelL m' K := fun K => by
    ext i j
    simp only [hankelL, Matrix.of_apply, Matrix.add_apply, Pi.add_apply]
    ring
  have eD : ∀ K, hankelD (m + m') K = hankelD m K + hankelD m' K := fun K => by
    ext i j
    simp only [hankelD, Matrix.of_apply, Matrix.add_apply, Pi.add_apply]
    ring
  refine ⟨fun he => ?_, fun ho => ?_⟩
  · rw [e0, eL]
    exact ⟨(hm.1 he).1.add (hm'.1 he).1, (hm.1 he).2.add (hm'.1 he).2⟩
  · rw [e1, eD]
    exact ⟨(hm.2 ho).1.add (hm'.2 ho).1, (hm.2 ho).2.add (hm'.2 ho).2⟩

/-- The cone is closed under multiplication with a number `c ≥ 0`. -/
private theorem khh_smul {d : ℕ} {m : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hm : m ∈ khh d) :
    c • m ∈ khh d := by
  have e0 : ∀ K, hankel0 (c • m) K = c • hankel0 m K := fun K => by ext i j; rfl
  have e1 : ∀ K, hankel1 (c • m) K = c • hankel1 m K := fun K => by ext i j; rfl
  have eL : ∀ K, hankelL (c • m) K = c • hankelL m K := fun K => by
    ext i j
    simp only [hankelL, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have eD : ∀ K, hankelD (c • m) K = c • hankelD m K := fun K => by
    ext i j
    simp only [hankelD, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨fun he => ?_, fun ho => ?_⟩
  · rw [e0, eL]
    exact ⟨(hm.1 he).1.smul hc, (hm.1 he).2.smul hc⟩
  · rw [e1, eD]
    exact ⟨(hm.2 ho).1.smul hc, (hm.2 ho).2.smul hc⟩

private theorem convex_khh (d : ℕ) : Convex ℝ (khh d) :=
  fun _ hm _ hm' _ _ ha hb _ => khh_add (khh_smul ha hm) (khh_smul hb hm')

/-- The powers of a number in `[0, 1]` are the moments of the unit mass at that number. -/
private theorem pow_mem_khh (d : ℕ) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    (fun k => ρ ^ k) ∈ khh d := by
  refine (thm_2_3_3_characterization_proof _ d).mpr ⟨Measure.dirac ρ, inferInstance, ?_, ?_⟩
  · rw [Measure.dirac_apply' _ measurableSet_Icc.compl]
    simp [hρ.1, hρ.2]
  · intro k _
    rw [integral_dirac]

private theorem zero_mem_khh (d : ℕ) : (0 : ℕ → ℝ) ∈ khh d := by
  simpa using khh_smul le_rfl (pow_mem_khh d (ρ := 0) (by simp))

/-- The matrix entries are continuous in `m` for the topology of the product. -/
private theorem continuous_hankel (K : ℕ) :
    Continuous (fun m => hankel0 m K) ∧ Continuous (fun m => hankelL m K) ∧
      Continuous (fun m => hankel1 m K) ∧ Continuous (fun m => hankelD m K) :=
  ⟨continuous_matrix fun _ _ => continuous_apply _,
    continuous_matrix fun _ _ => (continuous_apply _).sub (continuous_apply _),
    continuous_matrix fun _ _ => continuous_apply _,
    continuous_matrix fun _ _ => (continuous_apply _).sub (continuous_apply _)⟩

private theorem isClosed_khh (d : ℕ) : IsClosed (khh d) := by
  obtain ⟨c0, cL, c1, cD⟩ := continuous_hankel (d / 2)
  rcases Nat.even_or_odd d with he | ho
  · have h : khh d =
        {m | (hankel0 m (d / 2)).PosSemidef} ∩ {m | (hankelL m (d / 2)).PosSemidef} := by
      ext m
      simp [khh, HausdorffLMI, he, Nat.not_odd_iff_even.mpr he]
    rw [h]
    exact (Matrix.posSemidef_is_closed.preimage c0).inter (Matrix.posSemidef_is_closed.preimage cL)
  · have h : khh d =
        {m | (hankel1 m (d / 2)).PosSemidef} ∩ {m | (hankelD m (d / 2)).PosSemidef} := by
      ext m
      simp [khh, HausdorffLMI, ho, Nat.not_even_iff_odd.mpr ho]
    rw [h]
    exact (Matrix.posSemidef_is_closed.preimage c1).inter (Matrix.posSemidef_is_closed.preimage cD)

/-- The entries `m_0, …, m_d` of a point of the cone are integrals of powers for a measure that
lives on `[0, 1]`, where every power is integrable. -/
private theorem khh_measure {d : ℕ} {m : ℕ → ℝ} (hm : m ∈ khh d) :
    ∃ μ : Measure ℝ, (∀ᵐ ρ ∂μ, ρ ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ j : ℕ, Integrable (fun ρ : ℝ => ρ ^ j) μ) ∧ ∀ k ≤ d, m k = ∫ ρ, ρ ^ k ∂μ := by
  obtain ⟨μ, hf, h0, hm⟩ := (thm_2_3_3_characterization_proof m d).mp hm
  have hae : ∀ᵐ ρ ∂μ, ρ ∈ Set.Icc (0 : ℝ) 1 := ae_iff.mpr h0
  exact ⟨μ, hae, fun j => Integrable.of_bound (by fun_prop) 1 (hae.mono fun ρ hρ => by
    rw [norm_pow, Real.norm_of_nonneg hρ.1]
    exact pow_le_one₀ hρ.1 hρ.2), hm⟩

/-- The entries `m_0, …, m_d` of a point of the cone lie between `0` and `m_0`. -/
private theorem khh_bounds {d : ℕ} {m : ℕ → ℝ} (hm : m ∈ khh d) {k : ℕ} (hk : k ≤ d) :
    0 ≤ m k ∧ m k ≤ m 0 := by
  obtain ⟨μ, hae, hint, hm⟩ := khh_measure hm
  rw [hm k hk, hm 0 (Nat.zero_le _)]
  exact ⟨integral_nonneg_of_ae (hae.mono fun ρ hρ => pow_nonneg hρ.1 k),
    integral_mono_ae (hint k) (hint 0)
      (hae.mono fun ρ hρ => by simpa using pow_le_one₀ hρ.1 hρ.2)⟩

/-- A polynomial that is nonnegative on `[0, 1]` is nonnegative on the cone. -/
private theorem dual_nonneg {d : ℕ} {y m : ℕ → ℝ}
    (hy : ∀ ρ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ∑ k ∈ Finset.range (d + 1), y k * ρ ^ k)
    (hm : m ∈ khh d) : 0 ≤ ∑ k ∈ Finset.range (d + 1), y k * m k := by
  obtain ⟨μ, hae, hint, hm⟩ := khh_measure hm
  have he : ∑ k ∈ Finset.range (d + 1), y k * m k =
      ∫ ρ, ∑ k ∈ Finset.range (d + 1), y k * ρ ^ k ∂μ := by
    rw [integral_finsetSum _ fun k _ => (hint k).const_mul (y k)]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [integral_const_mul, hm k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  rw [he]
  exact integral_nonneg_of_ae (hae.mono hy)

/-- A sum over the observed moments is a sum over all moments if the coefficients vanish outside. -/
private theorem sum_observed {d : ℕ} {I : Finset ℕ} (hI : ∀ i ∈ I, i ≤ d) {y : ℕ → ℝ}
    (hy : ∀ i, i ∉ I → y i = 0) (m : ℕ → ℝ) :
    ∑ i : I, y i * m i = ∑ k ∈ Finset.range (d + 1), y k * m k := by
  rw [Finset.sum_coe_sort I fun i => y i * m i]
  refine Finset.sum_subset (fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (hI i hi))) ?_
  intro i _ hi
  rw [hy i hi, zero_mul]

/-! ### The uniform measure lies in the interior -/

/-- The Gram matrix of the monomials with a weight that is positive on `(0, 1)` is positive
definite: its quadratic form is the integral of the weight times the square of a polynomial, and a
nonzero polynomial has finitely many roots. -/
private theorem weighted_gram_posDef {n : ℕ} (w : ℝ → ℝ) (hw : Continuous w)
    (h0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w x) (h1 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < w x)
    (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : ∀ i j, H i j = ∫ x in (0 : ℝ)..1, w x * x ^ (i.val + j.val)) : H.PosDef := by
  refine .of_dotProduct_mulVec_pos (by ext i j; simp [hH, add_comm]) fun v hv => ?_
  have hexp : ∀ x : ℝ, w x * (∑ i, v i * x ^ i.val) ^ 2 =
      ∑ i, ∑ j, v i * v j * (w x * x ^ (i.val + j.val)) := by
    intro x
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]
    ring
  have hform : star v ⬝ᵥ (H *ᵥ v) = ∫ x in (0 : ℝ)..1, w x * (∑ i, v i * x ^ i.val) ^ 2 := by
    simp_rw [hexp]
    rw [intervalIntegral.integral_finsetSum fun i _ =>
      Continuous.intervalIntegrable (by fun_prop) _ _]
    simp only [star_trivial, dotProduct, mulVec]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum fun j _ =>
      Continuous.intervalIntegrable (by fun_prop) _ _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul, hH]
    ring
  obtain ⟨c, hc, hne⟩ : ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∑ i, v i * c ^ i.val ≠ 0 := by
    by_contra! hall
    have hp : (∑ i, Polynomial.C (v i) * Polynomial.X ^ i.val : Polynomial ℝ) = 0 :=
      Polynomial.eq_zero_of_infinite_isRoot _ ((Set.Ioo_infinite one_pos).mono fun x hx => by
        simp [Polynomial.IsRoot, Polynomial.eval_finsetSum, hall x hx])
    refine hv (funext fun i => ?_)
    have hi := congrArg (fun p => Polynomial.coeff p i.val) hp
    simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Fin.val_inj] using hi
  rw [hform]
  refine intervalIntegral.integral_pos one_pos (by fun_prop)
    (fun x hx => mul_nonneg (h0 x ⟨hx.1.le, hx.2⟩) (sq_nonneg _))
    ⟨c, ⟨hc.1.le, hc.2.le⟩, mul_pos (h1 c hc) (by positivity)⟩

private theorem integral_moment (n : ℕ) : ∫ x in (0 : ℝ)..1, x ^ n = 1 / ((n : ℝ) + 1) := by
  rw [integral_pow]
  simp

/-- The four matrices of the moments `1/(k+1)` are positive definite. -/
private theorem uniform_posDef (K : ℕ) :
    let m : ℕ → ℝ := fun k => 1 / (k + 1)
    (hankel0 m K).PosDef ∧ (hankelL m K).PosDef ∧ (hankel1 m K).PosDef ∧ (hankelD m K).PosDef := by
  intro m
  have hm : ∀ n : ℕ, m n = ∫ x in (0 : ℝ)..1, x ^ n := fun n => (integral_moment n).symm
  have hi : ∀ n : ℕ, IntervalIntegrable (fun x : ℝ => x ^ n) volume 0 1 := fun n =>
    Continuous.intervalIntegrable (by fun_prop) _ _
  refine ⟨weighted_gram_posDef (fun _ => 1) (by fun_prop) (by simp) (by simp) _ fun i j => ?_,
    weighted_gram_posDef (fun x => x * (1 - x)) (by fun_prop)
      (fun x hx => mul_nonneg hx.1 (sub_nonneg.mpr hx.2))
      (fun x hx => mul_pos hx.1 (sub_pos.mpr hx.2)) _ fun i j => ?_,
    weighted_gram_posDef (fun x => x) (by fun_prop) (fun x hx => hx.1) (fun x hx => hx.1) _
      fun i j => ?_,
    weighted_gram_posDef (fun x => 1 - x) (by fun_prop) (fun x hx => sub_nonneg.mpr hx.2)
      (fun x hx => sub_pos.mpr hx.2) _ fun i j => ?_⟩
  · simp only [hankel0, Matrix.of_apply, hm, one_mul]
  · simp only [hankelL, Matrix.of_apply, hm]
    rw [← intervalIntegral.integral_sub (hi _) (hi _)]
    exact intervalIntegral.integral_congr fun x _ => by ring
  · simp only [hankel1, Matrix.of_apply, hm]
    exact intervalIntegral.integral_congr fun x _ => by ring
  · simp only [hankelD, Matrix.of_apply, hm]
    rw [← intervalIntegral.integral_sub (hi _) (hi _)]
    exact intervalIntegral.integral_congr fun x _ => by ring

/-- Positive definiteness is an open condition: the quadratic form is positive on the compact unit
sphere, hence also for all matrices nearby. -/
private theorem eventually_posSemidef {T : Type*} [TopologicalSpace T] {n : ℕ}
    (H : T → Matrix (Fin n) (Fin n) ℝ) (hc : Continuous H) (hs : ∀ t, (H t).IsHermitian) (t0 : T)
    (h0 : (H t0).PosDef) : ∀ᶠ t in 𝓝 t0, (H t).PosSemidef := by
  have hq : Continuous fun p : T × (Fin n → ℝ) => p.2 ⬝ᵥ (H p.1 *ᵥ p.2) :=
    continuous_snd.dotProduct ((hc.comp continuous_fst).matrix_mulVec continuous_snd)
  have key := (isCompact_sphere (0 : Fin n → ℝ) 1).eventually_forall_of_forall_eventually
    (x₀ := t0) (P := fun t v => 0 < v ⬝ᵥ (H t *ᵥ v)) fun v hv =>
      hq.continuousAt.eventually_const_lt (by
        have hv0 : v ≠ 0 := by
          rintro rfl
          simp at hv
        simpa using h0.dotProduct_mulVec_pos hv0)
  filter_upwards [key] with t ht
  refine .of_dotProduct_mulVec_nonneg (hs t) fun v => ?_
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hpos := ht (‖v‖⁻¹ • v) (by simp [norm_smul, hn.ne'])
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hpos
  rw [star_trivial]
  have hin := inv_pos.mpr hn
  exact ((mul_pos_iff_of_pos_left hin).mp ((mul_pos_iff_of_pos_left hin).mp hpos)).le

private theorem hankel_symm (m : ℕ → ℝ) (K : ℕ) :
    (hankel0 m K).IsHermitian ∧ (hankelL m K).IsHermitian ∧ (hankel1 m K).IsHermitian ∧
      (hankelD m K).IsHermitian := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;>
    simp [hankel0, hankelL, hankel1, hankelD, add_comm i.val j.val]

/-- A sequence whose four matrices are positive definite lies in the interior of the cone. -/
private theorem mem_interior_khh (d : ℕ) (m : ℕ → ℝ)
    (h : ∀ K, (hankel0 m K).PosDef ∧ (hankelL m K).PosDef ∧ (hankel1 m K).PosDef ∧
      (hankelD m K).PosDef) : m ∈ interior (khh d) := by
  obtain ⟨c0, cL, c1, cD⟩ := continuous_hankel (d / 2)
  obtain ⟨p0, pL, p1, pD⟩ := h (d / 2)
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [eventually_posSemidef _ c0 (fun t => (hankel_symm t _).1) m p0,
    eventually_posSemidef _ cL (fun t => (hankel_symm t _).2.1) m pL,
    eventually_posSemidef _ c1 (fun t => (hankel_symm t _).2.2.1) m p1,
    eventually_posSemidef _ cD (fun t => (hankel_symm t _).2.2.2) m pD] with t h0 hL h1 hD
  exact ⟨fun _ => ⟨h0, hL⟩, fun _ => ⟨h1, hD⟩⟩

/-! ### The objective -/

/-- The observed moments of a sequence. -/
private def obs (I : Finset ℕ) : (ℕ → ℝ) →ₗ[ℝ] (I → ℝ) := LinearMap.funLeft ℝ ℝ fun i : I => (i : ℕ)

private theorem objHH_nonneg (I : Finset ℕ) (Sig : Matrix I I ℝ) (mhat : I → ℝ) (m : ℕ → ℝ) :
    0 ≤ objHH I Sig mhat m := Real.sqrt_nonneg _

private theorem zHH_le {d : ℕ} (I : Finset ℕ) (Sig : Matrix I I ℝ) (mhat : I → ℝ) {m : ℕ → ℝ}
    (hm : m ∈ khh d) : zHH d I Sig mhat ≤ objHH I Sig mhat m :=
  ciInf_le (f := fun m : khh d => objHH I Sig mhat m)
    ⟨0, Set.forall_mem_range.mpr fun _ => objHH_nonneg _ _ _ _⟩ ⟨m, hm⟩

private theorem continuous_objHH (I : Finset ℕ) (Sig : Matrix I I ℝ) (hSig : Sig.PosDef)
    (mhat : I → ℝ) : Continuous (objHH I Sig mhat) :=
  (mahal_basic Sig hSig).1.comp
    (continuous_pi fun i => (continuous_apply (i : ℕ)).sub continuous_const)

/-- With the bound `m_0 ≤ R` the program has a minimum: the entries after `m_d` can be replaced by
zero, and then all entries lie in `[0, R]`, so the feasible set is compact. -/
private theorem exists_min_bounded (d : ℕ) (I : Finset ℕ) (hI : ∀ i ∈ I, i ≤ d) (Sig : Matrix I I ℝ)
    (hSig : Sig.PosDef) (mhat : I → ℝ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ m ∈ khh d, m 0 ≤ R ∧
      ∀ m' ∈ khh d, m' 0 ≤ R → objHH I Sig mhat m ≤ objHH I Sig mhat m' := by
  let B : ℕ → Set ℝ := fun k => if k ≤ d then Set.Icc 0 R else {0}
  let T : Set (ℕ → ℝ) := (khh d ∩ {m | m 0 ≤ R}) ∩ Set.univ.pi B
  have hB : ∀ k, IsCompact (B k) := fun k => by
    by_cases hk : k ≤ d
    · simpa only [B, hk, ite_true] using! isCompact_Icc
    · simpa only [B, hk, ite_false] using! isCompact_singleton
  have hT : IsCompact T := (isCompact_univ_pi hB).inter_left
    ((isClosed_khh d).inter (isClosed_le (continuous_apply 0) continuous_const))
  have hz : (0 : ℕ → ℝ) ∈ T := by
    refine ⟨⟨zero_mem_khh d, hR⟩, fun k _ => ?_⟩
    by_cases hk : k ≤ d <;> simp [B, hk, hR]
  obtain ⟨m, hm, hmin⟩ := hT.exists_isMinOn ⟨0, hz⟩ (continuous_objHH I Sig hSig mhat).continuousOn
  refine ⟨m, hm.1.1, hm.1.2, fun m' hm' hR' => ?_⟩
  let t : ℕ → ℝ := fun k => if k ≤ d then m' k else 0
  have htk : ∀ k ≤ d, m' k = t k := fun k hk => by simp [t, hk]
  have ht : t ∈ T := by
    refine ⟨⟨khh_congr htk hm', (htk 0 (Nat.zero_le d)).symm.trans_le hR'⟩, fun k _ => ?_⟩
    by_cases hk : k ≤ d
    · have hb := khh_bounds hm' hk
      simpa [B, t, hk] using ⟨hb.1, hb.2.trans hR'⟩
    · simp [B, t, hk]
  have he : objHH I Sig mhat m' = objHH I Sig mhat t := by
    unfold objHH
    congr 1
    funext i
    rw [htk i (hI i i.2)]
  rw [he]
  exact hmin ht

/-! ### Two observed moments without `m_0` -/

/-- The quadratic form of `H_0` at the vector `(1, t)`. -/
private theorem khh_two_form {m : ℕ → ℝ} (hm : m ∈ khh 2) (t : ℝ) :
    0 ≤ m 0 + 2 * t * m 1 + t ^ 2 * m 2 := by
  have h := (hm.1 (by decide)).1.dotProduct_mulVec_nonneg ![1, t]
  simp [hankel0, dotProduct, mulVec, Fin.sum_univ_two] at h
  linarith

/-- No point of the cone has `m_1 = 1` and `m_2 = 0`. -/
private theorem khh_two_ne {m : ℕ → ℝ} (hm : m ∈ khh 2) (h1 : m 1 = 1) (h2 : m 2 = 0) : False := by
  have h := khh_two_form hm (-(m 0 + 1) / 2)
  rw [h1, h2] at h
  linarith

/-- The target `(1, 0)`. -/
private def target : ({1, 2} : Finset ℕ) → ℝ := fun i => if (i : ℕ) = 1 then 1 else 0
/-- The direction `(0, 1)`. -/
private def direction : ({1, 2} : Finset ℕ) → ℝ := fun i => if (i : ℕ) = 1 then 0 else 1

/-- The mass `n + 1` at the point `1 / (n + 1)` has `m_1 = 1` and `m_2 = 1 / (n + 1)`. -/
private theorem exists_escape (n : ℕ) :
    ∃ m ∈ khh 2, obs {1, 2} m = target + (1 / ((n : ℝ) + 1)) • direction := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  refine ⟨((n : ℝ) + 1) • fun k => (1 / ((n : ℝ) + 1)) ^ k, khh_smul hn.le (pow_mem_khh 2
    ⟨by positivity, by rw [div_le_one hn]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]⟩), ?_⟩
  funext i
  obtain ⟨i, hi⟩ := i
  rcases (by simpa using hi : i = 1 ∨ i = 2) with rfl | rfl
  · simp [obs, LinearMap.funLeft_apply, target, direction, hn.ne']
  · simp only [obs, LinearMap.funLeft_apply, target, direction, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul]
    norm_num
    field_simp

private theorem target_not_mem : target ∉ obs {1, 2} '' khh 2 := by
  rintro ⟨m, hm, he⟩
  have h1 := congrFun he ⟨1, by simp⟩
  have h2 := congrFun he ⟨2, by simp⟩
  simp [obs, LinearMap.funLeft_apply, target] at h1 h2
  exact khh_two_ne hm h1 h2

/-! ### Duality -/

/-- The infimum of the program is the distance to the projection of the cone. -/
private theorem zHH_eq_image (d : ℕ) (I : Finset ℕ) (Sig : Matrix I I ℝ) (mhat : I → ℝ) :
    ⨅ x : obs I '' khh d, mahal Sig (x.1 - mhat) = zHH d I Sig mhat := by
  have hs : Function.Surjective fun m : khh d =>
      (⟨obs I m, Set.mem_image_of_mem _ m.2⟩ : obs I '' khh d) := by
    rintro ⟨_, m, hm, rfl⟩
    exact ⟨⟨m, hm⟩, rfl⟩
  exact (hs.iInf_comp fun x : obs I '' khh d => mahal Sig (x.1 - mhat)).symm

/-- The dual feasible vectors of the two programs agree after extension by zero. -/
private theorem dual_set_eq (d : ℕ) (I : Finset ℕ) (hI : ∀ i ∈ I, i ≤ d) (Sig : Matrix I I ℝ)
    (mhat : I → ℝ) :
    {r : ℝ | ∃ y : ℕ → ℝ, (∀ i, i ∉ I → y i = 0) ∧
      (∀ ρ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ∑ k ∈ Finset.range (d + 1), y k * ρ ^ k) ∧
      dualNorm Sig (fun i : I => y i) ≤ 1 ∧ r = -∑ i : I, y i * mhat i} =
    {r : ℝ | ∃ y : I → ℝ, (∀ x ∈ obs I '' khh d, 0 ≤ y ⬝ᵥ x) ∧ dualNorm Sig y ≤ 1 ∧
      r = -(y ⬝ᵥ mhat)} := by
  ext r
  constructor
  · rintro ⟨y, h0, hp, hn, hr⟩
    refine ⟨fun i => y i, ?_, hn, hr⟩
    rintro _ ⟨m, hm, rfl⟩
    exact (dual_nonneg hp hm).trans_eq (sum_observed hI h0 m).symm
  · rintro ⟨y, hK, hn, hr⟩
    let e : ℕ → ℝ := fun k => if h : k ∈ I then y ⟨k, h⟩ else 0
    have he0 : ∀ i, i ∉ I → e i = 0 := fun i hi => by simp [e, hi]
    have he : (fun i : I => e i) = y := funext fun i => by simp [e]
    refine ⟨e, he0, fun ρ hρ => ?_, by rwa [he], ?_⟩
    · rw [← sum_observed hI he0 fun k => ρ ^ k]
      have h := hK _ (Set.mem_image_of_mem _ (pow_mem_khh d hρ))
      rw [← he] at h
      exact h
    · rw [hr, ← he]
      rfl

end MomentProgram

open MomentProgram

/-- **Theorem 2.3(4)**, convexity and Slater interior: `𝒦_HH` is a convex cone, the objective is
convex, and the moments `1/(k+1)` of the uniform measure satisfy both inequalities strictly and lie
in the interior of `𝒦_HH`. -/
theorem thm_2_3_4_convex_slater_proof (d : ℕ) (I : Finset ℕ) (Sig : Matrix I I ℝ) (hSig : Sig.PosDef)
    (mhat : I → ℝ) :
    Convex ℝ (khh d) ∧ (∀ c : ℝ, 0 ≤ c → ∀ m ∈ khh d, c • m ∈ khh d) ∧
    ConvexOn ℝ (khh d) (objHH I Sig mhat) ∧
    (let m : ℕ → ℝ := fun k => 1 / (k + 1)
     (∀ K, (hankel0 m K).PosDef ∧ (hankelL m K).PosDef ∧ (hankel1 m K).PosDef ∧
       (hankelD m K).PosDef) ∧ m ∈ interior (khh d)) := by
  refine ⟨convex_khh d, fun c hc m hm => khh_smul hc hm, ?_, fun K => uniform_posDef K,
    mem_interior_khh d _ fun K => uniform_posDef K⟩
  exact ((convexOn_mahal Sig hSig mhat).comp_linearMap (obs I)).subset (Set.subset_univ _)
    (convex_khh d)

/-- **Theorem 2.3(4)**, attainment: if `m_0` is observed, then the infimum `z_HH` is attained, and
if `m_0 ≤ R` is required, then the program has a minimum for every set of observed moments. -/
theorem thm_2_3_4_attained_proof (d : ℕ) (I : Finset ℕ) (hI : ∀ i ∈ I, i ≤ d) (Sig : Matrix I I ℝ)
    (hSig : Sig.PosDef) (mhat : I → ℝ) :
    (0 ∈ I → ∃ m ∈ khh d, objHH I Sig mhat m = zHH d I Sig mhat ∧
      ∀ m' ∈ khh d, objHH I Sig mhat m ≤ objHH I Sig mhat m') ∧
    ∀ R : ℝ, 0 ≤ R → ∃ m ∈ khh d, m 0 ≤ R ∧
      ∀ m' ∈ khh d, m' 0 ≤ R → objHH I Sig mhat m ≤ objHH I Sig mhat m' := by
  refine ⟨fun h0 => ?_, exists_min_bounded d I hI Sig hSig mhat⟩
  obtain ⟨-, -, -, -, -, B, hB, hbound⟩ := mahal_basic Sig hSig
  have hb : ∀ m, m 0 ≤ mhat ⟨0, h0⟩ + B * objHH I Sig mhat m := fun m => by
    have h := (le_abs_self _).trans (hbound (fun i => m i - mhat i) ⟨0, h0⟩)
    exact sub_le_iff_le_add'.mp h
  -- outside of the compact part the objective is larger than at `m = 0`
  obtain ⟨m, hm, -, hmin⟩ := exists_min_bounded d I hI Sig hSig mhat
    (max 0 (mhat ⟨0, h0⟩ + B * objHH I Sig mhat 0)) (le_max_left _ _)
  have hall : ∀ m' ∈ khh d, objHH I Sig mhat m ≤ objHH I Sig mhat m' := by
    intro m' hm'
    by_cases hR : m' 0 ≤ max 0 (mhat ⟨0, h0⟩ + B * objHH I Sig mhat 0)
    · exact hmin m' hm' hR
    · have h1 := (le_max_right _ _).trans_lt (not_le.mp hR)
      have h2 : B * objHH I Sig mhat 0 < B * objHH I Sig mhat m' := by linarith [hb m']
      exact (hmin 0 (zero_mem_khh d) (le_max_left _ _)).trans (lt_of_mul_lt_mul_left h2 hB.le).le
  have : Nonempty (khh d) := ⟨⟨0, zero_mem_khh d⟩⟩
  exact ⟨m, hm, le_antisymm (le_ciInf fun m' => hall m' m'.2) (zHH_le I Sig mhat hm), hall⟩

/-- **Theorem 2.3(4)**, without `m_0`: for `d = 2` with `m_1, m_2` observed, the projection of
`𝒦_HH` is not closed, and for `m̂ = (1, 0)`, `Σ = I` the infimum is `0` and is not attained. -/
theorem thm_2_3_4_not_attained_proof :
    ¬ IsClosed ((fun (m : ℕ → ℝ) (i : ({1, 2} : Finset ℕ)) => m i) '' khh 2) ∧
    (let mhat : ({1, 2} : Finset ℕ) → ℝ := fun i => if (i : ℕ) = 1 then 1 else 0
     zHH 2 {1, 2} 1 mhat = 0 ∧ ∀ m ∈ khh 2, 0 < objHH {1, 2} 1 mhat m) := by
  have hlim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  choose s hs hobs using exists_escape
  constructor
  · intro hcl
    have ht : Tendsto (fun n : ℕ => target + (1 / ((n : ℝ) + 1)) • direction) atTop (𝓝 target) := by
      simpa using tendsto_const_nhds.add (hlim.smul_const direction)
    exact target_not_mem (hcl.mem_of_tendsto ht
      (Eventually.of_forall fun n => ⟨s n, hs n, hobs n⟩))
  · obtain ⟨-, hnn, hzero, hhom, -⟩ :=
      mahal_basic (1 : Matrix ({1, 2} : Finset ℕ) ({1, 2} : Finset ℕ) ℝ) PosDef.one
    have : Nonempty (khh 2) := ⟨⟨0, zero_mem_khh 2⟩⟩
    refine ⟨le_antisymm ?_ (le_ciInf fun m => objHH_nonneg _ _ _ _), fun m hm => ?_⟩
    · have hle : ∀ n : ℕ, zHH 2 {1, 2} 1 target ≤ 1 / ((n : ℝ) + 1) * mahal 1 direction := by
        intro n
        refine (zHH_le _ _ _ (hs n)).trans_eq ?_
        have he : (fun i : ({1, 2} : Finset ℕ) => s n i - target i) =
            (1 / ((n : ℝ) + 1)) • direction := by
          rw [← add_sub_cancel_left target ((1 / ((n : ℝ) + 1)) • direction), ← hobs n]
          rfl
        rw [objHH, he, hhom, abs_of_nonneg (by positivity)]
      have h0 := hlim.mul_const (mahal 1 direction)
      rw [zero_mul] at h0
      exact ge_of_tendsto' h0 hle
    · refine (objHH_nonneg _ _ _ _).lt_of_ne' fun h => target_not_mem ⟨m, hm, ?_⟩
      exact sub_eq_zero.mp ((hzero _).mp h)

/-- **Theorem 2.3(4)**, strong duality: `z_HH` is the largest value of `−∑_i y_i m̂_i` over the
vectors `y` that vanish outside the observed moments, have `∑_k y_k ρ^k ≥ 0` on `[0, 1]` and
`‖Σ^{1/2} y‖₂ ≤ 1`. The largest value is attained. -/
theorem thm_2_3_4_duality_proof (d : ℕ) (I : Finset ℕ) (hI : ∀ i ∈ I, i ≤ d) (Sig : Matrix I I ℝ)
    (hSig : Sig.PosDef) (mhat : I → ℝ) :
    IsGreatest {r : ℝ | ∃ y : ℕ → ℝ, (∀ i, i ∉ I → y i = 0) ∧
      (∀ ρ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ∑ k ∈ Finset.range (d + 1), y k * ρ ^ k) ∧
      dualNorm Sig (fun i : I => y i) ≤ 1 ∧ r = -∑ i : I, y i * mhat i} (zHH d I Sig mhat) := by
  rw [dual_set_eq d I hI Sig mhat, ← zHH_eq_image]
  refine cone_duality Sig hSig _ ((convex_khh d).linear_image (obs I))
    ⟨0, zero_mem_khh d, map_zero _⟩ ?_ mhat
  rintro c hc _ ⟨m, hm, rfl⟩
  exact ⟨c • m, khh_smul hc hm, map_smul _ _ _⟩

/-- **Theorem 2.3(4)**, the certificate. If `z_HH > z ≥ 0`, then there is a vector `y`, zero outside
the observed moments, with `∑_k y_k ρ^k ≥ 0` on `[0, 1]` and
`∑_i y_i m̂_i < −z ‖Σ^{1/2} y‖₂`. It is nonnegative on `𝒦_HH` and negative on the whole ellipsoid of
radius `z`, so no reversible chain, at any step `h > 0` and any cutoff `n₀ ≥ 1`, has its run
sequence in that ellipsoid. -/
theorem thm_2_3_4_certificate_proof (d : ℕ) (I : Finset ℕ) (hI : ∀ i ∈ I, i ≤ d) (Sig : Matrix I I ℝ)
    (hSig : Sig.PosDef) (mhat : I → ℝ) (z : ℝ) (hz : 0 ≤ z) (hzz : z < zHH d I Sig mhat) :
    (∃ y : ℕ → ℝ, (∀ i, i ∉ I → y i = 0) ∧
      (∀ ρ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ∑ k ∈ Finset.range (d + 1), y k * ρ ^ k) ∧
      ∑ i : I, y i * mhat i < -(z * dualNorm Sig (fun i : I => y i)) ∧
      (∀ m ∈ khh d, 0 ≤ ∑ i : I, y i * m i) ∧
      ∀ m : ℕ → ℝ, objHH I Sig mhat m ≤ z → ∑ i : I, y i * m i < 0) ∧
    ∀ (O C : Type u) [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C] [Nonempty O]
      [Nonempty C] (X : ReversibleCTMC O C) (h : ℝ) (n0 : ℕ), 0 < h → 1 ≤ n0 →
        z < objHH I Sig mhat (X.mO h n0) := by
  refine ⟨?_, fun O C _ _ _ _ _ _ X h n0 hh hn0 =>
    hzz.trans_le (zHH_le I Sig mhat (X.thm_2_3_3_chain_proof h hh n0 hn0 d))⟩
  obtain ⟨y, h0, hp, hn, hr⟩ := (thm_2_3_4_duality_proof d I hI Sig hSig mhat).1
  have hlt : ∑ i : I, y i * mhat i < -(z * dualNorm Sig (fun i : I => y i)) := by
    have h1 := mul_le_mul_of_nonneg_left hn hz
    linarith
  refine ⟨y, h0, hp, hlt, fun m hm => ?_, fun m hm => ?_⟩
  · exact (dual_nonneg hp hm).trans_eq (sum_observed hI h0 m).symm
  · have h1 := (le_abs_self _).trans (dotProduct_le_dualNorm_mul_mahal Sig hSig
      (fun i : I => y i) fun i => m i - mhat i)
    have h2 : (fun i : I => y i) ⬝ᵥ (fun i : I => m i - mhat i) =
        ∑ i : I, y i * m i - ∑ i : I, y i * mhat i := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => mul_sub _ _ _
    have h3 := mul_le_mul_of_nonneg_left hm (Real.sqrt_nonneg _ : 0 ≤ dualNorm Sig fun i : I => y i)
    have h4 : dualNorm Sig (fun i : I => y i) * mahal Sig (fun i : I => m i - mhat i) ≤
        dualNorm Sig (fun i : I => y i) * z := h3
    rw [h2] at h1
    linarith [mul_comm z (dualNorm Sig fun i : I => y i)]

end GatingSDP
