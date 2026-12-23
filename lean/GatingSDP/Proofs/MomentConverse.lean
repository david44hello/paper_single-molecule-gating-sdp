-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Defs.Formulas
public import GatingSDP.Proofs.Examples
public import GatingSDP.Proofs.SumsOfSquares

/-!
# The truncated Hausdorff moment theorem
-/

@[expose] public section

namespace GatingSDP

open Matrix MeasureTheory ProbabilityTheory Asymptotics Filter Topology

universe u

namespace MomentConverse

open Polynomial

/-! ## Convex hulls of compact sets -/

/-- The weight vectors of convex combinations of `N` points. -/
def weights (N : ℕ) : Set (Fin N → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

/-- The weight vectors form a closed subset of the cube `[0, 1] ^ N`, hence a compact set. -/
theorem isCompact_weights(N : ℕ) : IsCompact (weights N) := by
  refine (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    ?_ fun w hw i _ => ⟨hw.1 i, ?_⟩
  · have hnonneg : IsClosed {w : Fin N → ℝ | ∀ i, 0 ≤ w i} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    exact hnonneg.inter (isClosed_eq (by fun_prop) continuous_const)
  · exact (Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)).trans_eq hw.2

/-- In a finite-dimensional space the convex hull of a compact set is compact: every point of the
hull is a convex combination of at most `dim + 1` points of the set, and for each number `N` of
points the combinations form a continuous image of a compact set. -/
theorem isCompact_convexHull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  let comb (N : ℕ) : (Fin N → ℝ) × (Fin N → E) → E := fun q => ∑ i, q.1 i • q.2 i
  have hcomp (N : ℕ) :
      IsCompact (comb N '' (weights N ×ˢ Set.pi Set.univ fun _ => s)) :=
    ((isCompact_weights N).prod (isCompact_univ_pi fun _ => hs)).image
      (by fun_prop)
  have heq : convexHull ℝ s = ⋃ N ∈ Finset.range (Module.finrank ℝ E + 2),
      comb N '' (weights N ×ˢ Set.pi Set.univ fun _ => s) := by
    apply Set.Subset.antisymm
    · intro v hv
      obtain ⟨ι, hι, z, w, hz, hind, hw, hsum, hv⟩ := eq_pos_convex_span_of_mem_convexHull hv
      have hcard := hind.card_le_finrank_succ
      have hle := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
      let e := (Fintype.equivFin ι).symm
      refine Set.mem_biUnion (x := Fintype.card ι)
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) ⟨(w ∘ e, z ∘ e), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · exact fun i => (hw _).le
      · exact (e.sum_comp w).trans hsum
      · exact fun i _ => hz ⟨e i, rfl⟩
      · exact (e.sum_comp fun i => w i • z i).trans hv
    · refine Set.iUnion₂_subset fun N _ => ?_
      rintro _ ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩
      exact (convex_convexHull ℝ s).sum_mem (fun i _ => hw.1 i) hw.2
        fun i _ => subset_convexHull ℝ s (hz i (Set.mem_univ i))
  rw [heq]
  exact (Finset.range _).isCompact_biUnion fun N _ => hcomp N

/-! ## The moment functional on polynomials -/

/-- The linear functional on polynomials with `x ^ k ↦ m k`. -/
noncomputable def functional (m : ℕ → ℝ) : ℝ[X] →ₗ[ℝ] ℝ :=
  Polynomial.lsum fun k => m k • LinearMap.id

theorem functional_monomial (m : ℕ → ℝ) (k : ℕ) (a : ℝ) :
    functional m (monomial k a) = a * m k := by
  simp only [functional, Polynomial.lsum_apply]
  rw [sum_monomial_index _ _ (by simp)]
  simp [mul_comm]

/-- The functional on `x ^ r A(x) ^ 2` is a quadratic form in the coefficients of `A`. -/
theorem functional_sq (m : ℕ → ℝ) (A : ℝ[X]) (N : ℕ) (hA : A.natDegree < N) (r : ℕ) :
    functional m (X ^ r * A ^ 2) =
      ∑ i : Fin N, ∑ j : Fin N, A.coeff i * A.coeff j * m (i.val + j.val + r) := by
  have hsum : A = ∑ i : Fin N, monomial i.val (A.coeff i) :=
    (as_sum_range' A N hA).trans
      (Fin.sum_univ_eq_sum_range (fun i => monomial i (A.coeff i)) N).symm
  conv_lhs => rw [hsum]
  rw [sq, Finset.sum_mul_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [monomial_mul_monomial, X_pow_eq_monomial, monomial_mul_monomial, functional_monomial,
    one_mul, add_comm r]

/-- The quadratic form of a positive semidefinite matrix, written as a double sum. -/
theorem quadratic_nonneg{N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosSemidef)
    (v : Fin N → ℝ) : 0 ≤ ∑ i, ∑ j, v i * v j * M i j := by
  have h := (posSemidef_iff_dotProduct_mulVec.mp hM).2 v
  refine h.trans_eq ?_
  simp only [dotProduct, mulVec, star_trivial, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Under the Hausdorff inequalities of order `d` the functional is nonnegative on every polynomial
of degree at most `d` that is nonnegative on `[0, 1]`. -/
theorem functional_nonneg (m : ℕ → ℝ) (d : ℕ) (hm : HausdorffLMI m d) (p : ℝ[X])
    (hp : p.natDegree ≤ d) (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p.eval x) :
    0 ≤ functional m p := by
  rcases Nat.even_or_odd d with hd | hd
  · obtain ⟨h0, hL⟩ := hm.1 hd
    have hK : d = 2 * (d / 2) := (Nat.two_mul_div_two_of_even hd).symm
    obtain ⟨A, B, hA, hB, heq⟩ := interval_squares_even (d / 2) p (hK ▸ hp) h
    have heq' : p = ∑ i, X ^ 0 * A i ^ 2 + ∑ i, (X ^ 1 * B i ^ 2 - X ^ 2 * B i ^ 2) := by
      rw [heq]
      simp only [Fin.sum_univ_two]
      ring
    rw [heq', map_add, map_sum, map_sum]
    refine add_nonneg (Finset.sum_nonneg fun i _ => ?_) (Finset.sum_nonneg fun i _ => ?_)
    · rw [functional_sq m (A i) (d / 2 + 1) (Nat.lt_succ_of_le (hA i))]
      exact quadratic_nonneg h0 fun k => (A i).coeff k
    · rcases hB i with hB | hB
      · simp [hB]
      · rw [map_sub, functional_sq m (B i) (d / 2) hB, functional_sq m (B i) (d / 2) hB]
        simp only [← Finset.sum_sub_distrib, ← mul_sub]
        exact quadratic_nonneg hL fun k => (B i).coeff k
  · obtain ⟨h1, hD⟩ := hm.2 hd
    have hK : d = 2 * (d / 2) + 1 := (Nat.two_mul_div_two_add_one_of_odd hd).symm
    obtain ⟨A, B, hA, hB, heq⟩ := interval_squares_odd (d / 2) p (hK ▸ hp) h
    have heq' : p = ∑ i, X ^ 1 * A i ^ 2 + ∑ i, (X ^ 0 * B i ^ 2 - X ^ 1 * B i ^ 2) := by
      rw [heq]
      simp only [Fin.sum_univ_two]
      ring
    rw [heq', map_add, map_sum, map_sum]
    refine add_nonneg (Finset.sum_nonneg fun i _ => ?_) (Finset.sum_nonneg fun i _ => ?_)
    · rw [functional_sq m (A i) (d / 2 + 1) (Nat.lt_succ_of_le (hA i))]
      exact quadratic_nonneg h1 fun k => (A i).coeff k
    · rw [map_sub, functional_sq m (B i) (d / 2 + 1) (Nat.lt_succ_of_le (hB i)),
        functional_sq m (B i) (d / 2 + 1) (Nat.lt_succ_of_le (hB i))]
      simp only [← Finset.sum_sub_distrib, ← mul_sub]
      exact quadratic_nonneg hD fun k => (B i).coeff k

/-- The entries lie between `0` and `m 0`, because `0 ≤ x ^ k ≤ 1` on `[0, 1]`. -/
theorem entry_bounds (m : ℕ → ℝ) (d : ℕ) (hm : HausdorffLMI m d) (k : ℕ) (hk : k ≤ d) :
    0 ≤ m k ∧ m k ≤ m 0 := by
  have hlow := functional_nonneg m d hm (monomial k 1) ((natDegree_monomial_le _).trans hk)
    fun x hx => by simpa using pow_nonneg hx.1 k
  have hupp := functional_nonneg m d hm (monomial 0 1 - monomial k 1)
    ((natDegree_sub_le _ _).trans (max_le ((natDegree_monomial_le _).trans (Nat.zero_le d))
      ((natDegree_monomial_le _).trans hk)))
    fun x hx => by simpa using pow_le_one₀ hx.1 hx.2
  rw [functional_monomial] at hlow
  rw [map_sub, functional_monomial, functional_monomial] at hupp
  constructor <;> linarith

/-! ## The moment curve and the representing measure -/

/-- The moment curve `x ↦ (1, x, …, x ^ d)`. -/
def curve (d : ℕ) (x : ℝ) : Fin (d + 1) → ℝ := fun k => x ^ k.val

/-- If `m 0 > 0`, the normalized vector `(m 0, …, m d) / m 0` lies in the convex hull of the moment
curve over `[0, 1]`: a hyperplane that separates it from the hull would be a polynomial that is
nonnegative on `[0, 1]` and has a negative value under the functional. -/
theorem mem_convexHull_curve (m : ℕ → ℝ) (d : ℕ) (hm : HausdorffLMI m d) (h0 : 0 < m 0) :
    (fun k : Fin (d + 1) => m k / m 0) ∈ convexHull ℝ (curve d '' Set.Icc 0 1) := by
  by_contra hnot
  have hcurve : Continuous (curve d) := continuous_pi fun k => continuous_pow k.val
  have hclosed := (isCompact_convexHull
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image hcurve)).isClosed
  obtain ⟨f, u, hlt, hgt⟩ :=
    geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hclosed hnot
  let c : Fin (d + 1) → ℝ := fun k => f fun j => if k = j then 1 else 0
  have hf (v : Fin (d + 1) → ℝ) : f v = ∑ k, v k * c k :=
    LinearMap.pi_apply_eq_sum_univ (f : (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ) v
  let p : ℝ[X] := ∑ k : Fin (d + 1), monomial k.val (c k) - monomial 0 u
  have hdeg : p.natDegree ≤ d := by
    refine (natDegree_sub_le _ _).trans (max_le (natDegree_sum_le_of_forall_le _ _ fun k _ =>
      (natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp k.isLt))
      ((natDegree_monomial_le _).trans (Nat.zero_le d)))
  have hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p.eval x := by
    intro x hx
    have h := hgt _ (subset_convexHull ℝ _ ⟨x, hx, rfl⟩)
    rw [hf] at h
    have hev : p.eval x = ∑ k, curve d x k * c k - u := by
      simp [p, curve, eval_finsetSum, mul_comm]
    rw [hev]
    linarith
  have hval := functional_nonneg m d hm p hdeg hpos
  have hL : functional m p = m 0 * (f (fun k : Fin (d + 1) => m k / m 0) - u) := by
    rw [hf, map_sub, map_sum, functional_monomial, mul_sub, Finset.mul_sum, mul_comm u]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [functional_monomial]
    field_simp
  rw [hL] at hval
  linarith [nonneg_of_mul_nonneg_right hval h0]

/-- A nonnegative multiple of a point of the convex hull of the moment curve is the moment vector of
a finite sum of point masses in `[0, 1]`. -/
theorem exists_measure (d : ℕ) (t : ℝ) (ht : 0 ≤ t) (v : Fin (d + 1) → ℝ)
    (hv : v ∈ convexHull ℝ (curve d '' Set.Icc 0 1)) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
      ∀ k : Fin (d + 1), t * v k = ∫ ρ, ρ ^ k.val ∂μ := by
  obtain ⟨ι, hι, z, w, hz, -, hw, -, hv⟩ := eq_pos_convex_span_of_mem_convexHull hv
  choose x hx hxz using fun i => hz ⟨i, rfl⟩
  refine ⟨∑ i, ENNReal.ofReal (t * w i) • Measure.dirac (x i), ⟨?_⟩, ?_, fun k => ?_⟩
  · simp [Measure.finsetSum_apply, ENNReal.sum_lt_top]
  · simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Measure.dirac_apply' _ measurableSet_Icc.compl]
    simp [hx i]
  · rw [integral_finsetSum_measure fun i _ =>
      (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top, ← hv,
      Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (mul_nonneg ht (hw i).le),
      ← hxz i]
    simp [curve, mul_assoc]

/-- The Hausdorff inequalities of order `d` see only the entries `m 0, …, m d`. -/
theorem hausdorffLMI_congr (m m' : ℕ → ℝ) (d : ℕ) (h : ∀ k ≤ d, m k = m' k)
    (hm : HausdorffLMI m' d) : HausdorffLMI m d := by
  refine ⟨fun hd => ?_, fun hd => ?_⟩
  · have hK := Nat.two_mul_div_two_of_even hd
    obtain ⟨h0, hL⟩ := hm.1 hd
    constructor
    · convert h0 using 1
      ext i j
      exact h _ (by omega)
    · convert hL using 1
      ext i j
      simp only [hankelL, of_apply]
      rw [h _ (by omega), h _ (by omega)]
  · have hK := Nat.two_mul_div_two_add_one_of_odd hd
    obtain ⟨h1, hD⟩ := hm.2 hd
    constructor
    · convert h1 using 1
      ext i j
      exact h _ (by omega)
    · convert hD using 1
      ext i j
      simp only [hankelD, of_apply]
      rw [h _ (by omega), h _ (by omega)]

end MomentConverse

/-- **Theorem 2.3(3).** A sequence satisfies the Hausdorff inequalities of order `d` if and only if
its entries `m_0, …, m_d` are the moments of a finite measure on `[0, 1]`. -/
theorem thm_2_3_3_characterization_proof (m : ℕ → ℝ) (d : ℕ) :
    HausdorffLMI m d ↔ ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
      ∀ k ≤ d, m k = ∫ ρ, ρ ^ k ∂μ := by
  constructor
  · intro hm
    rcases (MomentConverse.entry_bounds m d hm 0 (Nat.zero_le d)).1.eq_or_lt with h0 | h0
    · refine ⟨0, inferInstance, by simp, fun k hk => ?_⟩
      have h := MomentConverse.entry_bounds m d hm k hk
      rw [integral_zero_measure]
      linarith
    · obtain ⟨μ, hfin, hμ, hmom⟩ := MomentConverse.exists_measure d (m 0) h0.le _
        (MomentConverse.mem_convexHull_curve m d hm h0)
      refine ⟨μ, hfin, hμ, fun k hk => ?_⟩
      rw [← hmom ⟨k, Nat.lt_succ_of_le hk⟩]
      field_simp
  · rintro ⟨μ, hfin, hμ, hmom⟩
    exact MomentConverse.hausdorffLMI_congr m _ d hmom (thm_2_3_3_necessity_proof μ hμ d)

/-- **Theorem 2.3(3)**, the second inequality of the even case cannot be left out: for
`(m_0, m_1, m_2) = (1, 0.5, 0.9)` the matrix `H_0` is positive semidefinite, but there is no measure
on `[0, 1]` with these moments. -/
theorem thm_2_3_3_localizer_proof (m : ℕ → ℝ) (h0 : m 0 = 1) (h1 : m 1 = 0.5) (h2 : m 2 = 0.9) :
    (hankel0 m 1).PosSemidef ∧ ¬ HausdorffLMI m 2 := by
  constructor
  · refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · ext i j
      simp [hankel0, add_comm]
    · have key (y : Fin 2 → ℝ) :
          0 ≤ ∑ i : Fin 2, y i * ∑ j : Fin 2, m (i.val + j.val) * y j := by
        simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, add_zero, zero_add,
          Nat.reduceAdd, h0, h1, h2]
        nlinarith [sq_nonneg (y 0 + y 1 / 2), sq_nonneg (y 1)]
      exact key x
  · intro h
    have hL := (h.1 (by decide)).2.diag_nonneg (i := (0 : Fin 1))
    norm_num [hankelL, h1, h2] at hL

end GatingSDP
