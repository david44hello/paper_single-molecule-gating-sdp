-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Proofs.Cylinders
public import GatingSDP.Proofs.Runs
public import GatingSDP.Proofs.Discrete
public import GatingSDP.Proofs.Stroboscopic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Laws, means and covariances of the runs of the frames
-/

@[expose] public section

namespace GatingSDP

open Matrix MeasureTheory ProbabilityTheory Asymptotics Filter Topology

universe u

/-! ## Series of matrices -/

section Series

variable {l m n q ι κ : Type*} [Fintype m] [Fintype n]

/-- The product of two convergent series of matrices, with a fixed matrix between them, is a
convergent double series. -/
private theorem hasSum_mul_mul {S : ι → Matrix l m ℝ} {T : κ → Matrix n q ℝ} {F : Matrix l m ℝ}
    {G : Matrix n q ℝ} (hS : HasSum S F) (hT : HasSum T G) (L : Matrix m n ℝ) :
    HasSum (fun i : ι × κ => S i.1 * L * T i.2) (F * L * G) := by
  have hS' (a : l) (c : m) : HasSum (fun i => S i a c) (F a c) :=
    Pi.hasSum.mp (Pi.hasSum.mp hS a) c
  have hT' (c : n) (b : q) : HasSum (fun i => T i c b) (G c b) :=
    Pi.hasSum.mp (Pi.hasSum.mp hT c) b
  refine Pi.hasSum.mpr fun a => Pi.hasSum.mpr fun b => ?_
  simp only [Matrix.mul_apply, Finset.sum_mul]
  refine hasSum_sum fun c _ => hasSum_sum fun d _ => ?_
  have hd := (hS' a d).mul (hT' c b)
    (summable_mul_of_summable_norm (hS' a d).summable.norm (hT' c b).summable.norm)
  simpa only [mul_right_comm] using hd.mul_right (L d c)

/-- A convergent series of matrices gives a convergent series of values of a bilinear form. -/
private theorem hasSum_form {S : ι → Matrix m n ℝ} {F : Matrix m n ℝ} (hS : HasSum S F)
    (u : m → ℝ) (v : n → ℝ) : HasSum (fun i => u ⬝ᵥ (S i *ᵥ v)) (u ⬝ᵥ (F *ᵥ v)) := by
  simp only [dotProduct, mulVec]
  exact hasSum_sum fun a _ => (hasSum_sum fun b _ =>
    (Pi.hasSum.mp (Pi.hasSum.mp hS a) b).mul_right _).mul_left _

variable [DecidableEq n]

/-- The geometric series of `z A` for a matrix `0 ≺ A ≺ 1` and `0 ≤ z ≤ 1`. -/
private theorem hasSum_geom {A : Matrix n n ℝ} (hA : A.PosDef) (hI : (1 - A).PosDef) {z : ℝ}
    (hz : 0 ≤ z ∧ z ≤ 1) : HasSum (fun i : ℕ => z ^ i • A ^ i) (1 - z • A)⁻¹ := by
  obtain ⟨U, r, hU, hm, hr⟩ := diagonal_contraction A hA hI
  have hleft : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  have hq (a : n) : 0 ≤ z * r a ∧ z * r a < 1 :=
    ⟨mul_nonneg hz.1 (hr a).1.le, (mul_le_of_le_one_left (hr a).1.le hz.2).trans_lt (hr a).2⟩
  have hzA : z • A = U * diagonal (fun a => z * r a) * Uᵀ := by
    rw [hm, ← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
    rfl
  have hpow (i : ℕ) : z ^ i • A ^ i = U * diagonal (fun a => (z * r a) ^ i) * Uᵀ := by
    rw [← smul_pow]
    induction i with
    | zero => simp only [pow_zero, diagonal_one, Matrix.mul_one, hleft]
    | succ i ih =>
      rw [pow_succ, ih, hzA]
      calc U * diagonal (fun a => (z * r a) ^ i) * Uᵀ * (U * diagonal (fun a => z * r a) * Uᵀ)
          = U * diagonal (fun a => (z * r a) ^ i) * (Uᵀ * U) * diagonal (fun a => z * r a) *
              Uᵀ := by simp only [Matrix.mul_assoc]
        _ = _ := by
          rw [hU, Matrix.mul_one, Matrix.mul_assoc U, diagonal_mul_diagonal]
          simp only [pow_succ]
  have hinv : (1 - z • A)⁻¹ = U * diagonal (fun a => (1 - z * r a)⁻¹) * Uᵀ := by
    refine Matrix.inv_eq_right_inv ?_
    have h1 : 1 - z • A = U * diagonal (fun a => 1 - z * r a) * Uᵀ := by
      rw [← diagonal_sub, diagonal_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hleft, hzA]
    calc (1 - z • A) * (U * diagonal (fun a => (1 - z * r a)⁻¹) * Uᵀ)
        = U * diagonal (fun a => 1 - z * r a) * (Uᵀ * U) *
            diagonal (fun a => (1 - z * r a)⁻¹) * Uᵀ := by rw [h1]; simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [hU, Matrix.mul_one, Matrix.mul_assoc U, diagonal_mul_diagonal]
        simp only [mul_inv_cancel₀ (sub_pos.mpr (hq _).2).ne', diagonal_one, Matrix.mul_one, hleft]
  rw [hinv]
  simp only [hpow]
  exact ((Pi.hasSum.mpr fun a =>
    hasSum_geometric_of_lt_one (hq a).1 (hq a).2).matrix_diagonal.mul_left U).mul_right Uᵀ

/-- The series of the powers of `A`, weighted by the masked probe. -/
private theorem hasSum_probe {A : Matrix n n ℝ} (hA : A.PosDef) (hI : (1 - A).PosDef) {z : ℝ}
    (hz : 0 ≤ z ∧ z ≤ 1) {n0 : ℕ} (hn0 : 1 ≤ n0) :
    HasSum (fun i : ℕ => probe n0 z (i + 1) • A ^ i) (A ^ (n0 - 1) * (1 - z • A)⁻¹) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn0
  refine ((add_left_injective d).hasSum_iff ?_).mp ?_
  · intro i hi
    have hlt : ¬ d + 1 ≤ i + 1 := fun hle => hi ⟨i - d, by dsimp only; omega⟩
    simp only [probe, hlt, ↓reduceIte, zero_smul]
  · rw [Nat.add_sub_cancel]
    convert (hasSum_geom hA hI hz).mul_left (A ^ d) using 1
    funext i
    have hle : d + 1 ≤ i + d + 1 := by omega
    have he : i + d + 1 - (d + 1) = i := by omega
    simp only [Function.comp_apply, probe, hle, ↓reduceIte, he, Matrix.mul_smul, ← pow_add,
      Nat.add_comm d i]

/-- The series of the powers of `A`. -/
private theorem hasSum_one {A : Matrix n n ℝ} (hA : A.PosDef) (hI : (1 - A).PosDef) :
    HasSum (fun i : ℕ => (1 : ℝ) • A ^ i) (1 - A)⁻¹ := by
  simpa only [one_pow, one_smul] using hasSum_geom hA hI ⟨zero_le_one, le_refl (1 : ℝ)⟩

/-- A weighted series of the powers of a symmetric matrix is symmetric. -/
private theorem series_symm {A F : Matrix n n ℝ} (hA : A.PosDef) {f : ℕ → ℝ}
    (hF : HasSum (fun i : ℕ => f i • A ^ i) F) : Fᵀ = F := by
  have hs : Aᵀ = A := by simpa only [conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  refine hF.matrix_transpose.unique ?_
  simpa only [transpose_smul, transpose_pow, hs] using hF

end Series

/-- The masked probe has values in `[0, 1]`. -/
private theorem probe_bound (n0 : ℕ) {z : ℝ} (hz : 0 ≤ z ∧ z ≤ 1) (n : ℕ) :
    |probe n0 z n| ≤ 1 := by
  unfold probe
  split_ifs
  · rw [abs_of_nonneg (pow_nonneg hz.1 _)]
    exact pow_le_one₀ hz.1 hz.2
  · simp only [abs_zero, zero_le_one]

/-! ## A random variable with a countable law of total mass one -/

section Law

variable {Ω α ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [Countable ι]
  {T : Ω → α} {S : ι → α} {p : ι → ℝ}

/-- The probabilities of disjoint events add up to the probability of their union. -/
private theorem hasSum_union {s : ι → Set Ω} (hm : ∀ i, MeasurableSet (s i))
    (hd : Pairwise (Function.onFun Disjoint s)) :
    HasSum (fun i => μ.real (s i)) (μ.real (⋃ i, s i)) := by
  simpa only [setIntegral_const, smul_eq_mul, mul_one] using
    hasSum_integral_iUnion (f := fun _ => (1 : ℝ)) hm hd (integrable_const _).integrableOn

omit [MeasurableSpace Ω] [Countable ι] in
/-- A variable takes different values on disjoint events. -/
private theorem disjoint_values (hS : Function.Injective S) :
    Pairwise (Function.onFun Disjoint fun i => {ω | T ω = S i}) := fun _ _ hij =>
  Set.disjoint_left.mpr fun _ hi hj => hij (hS (hi.symm.trans hj))

/-- If the probabilities of the values `S i` add up to one, then the variable has almost surely one
of these values. -/
private theorem ae_values (hS : Function.Injective S) (hm : ∀ i, MeasurableSet {ω | T ω = S i})
    (hp : ∀ i, μ.real {ω | T ω = S i} = p i) (h1 : HasSum p 1) :
    ∀ᵐ ω ∂μ, ω ∈ ⋃ i, {ω | T ω = S i} := by
  have hu := hasSum_union (μ := μ) hm (disjoint_values hS)
  simp only [hp] at hu
  exact (prob_compl_eq_zero_iff (MeasurableSet.iUnion hm)).mpr
    ((ENNReal.toReal_eq_one_iff _).mp (hu.unique h1))

/-- The mean of a function of such a variable is the sum of its values times their
probabilities. -/
private theorem integral_law (hS : Function.Injective S) (hm : ∀ i, MeasurableSet {ω | T ω = S i})
    (hp : ∀ i, μ.real {ω | T ω = S i} = p i) (h1 : HasSum p 1) {F : α → ℝ}
    (hF : Integrable (fun ω => F (T ω)) μ) {I : ℝ} (hI : HasSum (fun i => F (S i) * p i) I) :
    ∫ ω, F (T ω) ∂μ = I := by
  have hs := hasSum_integral_iUnion hm (disjoint_values hS) hF.integrableOn
  rw [Measure.restrict_eq_self_of_ae_mem (ae_values hS hm hp h1)] at hs
  refine hs.unique ?_
  convert hI using 1
  funext i
  rw [setIntegral_congr_fun (hm i) (g := fun _ => F (S i)) fun ω hω => by
    simp only [Set.mem_ofPred_eq.mp hω], setIntegral_const, hp, smul_eq_mul, mul_comm]

end Law

/-! ## Means and covariances of two runs -/

section Pair

variable {Ω n q : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype n] [Fintype q] [DecidableEq n] [DecidableEq q]

/-- A bounded function of a run length is square integrable. -/
private theorem memLp_run {N : Ω → ℕ} (hN : Measurable N) {f : ℕ → ℝ} (hf : ∀ i, |f i| ≤ 1) :
    MemLp (fun ω => f (N ω)) 2 μ :=
  MemLp.of_bound (measurable_from_nat.comp hN).aestronglyMeasurable 1
    (Eventually.of_forall fun ω => hf (N ω))

private theorem integrable_runs {N N' : Ω → ℕ} (hN : Measurable N) (hN' : Measurable N')
    {f g : ℕ → ℝ} (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1) :
    Integrable (fun ω => f (N ω) * g (N' ω)) μ :=
  (memLp_run hN hf).integrable_mul (memLp_run hN' hg)

/-- **Mean of a product of functions of two successive runs.** The first run has the powers of `A`,
the second one the powers of `B`, and `L` couples them. -/
private theorem pair_integral {N N' : Ω → ℕ} (hN : Measurable N) (hN' : Measurable N')
    {A : Matrix n n ℝ} {B : Matrix q q ℝ} {L : Matrix n q ℝ} {u : n → ℝ} {v : q → ℝ} {J : ℝ}
    (hA : A.PosDef) (hA' : (1 - A).PosDef) (hB : B.PosDef) (hB' : (1 - B).PosDef)
    (h1 : J⁻¹ * (u ⬝ᵥ (((1 - A)⁻¹ * L * (1 - B)⁻¹) *ᵥ v)) = 1)
    (hp : ∀ i j, μ.real {ω | N ω = i + 1 ∧ N' ω = j + 1} =
      J⁻¹ * (u ⬝ᵥ ((A ^ i * L * B ^ j) *ᵥ v)))
    {f g : ℕ → ℝ} (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1) {F : Matrix n n ℝ} {G : Matrix q q ℝ}
    (hF : HasSum (fun i => f (i + 1) • A ^ i) F) (hG : HasSum (fun i => g (i + 1) • B ^ i) G) :
    ∫ ω, f (N ω) * g (N' ω) ∂μ = J⁻¹ * (u ⬝ᵥ ((F * L * G) *ᵥ v)) := by
  have hsum {f' g' : ℕ → ℝ} {F' : Matrix n n ℝ} {G' : Matrix q q ℝ}
      (hF' : HasSum (fun i => f' i • A ^ i) F') (hG' : HasSum (fun i => g' i • B ^ i) G') :
      HasSum (fun i : ℕ × ℕ => f' i.1 * g' i.2 * (J⁻¹ * (u ⬝ᵥ ((A ^ i.1 * L * B ^ i.2) *ᵥ v))))
        (J⁻¹ * (u ⬝ᵥ ((F' * L * G') *ᵥ v))) := by
    convert (hasSum_form (hasSum_mul_mul hF' hG' L) u v).mul_left J⁻¹ using 1
    funext i
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_mulVec, dotProduct_smul, smul_eq_mul]
    ring
  refine integral_law (T := fun ω => (N ω, N' ω)) (S := fun i : ℕ × ℕ => (i.1 + 1, i.2 + 1))
    (F := fun x => f x.1 * g x.2) (p := fun i => J⁻¹ * (u ⬝ᵥ ((A ^ i.1 * L * B ^ i.2) *ᵥ v)))
    ?_ ?_ ?_ ?_ (integrable_runs hN hN' hf hg) (hsum hF hG)
  · intro i j hij
    simpa only [Prod.mk.injEq, Nat.add_right_cancel_iff, ← Prod.ext_iff] using hij
  · intro i
    simp only [Prod.mk.injEq]
    exact (hN (measurableSet_singleton _)).inter (hN' (measurableSet_singleton _))
  · intro i
    simpa only [Prod.mk.injEq] using hp i.1 i.2
  · have h := hsum (hasSum_one hA hA') (hasSum_one hB hB')
    simpa only [one_mul, h1] using h

/-- **Covariance of functions of two successive runs**, in the notation of `pair_integral`, for
vectors `a`, `b` with `(1 − A) a = u`, `(1 − B) b = v`, `L b = u` and `aᵀ L = v`. -/
private theorem pair_cov {N N' : Ω → ℕ} (hN : Measurable N) (hN' : Measurable N')
    {A : Matrix n n ℝ} {B : Matrix q q ℝ} {L : Matrix n q ℝ} {u a : n → ℝ} {v b : q → ℝ} {J : ℝ}
    (hA : A.PosDef) (hA' : (1 - A).PosDef) (hB : B.PosDef) (hB' : (1 - B).PosDef) (hJ : J ≠ 0)
    (ha : u = (1 - A) *ᵥ a) (hb : v = (1 - B) *ᵥ b) (hLb : L *ᵥ b = u) (hLa : a ᵥ* L = v)
    (hau : J = a ⬝ᵥ u)
    (hp : ∀ i j, μ.real {ω | N ω = i + 1 ∧ N' ω = j + 1} =
      J⁻¹ * (u ⬝ᵥ ((A ^ i * L * B ^ j) *ᵥ v)))
    {f g : ℕ → ℝ} (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1) {F : Matrix n n ℝ} {G : Matrix q q ℝ}
    (hF : HasSum (fun i => f (i + 1) • A ^ i) F) (hG : HasSum (fun i => g (i + 1) • B ^ i) G) :
    cov[fun ω => f (N ω), fun ω => g (N' ω); μ] =
      J⁻¹ * ((u ᵥ* F) ⬝ᵥ (L *ᵥ (v ᵥ* G))) -
        (J⁻¹ * ((u ᵥ* F) ⬝ᵥ u)) * (J⁻¹ * ((v ᵥ* G) ⬝ᵥ v)) := by
  have hinvB : (1 - B)⁻¹ *ᵥ v = b := by
    rw [hb, mulVec_mulVec, Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp hB'.isUnit), one_mulVec]
  have hinvA : u ᵥ* (1 - A)⁻¹ = a := by
    rw [← series_symm hA (hasSum_one hA hA'), vecMul_transpose, ha, mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hA'.isUnit), one_mulVec]
  have hGv : G *ᵥ v = v ᵥ* G := by rw [← vecMul_transpose, series_symm hB hG]
  have hform (F' : Matrix n n ℝ) (G' : Matrix q q ℝ) :
      u ⬝ᵥ ((F' * L * G') *ᵥ v) = (u ᵥ* F') ⬝ᵥ (L *ᵥ (G' *ᵥ v)) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
  have h1 : J⁻¹ * (u ⬝ᵥ (((1 - A)⁻¹ * L * (1 - B)⁻¹) *ᵥ v)) = 1 := by
    rw [hform, hinvA, hinvB, hLb, ← hau, inv_mul_cancel₀ hJ]
  have hone : ∀ _ : ℕ, |(1 : ℝ)| ≤ 1 := fun _ => (abs_one).le
  have hfg := pair_integral hN hN' hA hA' hB hB' h1 hp hf hg hF hG
  have hf1 := pair_integral hN hN' hA hA' hB hB' h1 hp hf hone hF (hasSum_one hB hB')
  have hg1 := pair_integral hN hN' hA hA' hB hB' h1 hp hone hg (hasSum_one hA hA') hG
  rw [hform, hinvB, hLb] at hf1
  rw [hform, hinvA, dotProduct_mulVec, hLa, hGv, dotProduct_comm] at hg1
  rw [hform, hGv] at hfg
  simp only [mul_one, one_mul] at hf1 hg1
  rw [covariance_eq_sub (memLp_run hN hf) (memLp_run hN' hg), hf1, hg1]
  exact congrArg (· - _) hfg

/-- **Mean of a product of functions of the first and the third of three successive runs.** The
first and the third run have the powers of `A`, the second one the powers of `B`, and `L`, `L'`
couple them. -/
private theorem triple_integral {N N' N'' : Ω → ℕ} (hN : Measurable N) (hN' : Measurable N')
    (hN'' : Measurable N'') {A : Matrix n n ℝ} {B : Matrix q q ℝ} {L : Matrix n q ℝ}
    {L' : Matrix q n ℝ} {u : n → ℝ} {J : ℝ} (hA : A.PosDef) (hA' : (1 - A).PosDef)
    (hB : B.PosDef) (hB' : (1 - B).PosDef)
    (h1 : J⁻¹ * (u ⬝ᵥ (((1 - A)⁻¹ * L * (1 - B)⁻¹ * L' * (1 - A)⁻¹) *ᵥ u)) = 1)
    (hp : ∀ i j k, μ.real {ω | N ω = i + 1 ∧ N' ω = j + 1 ∧ N'' ω = k + 1} =
      J⁻¹ * (u ⬝ᵥ ((A ^ i * L * B ^ j * L' * A ^ k) *ᵥ u)))
    {f g : ℕ → ℝ} (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1) {F G : Matrix n n ℝ}
    (hF : HasSum (fun i => f (i + 1) • A ^ i) F) (hG : HasSum (fun i => g (i + 1) • A ^ i) G) :
    ∫ ω, f (N ω) * g (N'' ω) ∂μ = J⁻¹ * (u ⬝ᵥ ((F * L * (1 - B)⁻¹ * L' * G) *ᵥ u)) := by
  let p : (ℕ × ℕ) × ℕ → ℝ := fun i =>
    J⁻¹ * (u ⬝ᵥ ((A ^ i.1.1 * L * B ^ i.1.2 * L' * A ^ i.2) *ᵥ u))
  have hsum (f' g' : ℕ → ℝ) (F' G' : Matrix n n ℝ)
      (hF' : HasSum (fun i => f' i • A ^ i) F') (hG' : HasSum (fun i => g' i • A ^ i) G') :
      HasSum (fun i : (ℕ × ℕ) × ℕ => f' i.1.1 * g' i.2 * p i)
        (J⁻¹ * (u ⬝ᵥ ((F' * L * (1 - B)⁻¹ * L' * G') *ᵥ u))) := by
    convert (hasSum_form (hasSum_mul_mul (hasSum_mul_mul hF' (hasSum_one hB hB') L) hG' L') u
      u).mul_left J⁻¹ using 1
    funext i
    simp only [p, Matrix.smul_mul, Matrix.mul_smul, smul_mulVec, dotProduct_smul, smul_eq_mul]
    ring
  have hS : Function.Injective fun i : (ℕ × ℕ) × ℕ => ((i.1.1 + 1, i.1.2 + 1), i.2 + 1) := by
    rintro ⟨⟨i, j⟩, k⟩ ⟨⟨i', j'⟩, k'⟩ hij
    simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at hij
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hij
    rfl
  have hset (i : (ℕ × ℕ) × ℕ) :
      {ω | ((N ω, N' ω), N'' ω) = ((i.1.1 + 1, i.1.2 + 1), i.2 + 1)} =
        {ω | N ω = i.1.1 + 1 ∧ N' ω = i.1.2 + 1 ∧ N'' ω = i.2 + 1} := by
    simp only [Prod.mk.injEq, and_assoc]
  have hone : HasSum p 1 := by
    have h := hsum _ _ _ _ (hasSum_one hA hA') (hasSum_one hA hA')
    rw [h1] at h
    simpa only [one_mul] using h
  exact integral_law (T := fun ω => ((N ω, N' ω), N'' ω)) (F := fun x => f x.1.1 * g x.2) hS
    (fun i => by
      rw [hset]
      exact (hN (measurableSet_singleton _)).inter ((hN' (measurableSet_singleton _)).inter
        (hN'' (measurableSet_singleton _))))
    (fun i => by rw [hset]; exact hp i.1.1 i.1.2 i.2) hone (integrable_runs hN hN'' hf hg)
    (hsum (fun i => f (i + 1)) (fun i => g (i + 1)) F G hF hG)

/-- **Covariance of functions of the first and the third of three successive runs**, in the notation
of `triple_integral`, with `K = L (1 − B)⁻¹ L'` and `(1 − A) a = u`, `K a = u`, `aᵀ K = u`. -/
private theorem triple_cov {N N' N'' : Ω → ℕ} (hN : Measurable N) (hN' : Measurable N')
    (hN'' : Measurable N'') {A K : Matrix n n ℝ} {B : Matrix q q ℝ} {L : Matrix n q ℝ}
    {L' : Matrix q n ℝ} {u a : n → ℝ} {J : ℝ} (hA : A.PosDef) (hA' : (1 - A).PosDef)
    (hB : B.PosDef) (hB' : (1 - B).PosDef) (hJ : J ≠ 0) (ha : u = (1 - A) *ᵥ a)
    (hKdef : K = L * (1 - B)⁻¹ * L') (hK : K *ᵥ a = u) (hK' : a ᵥ* K = u) (hau : J = a ⬝ᵥ u)
    (hp : ∀ i j k, μ.real {ω | N ω = i + 1 ∧ N' ω = j + 1 ∧ N'' ω = k + 1} =
      J⁻¹ * (u ⬝ᵥ ((A ^ i * L * B ^ j * L' * A ^ k) *ᵥ u)))
    {f g : ℕ → ℝ} (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1) {F G : Matrix n n ℝ}
    (hF : HasSum (fun i => f (i + 1) • A ^ i) F) (hG : HasSum (fun i => g (i + 1) • A ^ i) G) :
    ∫ ω, f (N ω) ∂μ = J⁻¹ * ((u ᵥ* F) ⬝ᵥ u) ∧ ∫ ω, g (N'' ω) ∂μ = J⁻¹ * ((u ᵥ* G) ⬝ᵥ u) ∧
    cov[fun ω => f (N ω), fun ω => g (N'' ω); μ] =
      J⁻¹ * ((u ᵥ* F) ⬝ᵥ (K *ᵥ (u ᵥ* G))) -
        (J⁻¹ * ((u ᵥ* F) ⬝ᵥ u)) * (J⁻¹ * ((u ᵥ* G) ⬝ᵥ u)) := by
  have hinv : (1 - A)⁻¹ *ᵥ u = a := by
    rw [ha, mulVec_mulVec, Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp hA'.isUnit), one_mulVec]
  have hinv' : u ᵥ* (1 - A)⁻¹ = a := by
    rw [← series_symm hA (hasSum_one hA hA'), vecMul_transpose, hinv]
  have hGu : G *ᵥ u = u ᵥ* G := by rw [← vecMul_transpose, series_symm hA hG]
  have hform (F' G' : Matrix n n ℝ) : u ⬝ᵥ ((F' * L * (1 - B)⁻¹ * L' * G') *ᵥ u) =
      (u ᵥ* F') ⬝ᵥ (K *ᵥ (G' *ᵥ u)) := by
    rw [← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hKdef]
    simp only [Matrix.mul_assoc]
  have h1 : J⁻¹ * (u ⬝ᵥ (((1 - A)⁻¹ * L * (1 - B)⁻¹ * L' * (1 - A)⁻¹) *ᵥ u)) = 1 := by
    rw [hform, hinv', hinv, hK, ← hau, inv_mul_cancel₀ hJ]
  have hone : ∀ _ : ℕ, |(1 : ℝ)| ≤ 1 := fun _ => (abs_one).le
  have hfg := triple_integral hN hN' hN'' hA hA' hB hB' h1 hp hf hg hF hG
  have hf1 := triple_integral hN hN' hN'' hA hA' hB hB' h1 hp hf hone hF (hasSum_one hA hA')
  have hg1 := triple_integral hN hN' hN'' hA hA' hB hB' h1 hp hone hg (hasSum_one hA hA') hG
  rw [hform, hinv, hK] at hf1
  rw [hform, hinv', dotProduct_mulVec, hK', hGu, dotProduct_comm] at hg1
  rw [hform, hGu] at hfg
  simp only [mul_one, one_mul] at hf1 hg1
  refine ⟨hf1, hg1, ?_⟩
  rw [covariance_eq_sub (memLp_run hN hf) (memLp_run hN'' hg), hf1, hg1]
  exact congrArg (· - _) hfg

end Pair

/-- An entry of a scaled product `V L Wᵀ` is a bilinear form in the rows of `V` and `W`. -/
private theorem entry_form {l m n q : Type*} [Fintype m] [Fintype n] (J : ℝ) (V : Matrix l m ℝ)
    (L : Matrix m n ℝ) (W : Matrix q n ℝ) (a : l) (b : q) :
    (J • (V * L * Wᵀ)) a b = J * (V a ⬝ᵥ (L *ᵥ W b)) := by
  rw [Matrix.mul_assoc]
  rfl

/-- A conditional probability is a quotient. -/
private theorem cond_real {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω) {E : Set Ω}
    (hE : MeasurableSet E) (A : Set Ω) : (Pr[|E]).real A = (Pr.real E)⁻¹ * Pr.real (E ∩ A) := by
  simp only [measureReal_def, cond_apply hE, ENNReal.toReal_mul, ENNReal.toReal_inv]

/-- An event of positive probability gives a conditional probability measure. -/
private theorem cond_prob {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
    {E : Set Ω} (h0 : 0 < Pr.real E) : IsProbabilityMeasure (Pr[|E]) :=
  cond_isProbabilityMeasure fun hz => h0.ne' (by rw [measureReal_def, hz, ENNReal.toReal_zero])

namespace ReversibleCTMC

variable {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C]
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The probabilities of the lengths of an open run add up to one. -/
private theorem hasSum_pO [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) (h : ℝ)
    (hh : 0 < h) : HasSum (fun i => X.pO h (i + 1)) 1 := by
  obtain ⟨hA, hA'⟩ := X.MOO_strict h hh
  have hs := (hasSum_form (hasSum_one hA hA') (X.uODT h) (X.uODT h)).mul_left (X.JDT h)⁻¹
  have hinv : (1 - X.MOO h)⁻¹ *ᵥ X.uODT h = X.aO := by
    rw [X.uODT_eq, mulVec_mulVec, Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp hA'.isUnit), one_mulVec]
  rw [hinv, dotProduct_comm, ← X.JDT_eq, inv_mul_cancel₀ (X.JDT_pos h hh).ne'] at hs
  simpa only [one_smul, pO, Nat.add_sub_cancel] using hs

/-- **Theorem 2.3(2)**, the law of the runs. In the frames at step `h > 0`, an open run starts at
frame `s + 1` with probability `J_DT`. Given that, it ends with probability one, it has length `n`
with probability `p_O(n)`, and three successive runs have lengths `n, c, n'` with probability
`J_DT⁻¹ u_O^DTᵀ M_OO^{n−1} M_OC M_CC^{c−1} M_CO M_OO^{n'−1} u_O^DT`. Given also a length `≥ n₀`, the
length is `n₀ + k` with probability `m_k`. -/
theorem thm_2_3_2_run_law_proof [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) {Pr : Measure Ω}
    {ξ : ℝ → Ω → O ⊕ C} (hξ : X.IsStationaryChain Pr ξ) (h : ℝ) (hh : 0 < h) (s : ℕ) :
    Pr.real {ω | OpenEntry (frames ξ h ω) s} = X.JDT h ∧
    (Pr[|{ω | OpenEntry (frames ξ h ω) s}]) {ω | runO (frames ξ h ω) s = 0} = 0 ∧
    (∀ n, 1 ≤ n → (Pr[|{ω | OpenEntry (frames ξ h ω) s}]).real
      {ω | runO (frames ξ h ω) s = n} = X.pO h n) ∧
    (∀ n c n', 1 ≤ n → 1 ≤ c → 1 ≤ n' → (Pr[|{ω | OpenEntry (frames ξ h ω) s}]).real
      {ω | runO (frames ξ h ω) s = n ∧ runOC (frames ξ h ω) s = c ∧
        runOCO (frames ξ h ω) s = n'} =
      (X.JDT h)⁻¹ * (X.uODT h ⬝ᵥ ((X.MOO h ^ (n - 1) * X.MOC h * X.MCC h ^ (c - 1) * X.MCO h *
        X.MOO h ^ (n' - 1)) *ᵥ X.uODT h))) ∧
    ∀ n0 k, 1 ≤ n0 →
      (Pr[|{ω | OpenEntry (frames ξ h ω) s ∧ n0 ≤ runO (frames ξ h ω) s}]).real
        {ω | runO (frames ξ h ω) s = n0 + k} = X.mO h n0 k := by
  have := hξ.isProbabilityMeasure
  obtain ⟨hE, -, hO, -⟩ := hξ.measurable_runs h hh.le s
  have hJ := X.JDT_pos h hh
  have hEr := (hξ.entry_prob h hh s).1
  have := cond_prob (hEr ▸ hJ)
  have hlaw (n : ℕ) (hn : 1 ≤ n) : Pr.real {ω | OpenEntry (frames ξ h ω) s ∧
      runO (frames ξ h ω) s = n} = X.JDT h * X.pO h n := by
    rw [hξ.run_prob h hh s n hn, pO, mul_inv_cancel_left₀ hJ.ne']
  have hone (n : ℕ) (hn : 1 ≤ n) : (Pr[|{ω | OpenEntry (frames ξ h ω) s}]).real
      {ω | runO (frames ξ h ω) s = n} = X.pO h n := by
    rw [cond_real Pr hE, hEr, inv_mul_eq_iff_eq_mul₀ hJ.ne']
    exact hlaw n hn
  refine ⟨hEr, ?_, hone, ?_, ?_⟩
  · have hae := ae_values (add_left_injective 1) (fun i => hO (measurableSet_singleton (i + 1)))
      (fun i => hone (i + 1) (Nat.le_add_left 1 i)) (X.hasSum_pO h hh)
    refine measure_eq_zero_iff_ae_notMem.mpr (hae.mono fun ω hu hω => ?_)
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu
    exact Nat.succ_ne_zero i (hi.symm.trans hω)
  · intro n c n' hn hc hn'
    rw [cond_real Pr hE, hEr, ← hξ.run_prob_OCO h hh s n c n' hn hc hn']
    rfl
  · intro n0 k hn0
    have hs := hasSum_union (μ := Pr)
      (s := fun k => {ω | OpenEntry (frames ξ h ω) s ∧ runO (frames ξ h ω) s = n0 + k})
      (fun k => hE.inter (hO (measurableSet_singleton _))) fun i j hij =>
        Set.disjoint_left.mpr fun ω hi hj => hij (Nat.add_left_cancel (hi.2.symm.trans hj.2))
    have hU : ⋃ k, {ω | OpenEntry (frames ξ h ω) s ∧ runO (frames ξ h ω) s = n0 + k} =
        {ω | OpenEntry (frames ξ h ω) s ∧ n0 ≤ runO (frames ξ h ω) s} := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_and_left, le_iff_exists_add]
    have hE' : MeasurableSet {ω | OpenEntry (frames ξ h ω) s ∧ n0 ≤ runO (frames ξ h ω) s} :=
      hE.inter (hO measurableSet_Ici)
    simp only [hU, hlaw _ (hn0.trans (Nat.le_add_right n0 _))] at hs
    have ht : Pr.real {ω | OpenEntry (frames ξ h ω) s ∧ n0 ≤ runO (frames ξ h ω) s} =
        X.JDT h * X.tailO h n0 := by rw [← hs.tsum_eq, tsum_mul_left, tailO]
    have hi : {ω | OpenEntry (frames ξ h ω) s ∧ n0 ≤ runO (frames ξ h ω) s} ∩
        {ω | runO (frames ξ h ω) s = n0 + k} =
        {ω | OpenEntry (frames ξ h ω) s ∧ runO (frames ξ h ω) s = n0 + k} := by
      ext ω
      exact ⟨fun hω => ⟨hω.1.1, hω.2⟩,
        fun hω => ⟨⟨hω.1, (Nat.le_add_right n0 k).trans_eq hω.2.symm⟩, hω.2⟩⟩
    rw [cond_real Pr hE', hi, ht, hlaw _ (hn0.trans (Nat.le_add_right n0 k)), mO,
      mul_comm, ← div_eq_mul_inv, mul_div_mul_left _ _ hJ.ne']

/-- **Theorem 2.4(3)**, the covariance of the frames: given an open run that starts at frame
`s + 1`, the masked probes of this run and of the next open run both have the mean `μ_O^DT`, and
their covariance is `C_OO^DT`. -/
theorem thm_2_4_3_covariance_proof [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) {Pr : Measure Ω}
    {ξ : ℝ → Ω → O ⊕ C} (hξ : X.IsStationaryChain Pr ξ) (h : ℝ) (hh : 0 < h) (s n0 : ℕ)
    (hn0 : 1 ≤ n0) {m : ℕ} (z : Fin m → ℝ) (hz : ∀ a, 0 < z a ∧ z a ≤ 1) (a b : Fin m) :
    ∫ ω, probe n0 (z a) (runO (frames ξ h ω) s) ∂Pr[|{ω | OpenEntry (frames ξ h ω) s}] =
      X.muODT h (X.VODT h n0 z) a ∧
    ∫ ω, probe n0 (z a) (runOCO (frames ξ h ω) s) ∂Pr[|{ω | OpenEntry (frames ξ h ω) s}] =
      X.muODT h (X.VODT h n0 z) a ∧
    cov[fun ω => probe n0 (z a) (runO (frames ξ h ω) s),
        fun ω => probe n0 (z b) (runOCO (frames ξ h ω) s);
        Pr[|{ω | OpenEntry (frames ξ h ω) s}]] = X.covOODT h (X.VODT h n0 z) a b := by
  have := hξ.isProbabilityMeasure
  obtain ⟨hE, -, hO, hOC, hOCO, -⟩ := hξ.measurable_runs h hh.le s
  have hJ := X.JDT_pos h hh
  have hEr := (hξ.entry_prob h hh s).1
  have := cond_prob (hEr ▸ hJ)
  obtain ⟨hA, hA'⟩ := X.MOO_strict h hh
  obtain ⟨hB, hB'⟩ := X.MCC_strict h hh
  have hz' (a : Fin m) : 0 ≤ z a ∧ z a ≤ 1 := ⟨(hz a).1.le, (hz a).2⟩
  have hK' : X.aO ᵥ* X.KDT h = X.uODT h := by
    have hs : (X.KDT h)ᵀ = X.KDT h := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using (X.KDT_psd h hh).isHermitian.eq
    rw [← hs, vecMul_transpose, X.KDT_flux h hh]
  have hV (a : Fin m) : X.uODT h ᵥ* (X.MOO h ^ (n0 - 1) * (1 - z a • X.MOO h)⁻¹) =
      X.VODT h n0 z a := (vecMul_vecMul _ _ _).symm
  have key (a b : Fin m) := triple_cov hO hOC hOCO hA hA' hB hB' hJ.ne' (X.uODT_eq h) rfl
    (X.KDT_flux h hh) hK' (X.JDT_eq h) (fun i j k => by
      rw [cond_real Pr hE, hEr]
      exact congrArg _ (hξ.run_prob_OCO h hh s (i + 1) (j + 1) (k + 1) (Nat.le_add_left 1 i)
        (Nat.le_add_left 1 j) (Nat.le_add_left 1 k)))
    (probe_bound n0 (hz' a)) (probe_bound n0 (hz' b)) (hasSum_probe hA hA' (hz' a) hn0)
    (hasSum_probe hA hA' (hz' b) hn0)
  simp only [hV] at key
  refine ⟨(key a a).1, (key a a).2.1, (key a b).2.2.trans
    (congrArg₂ (· - ·) (entry_form _ _ _ _ a b).symm rfl)⟩

/-- **Theorem 2.5(1)**, the cross covariances of the frames: at an open entry the open run and the
closed run after it have the covariance `C_OC^DT`, and at a closed entry the closed run and the open
run after it have the covariance `C_CO^DT`. -/
theorem thm_2_5_1_covariance_proof [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) {Pr : Measure Ω}
    {ξ : ℝ → Ω → O ⊕ C} (hξ : X.IsStationaryChain Pr ξ) (h : ℝ) (hh : 0 < h) (s n0 : ℕ)
    (hn0 : 1 ≤ n0) {m k : ℕ} (z : Fin m → ℝ) (hz : ∀ a, 0 < z a ∧ z a ≤ 1) (w : Fin k → ℝ)
    (hw : ∀ b, 0 < w b ∧ w b ≤ 1) (a : Fin m) (b : Fin k) :
    cov[fun ω => probe n0 (z a) (runO (frames ξ h ω) s),
        fun ω => probe 1 (w b) (runOC (frames ξ h ω) s);
        Pr[|{ω | OpenEntry (frames ξ h ω) s}]] = X.covOCDT h (X.VODT h n0 z) (X.VCDT h w) a b ∧
    cov[fun ω => probe 1 (w b) (runC (frames ξ h ω) s),
        fun ω => probe n0 (z a) (runCO (frames ξ h ω) s);
        Pr[|{ω | ClosedEntry (frames ξ h ω) s}]] =
      X.covCODT h (X.VCDT h w) (X.VODT h n0 z) b a := by
  have := hξ.isProbabilityMeasure
  obtain ⟨hE, hE', hO, hOC, -, hC, hCO⟩ := hξ.measurable_runs h hh.le s
  have hJ := X.JDT_pos h hh
  obtain ⟨hEr, hEr'⟩ := hξ.entry_prob h hh s
  have := cond_prob (hEr ▸ hJ)
  have := cond_prob (hEr' ▸ hJ)
  obtain ⟨hA, hA'⟩ := X.MOO_strict h hh
  obtain ⟨hB, hB'⟩ := X.MCC_strict h hh
  have hz' : 0 ≤ z a ∧ z a ≤ 1 := ⟨(hz a).1.le, (hz a).2⟩
  have hw' : 0 ≤ w b ∧ w b ≤ 1 := ⟨(hw b).1.le, (hw b).2⟩
  have hV : X.uODT h ᵥ* (X.MOO h ^ (n0 - 1) * (1 - z a • X.MOO h)⁻¹) = X.VODT h n0 z a :=
    (vecMul_vecMul _ _ _).symm
  have hW : X.uCDT h ᵥ* (X.MCC h ^ (1 - 1) * (1 - w b • X.MCC h)⁻¹) = X.VCDT h w b := by
    rw [Nat.sub_self, pow_zero, Matrix.one_mul]
    rfl
  have hLa : X.aO ᵥ* X.MOC h = X.uCDT h := by rw [uCDT, X.MCO_eq, mulVec_transpose]
  have hLb : X.aC ᵥ* X.MCO h = X.uODT h := by rw [uODT, X.MCO_eq, vecMul_transpose]
  have hJC : X.JDT h = X.aC ⬝ᵥ X.uCDT h := by
    rw [X.JDT_eq, uODT, dotProduct_mulVec, hLa, dotProduct_comm]
  constructor
  · have key := pair_cov hO hOC hA hA' hB hB' hJ.ne' (X.uODT_eq h) (X.uCDT_eq h) rfl hLa
      (X.JDT_eq h) (fun i j => by
        rw [cond_real Pr hE, hEr]
        exact congrArg _ (hξ.run_prob_OC h hh s (i + 1) (j + 1) (Nat.le_add_left 1 i)
          (Nat.le_add_left 1 j)))
      (probe_bound n0 hz') (probe_bound 1 hw') (hasSum_probe hA hA' hz' hn0)
      (hasSum_probe hB hB' hw' le_rfl)
    rw [hV, hW] at key
    exact key.trans (congrArg₂ (· - ·) (entry_form _ _ _ _ a b).symm rfl)
  · have key := pair_cov hC hCO hB hB' hA hA' hJ.ne' (X.uCDT_eq h) (X.uODT_eq h) rfl hLb
      hJC (fun i j => by
        rw [cond_real Pr hE', hEr']
        exact congrArg _ (hξ.run_prob_CO h hh s (i + 1) (j + 1) (Nat.le_add_left 1 i)
          (Nat.le_add_left 1 j)))
      (probe_bound 1 hw') (probe_bound n0 hz') (hasSum_probe hB hB' hw' le_rfl)
      (hasSum_probe hA hA' hz' hn0)
    rw [hV, hW] at key
    exact key.trans (congrArg₂ (· - ·) (entry_form _ _ _ _ b a).symm rfl)

end ReversibleCTMC

end GatingSDP
