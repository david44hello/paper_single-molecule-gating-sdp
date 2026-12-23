-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Powers of one-step matrices on a fine grid converge to the exponential
-/

@[expose] public section

namespace GatingSDP

open Filter Topology Matrix

variable {m : Type*} [Fintype m] [DecidableEq m]

namespace GridLimit

/-- The difference of two `n`-th powers is at most `n R ^ n` times the difference of the bases, if
both bases have norm at most `R` and `R ≥ 1`. -/
private theorem norm_pow_sub_pow_le {E : Type*} [NormedRing E] [NormOneClass E] {x y : E} {R : ℝ}
    (hR : 1 ≤ R) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (n : ℕ) :
    ‖x ^ n - y ^ n‖ ≤ n * R ^ n * ‖x - y‖ := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : x ^ (n + 1) - y ^ (n + 1) = x ^ n * (x - y) + (x ^ n - y ^ n) * y := by
      rw [pow_succ, pow_succ]; noncomm_ring
    have hxn : ‖x ^ n‖ ≤ R ^ (n + 1) :=
      ((norm_pow_le x n).trans (pow_le_pow_left₀ (norm_nonneg x) hx n)).trans
        (pow_le_pow_right₀ hR n.le_succ)
    have h1 : ‖x ^ n * (x - y)‖ ≤ R ^ (n + 1) * ‖x - y‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hxn (norm_nonneg _))
    have h2 : ‖(x ^ n - y ^ n) * y‖ ≤ n * R ^ n * ‖x - y‖ * R :=
      (norm_mul_le _ _).trans (mul_le_mul ih hy (norm_nonneg _) (by positivity))
    rw [hsplit]
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    push_cast
    ring

/-- The grid length `t / n` tends to zero. -/
private theorem tendsto_step (t : ℝ) : Tendsto (fun n : ℕ => t / (n : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

/-- A curve through `1` with a derivative at `0` has norm at most `1 + M |h|` near `0`. -/
private theorem exists_norm_le {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [NormOneClass E]
    {F : ℝ → E} {A : E} (h0 : F 0 = 1) (hd : HasDerivAt F A 0) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ h in 𝓝 (0 : ℝ), ‖F h‖ ≤ 1 + M * |h| := by
  obtain ⟨M, hM, hb⟩ := hd.isBigO_sub.exists_pos
  refine ⟨M, hM, hb.bound.mono fun h hh => ?_⟩
  rw [h0, sub_zero, Real.norm_eq_abs] at hh
  calc ‖F h‖ = ‖1 + (F h - 1)‖ := by rw [add_sub_cancel]
    _ ≤ ‖(1 : E)‖ + ‖F h - 1‖ := norm_add_le _ _
    _ ≤ 1 + M * |h| := by rw [norm_one]; gcongr

/-- Two curves through `1` with the same derivative at `0` have the same limit of the powers
on a fine grid: the difference of the `n`-th powers at `t / n` tends to zero. -/
private theorem tendsto_pow_sub_pow {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]
    [NormOneClass E] {F G : ℝ → E} {A : E} (hF0 : F 0 = 1) (hG0 : G 0 = 1)
    (hF : HasDerivAt F A 0) (hG : HasDerivAt G A 0) (t : ℝ) :
    Tendsto (fun n : ℕ => F (t / n) ^ n - G (t / n) ^ n) atTop (𝓝 0) := by
  obtain ⟨M, hM, hFb⟩ := exists_norm_le hF0 hF
  obtain ⟨K, hK, hGb⟩ := exists_norm_le hG0 hG
  have hstep := tendsto_step t
  -- the difference of the two curves is small compared with `1 / n`
  have hlit : (fun n : ℕ => F (t / n) - G (t / n)) =o[atTop] fun n : ℕ => (n : ℝ)⁻¹ := by
    have hD := hasDerivAt_iff_isLittleO.1 (hF.sub hG)
    simp only [Pi.sub_apply, hF0, hG0, sub_self, smul_zero, sub_zero] at hD
    refine (hD.comp_tendsto hstep).trans_isBigO ?_
    simpa [Function.comp_def, div_eq_mul_inv] using
      Asymptotics.isBigO_const_mul_self t (fun n : ℕ => (n : ℝ)⁻¹) atTop
  have hsmall : Tendsto (fun n : ℕ => (n : ℝ) * ‖F (t / n) - G (t / n)‖) atTop (𝓝 0) := by
    have hs := hlit.tendsto_inv_smul_nhds_zero.norm
    simpa [norm_smul] using hs
  have hbound : Tendsto (fun n : ℕ => Real.exp ((M + K) * |t|) *
      ((n : ℝ) * ‖F (t / n) - G (t / n)‖)) atTop (𝓝 0) := by
    simpa using hsmall.const_mul (Real.exp ((M + K) * |t|))
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [hstep.eventually hFb, hstep.eventually hGb, eventually_gt_atTop 0]
    with n hFn hGn hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have habs : 0 ≤ |t / (n : ℝ)| := abs_nonneg _
  have hR : 1 ≤ 1 + (M + K) * |t / (n : ℝ)| := le_add_of_nonneg_right (by positivity)
  have hFR : ‖F (t / n)‖ ≤ 1 + (M + K) * |t / (n : ℝ)| := hFn.trans (by gcongr; linarith)
  have hGR : ‖G (t / n)‖ ≤ 1 + (M + K) * |t / (n : ℝ)| := hGn.trans (by gcongr; linarith)
  have hpow : (1 + (M + K) * |t / (n : ℝ)|) ^ n ≤ Real.exp ((M + K) * |t|) := by
    have hle : 1 + (M + K) * |t / (n : ℝ)| ≤ Real.exp ((M + K) * |t / (n : ℝ)|) := by
      rw [add_comm]; exact Real.add_one_le_exp _
    refine (pow_le_pow_left₀ (zero_le_one.trans hR) hle n).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul, abs_div, abs_of_pos hn']
    congr 1
    field_simp
  calc ‖F (t / n) ^ n - G (t / n) ^ n‖
      ≤ n * (1 + (M + K) * |t / (n : ℝ)|) ^ n * ‖F (t / n) - G (t / n)‖ :=
        norm_pow_sub_pow_le hR hFR hGR n
    _ ≤ n * Real.exp ((M + K) * |t|) * ‖F (t / n) - G (t / n)‖ := by gcongr
    _ = Real.exp ((M + K) * |t|) * (n * ‖F (t / n) - G (t / n)‖) := by ring

/-- In a Banach algebra the curve `exp (h A)` has the derivative `A` at `h = 0`. -/
private theorem hasDerivAt_exp_curve {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]
    [CompleteSpace E] (A : E) : HasDerivAt (fun h : ℝ => NormedSpace.exp (h • A)) A 0 := by
  simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) A 0

/-- In a Banach algebra the powers `F (t / n) ^ n` of a curve through `1` with derivative `A`
converge to `exp (t A)`. -/
private theorem tendsto_pow_exp_of_hasDerivAt {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]
    [NormOneClass E] [CompleteSpace E] {F : ℝ → E} {A : E} (h0 : F 0 = 1)
    (hd : HasDerivAt F A 0) (t : ℝ) :
    Tendsto (fun n : ℕ => F (t / n) ^ n) atTop (𝓝 (NormedSpace.exp (t • A))) := by
  let _ : NormedAlgebra ℚ E := NormedAlgebra.restrictScalars ℚ ℝ E
  have hdiff := tendsto_pow_sub_pow h0 (by simp) hd (hasDerivAt_exp_curve A) t
  have hsum := hdiff.add_const (NormedSpace.exp (t • A))
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hexp : NormedSpace.exp ((t / (n : ℝ)) • A) ^ n = NormedSpace.exp (t • A) := by
    rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_div_cancel₀ _ hn']
  rw [hexp, sub_add_cancel]

open scoped Matrix.Norms.Operator in
/-- A matrix curve whose entries have derivatives at `0` has a derivative there as a curve in the
space of matrices. -/
private theorem hasDerivAt_of_entries {F : ℝ → Matrix m m ℝ} {A : Matrix m m ℝ}
    (hd : ∀ i j, HasDerivAt (fun h => F h i j) (A i j) 0) : HasDerivAt F A 0 := by
  have hsum : HasDerivAt (fun h => ∑ i, ∑ j, F h i j • Matrix.single i j (1 : ℝ))
      (∑ i, ∑ j, A i j • Matrix.single i j (1 : ℝ)) 0 :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => (hd i j).smul_const _
  have hrep : ∀ B : Matrix m m ℝ, ∑ i, ∑ j, B i j • Matrix.single i j (1 : ℝ) = B := fun B => by
    simpa [Matrix.smul_single] using (Matrix.matrix_eq_sum_single B).symm
  simpa only [hrep] using hsum

open scoped Matrix.Norms.Operator in
/-- Every entry of `exp (h Q)` has at `h = 0` the derivative given by the entry of `Q`. -/
private theorem hasDerivAt_exp_entry (Q : Matrix m m ℝ) (i j : m) :
    HasDerivAt (fun h : ℝ => NormedSpace.exp (h • Q) i j) (Q i j) 0 := by
  exact (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_exp_curve Q)

end GridLimit

/-- **Fine grids.** Let `F h` be matrices with `F 0 = 1` and the derivative `A` at `h = 0`. Then
`F (t / n) ^ n` converges to `exp (t A)`. -/
theorem tendsto_pow_exp (F : ℝ → Matrix m m ℝ) (A : Matrix m m ℝ) (h0 : F 0 = 1)
    (hd : ∀ i j, HasDerivAt (fun h => F h i j) (A i j) 0) (t : ℝ) :
    Tendsto (fun n : ℕ => F (t / n) ^ n) atTop (𝓝 (NormedSpace.exp (t • A))) := by
  open scoped Matrix.Norms.Operator in
  rcases isEmpty_or_nonempty m with hm | hm
  · exact tendsto_const_nhds.congr fun n => Subsingleton.elim _ _
  · exact GridLimit.tendsto_pow_exp_of_hasDerivAt h0 (GridLimit.hasDerivAt_of_entries hd) t

variable {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C]

/-- **Staying in one block.** The powers of the block `O × O` of `exp (h Q)` on a grid of `n` steps of
length `t / n` converge to the exponential of the block of `Q`. -/
theorem tendsto_block_pow_exp (Q : Matrix (O ⊕ C) (O ⊕ C) ℝ) (t : ℝ) :
    Tendsto (fun n : ℕ => (NormedSpace.exp ((t / n) • Q)).toBlocks₁₁ ^ n) atTop
      (𝓝 (NormedSpace.exp (t • Q.toBlocks₁₁))) := by
  refine tendsto_pow_exp (fun h : ℝ => (NormedSpace.exp (h • Q)).toBlocks₁₁) Q.toBlocks₁₁ ?_
    (fun i j => GridLimit.hasDerivAt_exp_entry Q (Sum.inl i) (Sum.inl j)) t
  ext i j
  simp [Matrix.toBlocks₁₁, Matrix.one_apply]

/-- **Leaving a block.** The block `C × O` of `exp (h Q)`, divided by `h`, converges to the block of `Q`. -/
theorem tendsto_block_rate (Q : Matrix (O ⊕ C) (O ⊕ C) ℝ) :
    Tendsto (fun h : ℝ => h⁻¹ • (NormedSpace.exp (h • Q)).toBlocks₂₁) (𝓝[>] 0) (𝓝 Q.toBlocks₂₁) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  have hslope := (GridLimit.hasDerivAt_exp_entry Q (Sum.inr i) (Sum.inl j)).tendsto_slope_zero_right
  simpa [Matrix.toBlocks₂₁] using hslope

end GatingSDP
