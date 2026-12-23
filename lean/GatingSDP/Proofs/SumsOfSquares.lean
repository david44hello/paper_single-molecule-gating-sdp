-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Nonnegative polynomials on the line and on the unit interval are sums of squares
-/

@[expose] public section

namespace GatingSDP

open Polynomial

namespace SumsOfSquares

/-- A polynomial that is nonnegative at every point other than `r` is nonnegative at `r` too,
by continuity. -/
private theorem eval_nonneg_of_ne (g : ℝ[X]) (r : ℝ) (h : ∀ x, x ≠ r → 0 ≤ g.eval x) (x : ℝ) :
    0 ≤ g.eval x := by
  have hclosed : IsClosed {y : ℝ | 0 ≤ g.eval y} := isClosed_le continuous_const g.continuous
  have hsub : closure ({r}ᶜ : Set ℝ) ⊆ {y : ℝ | 0 ≤ g.eval y} :=
    closure_minimal (fun y hy => h y hy) hclosed
  rw [(dense_compl_singleton r).closure_eq] at hsub
  exact hsub (Set.mem_univ x)

/-- If `(X - r) g` is nonnegative on the line, then `r` is a root of `g`: the point `r` is a
minimum of the product, and the derivative of the product at `r` is `g r`. -/
private theorem isRoot_of_nonneg (g : ℝ[X]) (r : ℝ) (h : ∀ x, 0 ≤ ((X - C r) * g).eval x) :
    g.IsRoot r := by
  have hmin : IsLocalMin (fun x => ((X - C r) * g).eval x) r :=
    Filter.Eventually.of_forall fun x => by simpa using h x
  have hd := hmin.deriv_eq_zero
  rw [Polynomial.deriv] at hd
  simpa using hd

/-- A nonnegative polynomial with a real root `r` is `(X - r) ^ 2` times a nonnegative
polynomial. -/
private theorem exists_factor_of_root (q : ℝ[X]) (h : ∀ x, 0 ≤ q.eval x) (r : ℝ)
    (hr : q.IsRoot r) : ∃ k : ℝ[X], q = (X - C r) ^ 2 * k ∧ ∀ x, 0 ≤ k.eval x := by
  obtain ⟨g, rfl⟩ := dvd_iff_isRoot.mpr hr
  obtain ⟨k, rfl⟩ := dvd_iff_isRoot.mpr (isRoot_of_nonneg g r h)
  refine ⟨k, by ring, eval_nonneg_of_ne k r fun x hx => ?_⟩
  have hpos : 0 < (x - r) ^ 2 := by
    have := sub_ne_zero.mpr hx
    positivity
  have hx' := h x
  have heq : ((X - C r) * ((X - C r) * k)).eval x = (x - r) ^ 2 * k.eval x := by
    simp only [eval_mul, eval_sub, eval_X, eval_C]
    ring
  rw [heq] at hx'
  exact nonneg_of_mul_nonneg_right hx' hpos

/-- A nonnegative polynomial of positive degree without a real root is a positive quadratic
`(X - r) ^ 2 + s ^ 2` times a nonnegative polynomial. -/
private theorem exists_factor_of_no_root (q : ℝ[X]) (h : ∀ x, 0 ≤ q.eval x)
    (hq : q.natDegree ≠ 0) (hr : ∀ r, ¬ q.IsRoot r) :
    ∃ (k : ℝ[X]) (r s : ℝ), q = ((X - C r) ^ 2 + C s ^ 2) * k ∧ ∀ x, 0 ≤ k.eval x := by
  have hdeg : q.degree ≠ 0 := fun h0 => hq (natDegree_eq_of_degree_eq_some h0)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ q hdeg
  have him : z.im ≠ 0 := by
    intro him
    have hzr : z = algebraMap ℝ ℂ z.re := Complex.ext (by simp) (by simp [him])
    rw [hzr, aeval_algebraMap_apply] at hz
    refine hr z.re ?_
    simpa using hz
  obtain ⟨k, hk⟩ := q.quadratic_dvd_of_aeval_eq_zero_im_ne_zero hz him
  have hquad : (X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) : ℝ[X])
      = (X - C z.re) ^ 2 + C z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [C_mul, C_add, C_ofNat]
    ring
  rw [hquad] at hk
  refine ⟨k, z.re, z.im, hk, fun x => ?_⟩
  have hx := h x
  rw [hk] at hx
  simp only [eval_mul, eval_add, eval_pow, eval_sub, eval_X, eval_C] at hx
  exact nonneg_of_mul_nonneg_right hx (by positivity)

end SumsOfSquares

open SumsOfSquares in
/-- A real polynomial that is nonnegative on the real line is a sum of two squares. -/
theorem exists_two_squares (q : ℝ[X]) (h : ∀ x : ℝ, 0 ≤ q.eval x) :
    ∃ a b : ℝ[X], q = a ^ 2 + b ^ 2 := by
  induction hn : q.natDegree using Nat.strong_induction_on generalizing q with
  | _ n ih =>
  by_cases h0 : q.natDegree = 0
  · obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp h0
    have hc : 0 ≤ c := by simpa using h 0
    exact ⟨C (√c), 0, by rw [← C_pow, Real.sq_sqrt hc]; simp⟩
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp at h0
  by_cases hr : ∃ r, q.IsRoot r
  · obtain ⟨r, hr⟩ := hr
    obtain ⟨k, hk, hk0⟩ := exists_factor_of_root q h r hr
    have hkne : k ≠ 0 := by
      rintro rfl
      simp [hk] at hq0
    have hdeg : q.natDegree = 2 + k.natDegree := by
      rw [hk, natDegree_mul (pow_ne_zero 2 (X_sub_C_ne_zero r)) hkne, natDegree_pow,
        natDegree_X_sub_C]
    obtain ⟨a, b, hab⟩ := ih k.natDegree (by omega) k hk0 rfl
    exact ⟨(X - C r) * a, (X - C r) * b, by rw [hk, hab]; ring⟩
  · obtain ⟨k, r, s, hk, hk0⟩ := exists_factor_of_no_root q h h0 (not_exists.mp hr)
    have hkne : k ≠ 0 := by
      rintro rfl
      simp [hk] at hq0
    have hquad : ((X - C r) ^ 2 + C s ^ 2 : ℝ[X]).natDegree = 2 := by
      rw [← C_pow, natDegree_add_C, natDegree_pow, natDegree_X_sub_C]
    have hquad0 : ((X - C r) ^ 2 + C s ^ 2 : ℝ[X]) ≠ 0 := by
      intro h'
      simp [h'] at hquad
    have hdeg : q.natDegree = 2 + k.natDegree := by
      rw [hk, natDegree_mul hquad0 hkne, hquad]
    obtain ⟨a, b, hab⟩ := ih k.natDegree (by omega) k hk0 rfl
    exact ⟨(X - C r) * a - C s * b, (X - C r) * b + C s * a, by rw [hk, hab]; ring⟩

namespace SumsOfSquares

/-- In a sum of two squares of degree at most `2 d` each summand has degree at most `d`: the top
coefficients are squares and cannot cancel. -/
private theorem natDegree_le_of_sq_add_sq (d : ℕ) (a b : ℝ[X])
    (h : (a ^ 2 + b ^ 2).natDegree ≤ 2 * d) : a.natDegree ≤ d ∧ b.natDegree ≤ d := by
  by_contra hcon
  set n := max a.natDegree b.natDegree with hn
  have hdn : d < n := by omega
  have h0 : (a ^ 2 + b ^ 2).coeff (2 * n) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  rw [coeff_add, coeff_pow_of_natDegree_le (le_max_left _ _),
    coeff_pow_of_natDegree_le (le_max_right _ _)] at h0
  have ha : a.coeff n = 0 := by nlinarith [sq_nonneg (a.coeff n), sq_nonneg (b.coeff n)]
  have hb : b.coeff n = 0 := by nlinarith [sq_nonneg (a.coeff n), sq_nonneg (b.coeff n)]
  rcases max_choice a.natDegree b.natDegree with h' | h'
  · rw [hn, h', coeff_natDegree, leadingCoeff_eq_zero] at ha
    have h0' : a.natDegree = 0 := by rw [ha, natDegree_zero]
    omega
  · rw [hn, h', coeff_natDegree, leadingCoeff_eq_zero] at hb
    have h0' : b.natDegree = 0 := by rw [hb, natDegree_zero]
    omega

/-- Even and odd part: every polynomial of degree at most `d` is `e (y ^ 2) + y o (y ^ 2)`, with
`e` of degree at most `d / 2` and `o` of degree at most `(d - 1) / 2`. -/
private theorem exists_even_odd (d : ℕ) (a : ℝ[X]) (ha : a.natDegree ≤ d) :
    ∃ e o : ℝ[X], e.natDegree ≤ d / 2 ∧ o.natDegree ≤ (d - 1) / 2 ∧
      ∀ y : ℝ, a.eval y = e.eval (y ^ 2) + y * o.eval (y ^ 2) := by
  refine ⟨contract 2 a, contract 2 a.divX, ?_, ?_, fun y => ?_⟩
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
    rw [coeff_contract two_ne_zero]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
    rw [coeff_contract two_ne_zero, coeff_divX]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  · have hsplit : a = expand ℝ 2 (contract 2 a) + X * expand ℝ 2 (contract 2 a.divX) := by
      ext n
      rw [coeff_add, coeff_expand two_pos, coeff_contract two_ne_zero]
      rcases n with _ | n
      · simp
      rw [coeff_X_mul, coeff_expand two_pos, coeff_contract two_ne_zero, coeff_divX]
      rcases Nat.even_or_odd n with hn | hn
      · have h1 : 2 ∣ n := hn.two_dvd
        have h2 : ¬ 2 ∣ n + 1 := by omega
        simp [h1, h2, Nat.div_mul_cancel h1]
      · have h1 : ¬ 2 ∣ n := by
          have := Nat.odd_iff.mp hn
          omega
        have h2 : 2 ∣ n + 1 := by omega
        simp [h1, h2, Nat.div_mul_cancel h2]
    conv_lhs => rw [hsplit]
    rw [eval_add, eval_mul, eval_X, expand_eval, expand_eval]

/-- The numerator of `p (y ^ 2 / (1 + y ^ 2))` over the denominator `(1 + y ^ 2) ^ d`. -/
private noncomputable def lift (d : ℕ) (p : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (d + 1), C (p.coeff k) * (X ^ (2 * k) * (1 + X ^ 2) ^ (d - k))

private theorem natDegree_lift_le (d : ℕ) (p : ℝ[X]) : (lift d p).natDegree ≤ 2 * d := by
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  have hk' : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : (1 + X ^ 2 : ℝ[X]).natDegree ≤ 2 := by compute_degree
  refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
  have h2 := natDegree_pow_le_of_le (d - k) h1
  rw [natDegree_X_pow]
  omega

private theorem eval_lift (d : ℕ) (p : ℝ[X]) (hp : p.natDegree ≤ d) (y : ℝ) :
    (lift d p).eval y = (1 + y ^ 2) ^ d * p.eval (y ^ 2 / (1 + y ^ 2)) := by
  have hy : (1 + y ^ 2) ≠ 0 := by positivity
  rw [lift, eval_finsetSum, eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [eval_mul, eval_C, eval_pow, eval_X, eval_add, eval_one]
  rw [← pow_sub_mul_pow (1 + y ^ 2) hk', div_pow, pow_mul]
  field_simp

/-- The substitution `x = y ^ 2 / (1 + y ^ 2)` turns a polynomial that is nonnegative on the unit
interval into one that is nonnegative on the line. The latter is even, so it is the sum of the
squares of the even parts and `y ^ 2` times the squares of the odd parts of two polynomials. -/
private theorem exists_half_line (d : ℕ) (p : ℝ[X]) (hp : p.natDegree ≤ d)
    (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p.eval x) :
    ∃ e o : Fin 2 → ℝ[X], (∀ i, (e i).natDegree ≤ d / 2) ∧ (∀ i, (o i).natDegree ≤ (d - 1) / 2) ∧
      ∀ y : ℝ, (1 + y ^ 2) ^ d * p.eval (y ^ 2 / (1 + y ^ 2)) =
        ∑ i, (e i).eval (y ^ 2) ^ 2 + y ^ 2 * ∑ i, (o i).eval (y ^ 2) ^ 2 := by
  have hq : ∀ y, 0 ≤ (lift d p).eval y := fun y => by
    rw [eval_lift d p hp]
    have hy : 0 < 1 + y ^ 2 := by positivity
    refine mul_nonneg (by positivity) (h _ ⟨by positivity, ?_⟩)
    rw [div_le_one hy]
    linarith
  obtain ⟨a, b, hab⟩ := exists_two_squares _ hq
  obtain ⟨ha, hb⟩ := natDegree_le_of_sq_add_sq d a b (hab ▸ natDegree_lift_le d p)
  obtain ⟨a0, a1, ha0, ha1, hae⟩ := exists_even_odd d a ha
  obtain ⟨b0, b1, hb0, hb1, hbe⟩ := exists_even_odd d b hb
  refine ⟨![a0, b0], ![a1, b1], ?_, ?_, fun y => ?_⟩
  · simp [Fin.forall_fin_two, ha0, hb0]
  · simp [Fin.forall_fin_two, ha1, hb1]
  · have h1 := eval_lift d p hp y
    have h2 := eval_lift d p hp (-y)
    rw [hab, eval_add, eval_pow, eval_pow, hae, hbe] at h1 h2
    rw [neg_sq] at h2
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith

/-- The polynomial `(1 - x) ^ n f (x / (1 - x))`. -/
private noncomputable def homog (n : ℕ) (f : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (f.coeff k) * (X ^ k * (1 - X) ^ (n - k))

private theorem natDegree_homog_le (n : ℕ) (f : ℝ[X]) : (homog n f).natDegree ≤ n := by
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : (1 - X : ℝ[X]).natDegree ≤ 1 := by compute_degree
  refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
  have h2 := natDegree_pow_le_of_le (n - k) h1
  rw [natDegree_X_pow]
  omega

private theorem eval_homog (n : ℕ) (f : ℝ[X]) (hf : f.natDegree ≤ n) (x : ℝ) (hx : 1 - x ≠ 0) :
    (homog n f).eval x = (1 - x) ^ n * f.eval (x / (1 - x)) := by
  rw [homog, eval_finsetSum, eval_eq_sum_range' (Nat.lt_succ_of_le hf), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one]
  rw [← pow_sub_mul_pow (1 - x) hk', div_pow]
  field_simp

/-- The sum of squares on the half line, carried back to the open unit interval by
`t = x / (1 - x)`. -/
private theorem exists_unit_interval (d : ℕ) (p : ℝ[X]) (hp : p.natDegree ≤ d)
    (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p.eval x) :
    ∃ e o : Fin 2 → ℝ[X], (∀ i, (e i).natDegree ≤ d / 2) ∧ (∀ i, (o i).natDegree ≤ (d - 1) / 2) ∧
      ∀ x ∈ Set.Ioo (0 : ℝ) 1, p.eval x = (1 - x) ^ d *
        (∑ i, (e i).eval (x / (1 - x)) ^ 2 + x / (1 - x) * ∑ i, (o i).eval (x / (1 - x)) ^ 2) := by
  obtain ⟨e, o, he, ho, heq⟩ := exists_half_line d p hp h
  refine ⟨e, o, he, ho, fun x hx => ?_⟩
  have hx1 : 0 < 1 - x := by linarith [hx.2]
  have hy := heq (√(x / (1 - x)))
  rw [Real.sq_sqrt (div_nonneg hx.1.le hx1.le)] at hy
  have h1 : 1 + x / (1 - x) = (1 - x)⁻¹ := by
    field_simp
    ring
  have h2 : x / (1 - x) / (1 - x)⁻¹ = x := by
    field_simp
  rw [h1, h2] at hy
  rw [← hy, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hx1.ne', one_pow, one_mul]

/-- Two polynomials that agree on the open unit interval are equal. -/
private theorem eq_of_eval_eq_Ioo (p q : ℝ[X]) (h : ∀ x ∈ Set.Ioo (0 : ℝ) 1, p.eval x = q.eval x) :
    p = q :=
  eq_of_infinite_eval_eq p q ((Set.Ioo_infinite one_pos).mono h)

end SumsOfSquares

open SumsOfSquares in
/-- **Interval, even degree.** A polynomial of degree at most `2 K` that is nonnegative on `[0, 1]` is a sum
of two squares of degree at most `2 K` plus `x (1 - x)` times a sum of two squares of degree at most
`2 K - 2`. -/
theorem interval_squares_even (K : ℕ) (p : ℝ[X]) (hp : p.natDegree ≤ 2 * K)
    (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p.eval x) :
    ∃ A B : Fin 2 → ℝ[X], (∀ i, (A i).natDegree ≤ K) ∧ (∀ i, B i = 0 ∨ (B i).natDegree + 1 ≤ K) ∧
      p = ∑ i, A i ^ 2 + X * (1 - X) * ∑ i, B i ^ 2 := by
  rcases K with _ | K
  · obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp (Nat.le_zero.mp hp)
    have hc : 0 ≤ c := by simpa using h 0 (by simp)
    refine ⟨![C (√c), 0], fun _ => 0, by simp [Fin.forall_fin_two], by simp, ?_⟩
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← C_pow, Real.sq_sqrt hc]
    simp
  obtain ⟨e, o, he, ho, heq⟩ := exists_unit_interval _ p hp h
  refine ⟨fun i => homog (K + 1) (e i), fun i => homog K (o i),
    fun i => natDegree_homog_le _ _,
    fun i => Or.inr (Nat.succ_le_succ (natDegree_homog_le _ _)),
    eq_of_eval_eq_Ioo _ _ fun x hx => ?_⟩
  have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have he' : ∀ i, (e i).natDegree ≤ K + 1 := fun i => (he i).trans (by omega)
  have ho' : ∀ i, (o i).natDegree ≤ K := fun i => (ho i).trans (by omega)
  rw [heq x hx]
  simp only [Fin.sum_univ_two, eval_add, eval_mul, eval_pow, eval_sub, eval_one, eval_X,
    eval_homog _ _ (he' _) x hx1, eval_homog _ _ (ho' _) x hx1]
  generalize (e 0).eval (x / (1 - x)) = e0
  generalize (e 1).eval (x / (1 - x)) = e1
  generalize (o 0).eval (x / (1 - x)) = o0
  generalize (o 1).eval (x / (1 - x)) = o1
  field_simp
  ring

open SumsOfSquares in
/-- **Interval, odd degree.** A polynomial of degree at most `2 K + 1` that is nonnegative on `[0, 1]` is `x`
times a sum of two squares plus `1 - x` times a sum of two squares, all of degree at most `2 K`. -/
theorem interval_squares_odd (K : ℕ) (p : ℝ[X]) (hp : p.natDegree ≤ 2 * K + 1)
    (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p.eval x) :
    ∃ A B : Fin 2 → ℝ[X], (∀ i, (A i).natDegree ≤ K) ∧ (∀ i, (B i).natDegree ≤ K) ∧
      p = X * ∑ i, A i ^ 2 + (1 - X) * ∑ i, B i ^ 2 := by
  obtain ⟨e, o, he, ho, heq⟩ := exists_unit_interval _ p hp h
  refine ⟨fun i => homog K (o i), fun i => homog K (e i),
    fun i => natDegree_homog_le _ _, fun i => natDegree_homog_le _ _,
    eq_of_eval_eq_Ioo _ _ fun x hx => ?_⟩
  have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have he' : ∀ i, (e i).natDegree ≤ K := fun i => (he i).trans (by omega)
  have ho' : ∀ i, (o i).natDegree ≤ K := fun i => (ho i).trans (by omega)
  rw [heq x hx]
  simp only [Fin.sum_univ_two, eval_add, eval_mul, eval_pow, eval_sub, eval_one, eval_X,
    eval_homog _ _ (he' _) x hx1, eval_homog _ _ (ho' _) x hx1]
  generalize (e 0).eval (x / (1 - x)) = e0
  generalize (e 1).eval (x / (1 - x)) = e1
  generalize (o 0).eval (x / (1 - x)) = o0
  generalize (o 1).eval (x / (1 - x)) = o1
  field_simp
  ring

end GatingSDP
