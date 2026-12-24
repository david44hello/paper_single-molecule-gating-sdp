-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Proofs.Generator
public import GatingSDP.Proofs.Stroboscopic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Order.Filter.AtTopBot.Field
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! # Positivity of `e^{Qh}` (Theorem 2.3(1)) and the large-step flux limit (Proposition 2.11) -/

open Matrix Filter Topology Unitary

namespace GatingSDP.Positivity
noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## The exponential series, entrywise -/

set_option backward.isDefEq.respectTransparency false in
theorem exp_hasSum (A : Matrix n n ℝ) :
    HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • A ^ k) (NormedSpace.exp A) := by
  open scoped Matrix.Norms.Operator in
  exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A

theorem exp_entry_hasSum (A : Matrix n n ℝ) (i j : n) :
    HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) * (A ^ k) i j) (NormedSpace.exp A i j) := by
  have h1 := (Pi.hasSum (f := fun k : ℕ => ((((k.factorial : ℝ)⁻¹) • A ^ k : Matrix n n ℝ) :
    n → n → ℝ))).mp (exp_hasSum A) i
  have h2 := Pi.hasSum.mp h1 j
  simpa only [Matrix.smul_apply, smul_eq_mul] using h2

theorem pow_entry_nonneg (A : Matrix n n ℝ) (hA : ∀ i j, 0 ≤ A i j) (k : ℕ) :
    ∀ i j, 0 ≤ (A ^ k) i j := by
  induction k with
  | zero =>
    intro i j
    rw [pow_zero, one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    intro i j
    rw [pow_succ, mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (hA l j)

theorem pow_entry_pos_of_path (A : Matrix n n ℝ) (hA : ∀ i j, 0 ≤ A i j) {R : n → n → Prop}
    (hR : ∀ a b, R a b → 0 < A a b) {i j : n} (hp : Relation.ReflTransGen R i j) :
    ∃ k : ℕ, 0 < (A ^ k) i j := by
  induction hp with
  | refl => exact ⟨0, by rw [pow_zero, one_apply_eq]; norm_num⟩
  | @tail b c _ hbc ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + 1, ?_⟩
    rw [pow_succ, mul_apply]
    exact lt_of_lt_of_le (mul_pos hk (hR _ _ hbc))
      (Finset.single_le_sum (f := fun l => (A ^ k) i l * A l c)
        (fun l _ => mul_nonneg (pow_entry_nonneg A hA k i l) (hA l c)) (Finset.mem_univ b))

theorem exp_entry_pos (A : Matrix n n ℝ) (hA : ∀ i j, 0 ≤ A i j) (t : ℝ) (ht : 0 < t)
    (i j : n) (k : ℕ) (hk : 0 < (A ^ k) i j) : 0 < NormedSpace.exp (t • A) i j := by
  have hterm : (fun m : ℕ => ((m.factorial : ℝ)⁻¹) * ((t • A) ^ m) i j) =
      fun m : ℕ => ((m.factorial : ℝ)⁻¹ * t ^ m) * (A ^ m) i j := by
    funext m
    rw [smul_pow, Matrix.smul_apply, smul_eq_mul]
    ring
  have hs := exp_entry_hasSum (t • A) i j
  rw [hterm] at hs
  have hnn (m : ℕ) : 0 ≤ ((m.factorial : ℝ)⁻¹ * t ^ m) * (A ^ m) i j :=
    mul_nonneg (mul_nonneg (by positivity) (pow_nonneg ht.le m)) (pow_entry_nonneg A hA m i j)
  exact lt_of_lt_of_le (mul_pos (mul_pos (by positivity) (pow_pos ht k)) hk)
    (le_hasSum hs k (fun m _ => hnn m))

/-- A constant diagonal commutes with everything. -/
theorem commute_const_diagonal (B : Matrix n n ℝ) (r : ℝ) :
    Commute B (diagonal fun _ => r) := by
  rw [← smul_one_eq_diagonal]
  exact (Commute.one_right B).smul_right r

/-- `e^{tQ}` has positive entries along positive-rate paths once `Q + c I ≥ 0`. -/
theorem exp_shift_pos (Q : Matrix n n ℝ) (c t : ℝ) (hc : 0 ≤ c) (ht : 0 < t)
    (hA : ∀ i j, 0 ≤ ((Q + diagonal fun _ => c : Matrix n n ℝ)) i j)
    (hirr : ∀ i j, Relation.ReflTransGen (fun a b => 0 < Q a b) i j) (i j : n) :
    0 < NormedSpace.exp (t • Q) i j := by
  set A : Matrix n n ℝ := Q + diagonal fun _ => c with hAdef
  have hsplit : t • Q = t • A + diagonal fun _ => -(t * c) := by
    ext a b
    simp only [hAdef, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, diagonal_apply]
    split_ifs <;> ring
  have hedge : ∀ a b, 0 < Q a b → 0 < A a b := by
    intro a b hab
    simp only [hAdef, Matrix.add_apply, diagonal_apply]
    split_ifs <;> linarith
  obtain ⟨k, hk⟩ := pow_entry_pos_of_path A hA hedge (hirr i j)
  rw [hsplit, Matrix.exp_add_of_commute _ _ (commute_const_diagonal _ _), Matrix.exp_diagonal,
    mul_diagonal]
  refine mul_pos (exp_entry_pos A hA t ht i j k hk) ?_
  rw [Pi.coe_exp, ← Real.exp_eq_exp_ℝ]
  exact Real.exp_pos _

/-! ## Spectral limit of a symmetric negative semidefinite semigroup -/

/-- Quadratic form in an orthogonal eigenbasis. -/
theorem quad_basis (V : Matrix n n ℝ) (e x y : n → ℝ) :
    x ⬝ᵥ ((V * diagonal e * Vᵀ) *ᵥ y) = ∑ k, (Vᵀ *ᵥ x) k * e k * (Vᵀ *ᵥ y) k := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem exp_decay_limit (r : ℝ) (hr : 0 ≤ r) :
    Tendsto (fun h : ℝ => Real.exp ((-h) * r)) atTop (𝓝 (if r = 0 then 1 else 0)) := by
  split_ifs with h0
  · simp only [h0, mul_zero, Real.exp_zero]
    exact tendsto_const_nhds
  · have hpos : 0 < r := lt_of_le_of_ne hr (Ne.symm h0)
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_mul_const hpos)

omit [DecidableEq n] in
theorem quad_limit (a b r : n → ℝ) (hr : ∀ k, 0 ≤ r k) :
    Tendsto (fun h : ℝ => ∑ k, a k * Real.exp ((-h) * r k) * b k) atTop
      (𝓝 (∑ k, a k * (if r k = 0 then 1 else 0) * b k)) :=
  tendsto_finsetSum _ fun k _ =>
    ((exp_decay_limit (r k) (hr k)).const_mul (a k)).mul_const (b k)

end

end GatingSDP.Positivity

namespace GatingSDP.ReversibleCTMC

open GatingSDP.Positivity

variable {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C]

/-! ## Theorem 2.3(1): positivity of `P = e^{Qh}` -/

private theorem diag_shift_nonneg (X : ReversibleCTMC O C) :
    ∀ i j, 0 ≤ ((X.Q + diagonal fun _ => ∑ k, |X.Q k k| : Matrix (O ⊕ C) (O ⊕ C) ℝ)) i j := by
  intro i j
  rw [Matrix.add_apply, diagonal_apply]
  split_ifs with hij
  · subst hij
    have h1 : |X.Q i i| ≤ ∑ k, |X.Q k k| :=
      Finset.single_le_sum (f := fun k => |X.Q k k|) (fun k _ => abs_nonneg _) (Finset.mem_univ i)
    linarith [neg_abs_le (X.Q i i)]
  · rw [add_zero]
    exact X.offDiag_nonneg i j hij

/-- **Theorem 2.3(1)**, irreducibility of `P`: every entry of `e^{Qh}` is positive. -/
private theorem irreducible_alt (X : ReversibleCTMC O C) (h : ℝ) (hh : 0 < h) :
    ∀ i j, 0 < X.P h i j := by
  intro i j
  exact exp_shift_pos X.Q (∑ k, |X.Q k k|) h
    (Finset.sum_nonneg fun k _ => abs_nonneg _) hh X.diag_shift_nonneg X.irreducible i j

/-! ## Proposition 2.11: the large-step flux limit -/

omit [DecidableEq O] [DecidableEq C] in
private theorem sqrtPi_dot_self (X : ReversibleCTMC O C) : X.sqrtPi ⬝ᵥ X.sqrtPi = 1 := by
  rw [dotProduct, ← X.pi_sum_one]
  exact Finset.sum_congr rfl fun i _ => Real.mul_self_sqrt (X.pi_pos i).le

omit [DecidableEq O] [DecidableEq C] in
/-- The kernel of `S` is spanned by `√π` (irreducibility). -/
private theorem kernel_span [Nonempty O] (X : ReversibleCTMC O C) (v : O ⊕ C → ℝ)
    (hv : (-X.S) *ᵥ v = 0) : v = (v ⬝ᵥ X.sqrtPi) • X.sqrtPi := by
  let z : O ⊕ C := Sum.inl (Classical.arbitrary O)
  let κ : ℝ := v z / X.sqrtPi z
  let w : O ⊕ C → ℝ := v - κ • X.sqrtPi
  have hstat : (-X.S) *ᵥ X.sqrtPi = 0 := by rw [neg_mulVec, X.S_stationary, neg_zero]
  have hwz : w z = 0 := by
    simp only [w, κ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [div_mul_cancel₀ _ (X.sqrt_pos z).ne', sub_self]
  have hw : (-X.S) *ᵥ w = 0 := by
    simp only [w, mulVec_sub, mulVec_smul, hv, hstat, smul_zero, sub_zero]
  have hw0 := X.zero_of_grounded w z hwz (by rw [hw, dotProduct_zero])
  have hvk : v = κ • X.sqrtPi := sub_eq_zero.mp hw0
  have hk : v ⬝ᵥ X.sqrtPi = κ := by
    rw [hvk, smul_dotProduct, X.sqrtPi_dot_self, smul_eq_mul, mul_one]
  rw [hk]
  exact hvk

/-- The limit of every quadratic form of `M(h) = e^{hS}` is that of `√π √πᵀ`. -/
private theorem M_quad_limit [Nonempty O] (X : ReversibleCTMC O C) (x y : O ⊕ C → ℝ) :
    Tendsto (fun h => x ⬝ᵥ (X.M h *ᵥ y)) atTop
      (𝓝 ((x ⬝ᵥ X.sqrtPi) * (y ⬝ᵥ X.sqrtPi))) := by
  have hA := X.generator_psd
  let U := hA.1.eigenvectorUnitary
  let r := hA.1.eigenvalues
  have hr : ∀ k, 0 ≤ r k := hA.eigenvalues_nonneg
  have hd : -X.S = conjStarAlgAut ℝ _ U (diagonal r) := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using hA.1.spectral_theorem
  let V : Matrix (O ⊕ C) (O ⊕ C) ℝ := U.val
  have hstar : star U.val = Vᵀ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have hVV : Vᵀ * V = 1 := by rw [← hstar]; exact coe_star_mul_self U
  have hVV' : V * Vᵀ = 1 := by rw [← hstar]; exact coe_mul_star_self U
  have hS : -X.S = V * diagonal r * Vᵀ := by rw [hd, conjStarAlgAut_apply, hstar]
  -- the semigroup in the eigenbasis
  have hM (h : ℝ) : X.M h = V * diagonal (fun k => Real.exp ((-h) * r k)) * Vᵀ := by
    have he := exp_in_basis U (-X.S) r hd (-h)
    rw [neg_smul_neg, conjStarAlgAut_apply, hstar] at he
    exact he
  have hform (h : ℝ) : x ⬝ᵥ (X.M h *ᵥ y) =
      ∑ k, (Vᵀ *ᵥ x) k * Real.exp ((-h) * r k) * (Vᵀ *ᵥ y) k := by
    rw [hM, quad_basis]
  simp_rw [hform]
  have hlim := quad_limit (Vᵀ *ᵥ x) (Vᵀ *ᵥ y) r hr
  convert hlim using 2
  -- identify the limit
  let ξ : O ⊕ C → ℝ := Vᵀ *ᵥ X.sqrtPi
  have hstat : (-X.S) *ᵥ X.sqrtPi = 0 := by rw [neg_mulVec, X.S_stationary, neg_zero]
  have hrξ (k : O ⊕ C) : r k * ξ k = 0 := by
    have hleft : Vᵀ * (-X.S) = diagonal r * Vᵀ := by
      rw [hS, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hVV, Matrix.one_mul]
    have h0 : diagonal r *ᵥ ξ = 0 := by
      simp only [ξ]
      rw [mulVec_mulVec, ← hleft, ← mulVec_mulVec, hstat, mulVec_zero]
    have hk := congrFun h0 k
    rwa [mulVec_diagonal] at hk
  have hcol (k : O ⊕ C) (hk : r k = 0) : (-X.S) *ᵥ (fun i => V i k) = 0 := by
    have hright : (-X.S) * V = V * diagonal r := by
      rw [hS, Matrix.mul_assoc, hVV, Matrix.mul_one]
    funext i
    have he := congrFun (congrFun hright i) k
    rw [mul_diagonal, hk, mul_zero] at he
    rw [Pi.zero_apply, ← he, mul_apply]
    rfl
  have hcoord (v : O ⊕ C → ℝ) (k : O ⊕ C) : (Vᵀ *ᵥ v) k = (fun i => V i k) ⬝ᵥ v := by
    simp only [mulVec, dotProduct, transpose_apply]
  have hterm (k : O ⊕ C) : (Vᵀ *ᵥ x) k * (if r k = 0 then 1 else 0) * (Vᵀ *ᵥ y) k =
      ξ k ^ 2 * ((x ⬝ᵥ X.sqrtPi) * (y ⬝ᵥ X.sqrtPi)) := by
    split_ifs with hk
    · have hspan := X.kernel_span _ (hcol k hk)
      have hξ : ξ k = (fun i => V i k) ⬝ᵥ X.sqrtPi := hcoord _ k
      rw [hcoord x k, hcoord y k, hspan, smul_dotProduct, smul_dotProduct, ← hξ,
        smul_eq_mul, smul_eq_mul, dotProduct_comm X.sqrtPi x, dotProduct_comm X.sqrtPi y]
      ring
    · have hξ0 : ξ k = 0 := (mul_eq_zero.mp (hrξ k)).resolve_left hk
      rw [hξ0]
      ring
  have hnorm : ∑ k, ξ k ^ 2 = 1 := by
    have h1 : ξ ⬝ᵥ ξ = X.sqrtPi ⬝ᵥ X.sqrtPi := by
      simp only [ξ]
      rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, mulVec_mulVec, hVV',
        one_mulVec]
    rw [X.sqrtPi_dot_self, dotProduct] at h1
    simpa only [sq] using h1
  rw [Finset.sum_congr rfl fun k _ => hterm k, ← Finset.sum_mul, hnorm, one_mul]

/-- `π_c P(c,o) = √π_c M(c,o) √π_o`, from `e^{hS} = Π^{1/2} e^{hQ} Π^{-1/2}`. -/
private theorem pi_P_eq (X : ReversibleCTMC O C) (h : ℝ) (i j : O ⊕ C) :
    X.pi i * X.P h i j = X.sqrtPi i * X.M h i j * X.sqrtPi j := by
  let D : Matrix (O ⊕ C) (O ⊕ C) ℝ := diagonal X.sqrtPi
  let Dinv : Matrix (O ⊕ C) (O ⊕ C) ℝ := diagonal fun k => (X.sqrtPi k)⁻¹
  have hDD : D * Dinv = 1 := by
    simp only [D, Dinv, diagonal_mul_diagonal]
    rw [← diagonal_one]
    congr 1
    funext k
    exact mul_inv_cancel₀ (X.sqrt_pos k).ne'
  have hinv : D⁻¹ = Dinv := inv_eq_right_inv hDD
  have hunit : IsUnit D := ⟨⟨D, Dinv, hDD, mul_eq_one_comm.mp hDD⟩, rfl⟩
  have hconj : h • X.S = D * (h • X.Q) * D⁻¹ := by
    rw [hinv]
    ext a b
    simp only [D, Dinv, S, Matrix.smul_apply, of_apply, smul_eq_mul, diagonal_mul, mul_diagonal]
    ring
  have hM : X.M h = D * X.P h * D⁻¹ := by
    rw [ReversibleCTMC.M, ReversibleCTMC.P, hconj, Matrix.exp_conj _ _ hunit]
  have hent : X.M h i j = X.sqrtPi i * X.P h i j * (X.sqrtPi j)⁻¹ := by
    rw [hM, hinv]
    simp only [D, Dinv, diagonal_mul, mul_diagonal]
  rw [hent, ← X.sqrt_sq i]
  have hj := (X.sqrt_pos j).ne'
  field_simp

/-- **Proposition 2.11**, the flux limit: `J_DT(h) → π_O^tot π_C^tot` as `h → ∞`. -/
public theorem prop_2_11_flux_limit_proof [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) :
    Tendsto (fun h => X.JDT h) atTop (𝓝 (X.piOtot * ∑ c, X.pi (Sum.inr c))) := by
  let x : O ⊕ C → ℝ := Sum.elim (fun _ => 0) fun c => X.sqrtPi (Sum.inr c)
  let y : O ⊕ C → ℝ := Sum.elim (fun o => X.sqrtPi (Sum.inl o)) fun _ => 0
  have hJ (h : ℝ) : X.JDT h = x ⬝ᵥ (X.M h *ᵥ y) := by
    simp only [JDT, x, y, dotProduct, mulVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add, Finset.mul_sum, X.pi_P_eq]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun o _ => by ring
  have hx : x ⬝ᵥ X.sqrtPi = ∑ c, X.pi (Sum.inr c) := by
    simp only [x, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul,
      Finset.sum_const_zero, zero_add]
    exact Finset.sum_congr rfl fun c _ => Real.mul_self_sqrt (X.pi_pos _).le
  have hy : y ⬝ᵥ X.sqrtPi = X.piOtot := by
    simp only [y, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul,
      Finset.sum_const_zero, add_zero, piOtot]
    exact Finset.sum_congr rfl fun o _ => Real.mul_self_sqrt (X.pi_pos _).le
  simp_rw [hJ]
  rw [mul_comm, ← hx, ← hy]
  exact X.M_quad_limit x y

end GatingSDP.ReversibleCTMC
