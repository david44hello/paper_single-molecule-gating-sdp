-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Defs.Formulas
public import GatingSDP.Proofs.Covariance
public import GatingSDP.Proofs.Conditioning
public import GatingSDP.Proofs.Discrete
public import GatingSDP.Proofs.Sampling
public import GatingSDP.Proofs.Dwell
public import GatingSDP.Proofs.Kernel
public import Mathlib.Analysis.Matrix.Order

/-!
# The printed factorizations of the covariance
-/

@[expose] public section

namespace GatingSDP

open Matrix MeasureTheory ProbabilityTheory Asymptotics Filter Topology

universe u

namespace Factor

section General

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

open scoped MatrixOrder in
/-- A positive semidefinite real matrix has a positive semidefinite square root. -/
private theorem root_psd (A : Matrix n n ℝ) (hA : A.PosSemidef) :
    ∃ T : Matrix n n ℝ, T.PosSemidef ∧ T * T = A :=
  ⟨CFC.sqrt A, (CFC.sqrt_nonneg A).posSemidef, CFC.sqrt_mul_sqrt_self A hA.nonneg⟩

/-- A positive definite real matrix has a positive definite square root. -/
private theorem root_pd (A : Matrix n n ℝ) (hA : A.PosDef) :
    ∃ R : Matrix n n ℝ, R.PosDef ∧ R * R = A := by
  obtain ⟨R, hR, he⟩ := root_psd A hA.posSemidef
  refine ⟨R, hR.posDef_iff_isUnit.mpr ?_, he⟩
  have hu : IsUnit (R * R) := he ▸ hA.isUnit
  exact isUnit_of_mul_isUnit_left hu

/-- The factor `B = A R⁻¹` for a positive definite root `R` of `D`: it has the rank of `A`, it sends
`x = R a` to `A a`, `‖x‖² = a · D a`, and `B Bᵀ = A D⁻¹ Aᵀ`. If `Aᵀ o = D a`, then `x = Bᵀ o`. -/
private theorem split_core (A : Matrix m n ℝ) (D R : Matrix n n ℝ) (hR : R.PosDef)
    (hD : R * R = D) (a : n → ℝ) (o : m → ℝ) (ho : Aᵀ *ᵥ o = D *ᵥ a) :
    (A * R⁻¹).rank = A.rank ∧ (A * R⁻¹) *ᵥ (R *ᵥ a) = A *ᵥ a ∧
    (R *ᵥ a) ⬝ᵥ (R *ᵥ a) = a ⬝ᵥ (D *ᵥ a) ∧ R *ᵥ a = (A * R⁻¹)ᵀ *ᵥ o ∧
    (A * R⁻¹) * (A * R⁻¹)ᵀ = A * D⁻¹ * Aᵀ := by
  have hu : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det _).mp hR.isUnit
  have hs : Rᵀ = R := real_symm hR.posSemidef
  have hB : (A * R⁻¹)ᵀ = R⁻¹ * Aᵀ := by rw [transpose_mul, transpose_nonsing_inv, hs]
  refine ⟨rank_mul_eq_left_of_isUnit_det _ _ (Matrix.isUnit_nonsing_inv_det _ hu), ?_, ?_, ?_, ?_⟩
  · rw [mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
  · rw [← hD, ← mulVec_mulVec, dotProduct_mulVec a, ← mulVec_transpose, hs]
  · rw [hB, ← mulVec_mulVec, ho, ← hD, mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  · rw [hB, ← hD, Matrix.mul_inv_rev]
    simp only [Matrix.mul_assoc]

/-- If `v` is an eigenvector of `−S ≻ 0` for `κ`, then `e^{S t} v = e^{−κ t} v`. -/
private theorem exp_eigen (S : Matrix n n ℝ) (hS : (-S).PosDef) (v : n → ℝ) (κ : ℝ)
    (hv : (-S) *ᵥ v = κ • v) (t : ℝ) :
    NormedSpace.exp (t • S) *ᵥ v = Real.exp (-κ * t) • v := by
  let U : Matrix n n ℝ := hS.1.eigenvectorUnitary.val
  refine dotProduct_eq _ _ fun w => ?_
  rw [dotProduct_comm, dotProduct_comm _ w, dotProduct_smul, smul_eq_mul]
  have h0 : w ⬝ᵥ v = ∑ i, (Uᵀ *ᵥ w) i * (Uᵀ *ᵥ v) i := by
    have h := exp_bilinear S hS w v 0
    simpa only [zero_smul, NormedSpace.exp_zero, one_mulVec, mul_zero, Real.exp_zero, one_mul]
      using h
  rw [h0, exp_bilinear S hS, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : κ * (Uᵀ *ᵥ v) i = hS.1.eigenvalues i * (Uᵀ *ᵥ v) i := by
    rw [← eigen_action S hS v i, hv, mulVec_smul]
    rfl
  change (Uᵀ *ᵥ w) i * (_ * (Uᵀ *ᵥ v) i) = _
  rcases eq_or_ne ((Uᵀ *ᵥ v) i) 0 with hz | hz
  · rw [hz, mul_zero, mul_zero, mul_zero]
  · rw [← mul_right_cancel₀ hz h]
    ring

/-- The centered Gram matrix of the rows of `F`, for any vector `b` and any number `p`. -/
private theorem outer_center [DecidableEq m] (F : Matrix m n ℝ) (b : n → ℝ) (p : ℝ) :
    p⁻¹ • (F * Fᵀ) - vecMulVec (p⁻¹ • (F *ᵥ b)) (p⁻¹ • (F *ᵥ b)) =
      p⁻¹ • (F * (1 - p⁻¹ • vecMulVec b b) * Fᵀ) := by
  simpa only [Matrix.one_mul, transpose_one, Matrix.mul_one, one_mulVec] using
    gram_identity F (1 : Matrix m m ℝ) b p

omit [Fintype m] in
/-- A matrix of rank `0` is `0`. -/
private theorem eq_zero_of_rank (A : Matrix m n ℝ) (hA : A.rank = 0) : A = 0 := by
  have h : A.mulVecLin = 0 := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hA)
  ext i j
  simpa using congrFun (LinearMap.congr_fun h (Pi.single j 1)) i

omit [Fintype m] [DecidableEq n] in
/-- A matrix with positive entries sends a positive vector to a positive vector. -/
private theorem mulVec_pos [Nonempty n] (A : Matrix m n ℝ) (hA : ∀ i j, 0 < A i j) (v : n → ℝ)
    (hv : ∀ j, 0 < v j) (i : m) : 0 < (A *ᵥ v) i :=
  Finset.sum_pos (fun j _ => mul_pos (hA i j) (hv j)) Finset.univ_nonempty

/-- The same for the powers of a square matrix. -/
private theorem pow_mulVec_pos [Nonempty n] (A : Matrix n n ℝ) (hA : ∀ i j, 0 < A i j) (v : n → ℝ)
    (hv : ∀ j, 0 < v j) (k : ℕ) : ∀ i, 0 < (A ^ k *ᵥ v) i := by
  induction k with
  | zero => simpa only [pow_zero, one_mulVec] using hv
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec]
    exact mulVec_pos A hA _ ih

end General

end Factor

namespace ReversibleCTMC

variable {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C]
variable {Ω : Type*} [MeasurableSpace Ω]

omit [DecidableEq O] [DecidableEq C] in
/-- **Section 2.1.** `π` is stationary, and it is the only solution of `pᵀ Q = 0` with sum `1`. -/
theorem sec_2_1_stationary_proof (X : ReversibleCTMC O C) :
    (∀ j, ∑ i, X.pi i * X.Q i j = 0) ∧
    ∀ p : O ⊕ C → ℝ, (∀ j, ∑ i, p i * X.Q i j = 0) → ∑ i, p i = 1 → p = X.pi := by
  constructor
  · intro j
    simp only [X.detailedBalance _ j, ← Finset.mul_sum, X.rowSum_zero, mul_zero]
  · intro p hp hsum
    rcases isEmpty_or_nonempty (O ⊕ C) with _ | ⟨⟨z⟩⟩
    · exact Subsingleton.elim _ _
    let v (i : O ⊕ C) : ℝ := p i / X.sqrtPi i
    have hv : X.S *ᵥ v = 0 := by
      ext j
      have he (i : O ⊕ C) : X.S j i * v i = p i * X.Q i j / X.sqrtPi j := by
        have hs : X.S j i = X.S i j := congrFun (congrFun X.S_symmetric i) j
        rw [hs, S, of_apply]
        have hi := (X.sqrt_pos i).ne'
        have hj := (X.sqrt_pos j).ne'
        simp only [v]
        field_simp
      rw [mulVec, dotProduct, Pi.zero_apply]
      simp only [he, ← Finset.sum_div, hp, zero_div]
    let c : ℝ := v z / X.sqrtPi z
    have hw : X.S *ᵥ (v - c • X.sqrtPi) = 0 := by
      rw [mulVec_sub, mulVec_smul, hv, X.S_stationary, smul_zero, sub_zero]
    have h0 := X.zero_of_grounded (v - c • X.sqrtPi) z
      (by simp only [c, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        div_mul_cancel₀ _ (X.sqrt_pos z).ne', sub_self])
      (by rw [neg_mulVec, hw, neg_zero, dotProduct_zero])
    have hc (i : O ⊕ C) : p i = c * X.pi i := by
      have h := sub_eq_zero.mp (congrFun h0 i)
      rw [Pi.smul_apply, smul_eq_mul, div_eq_iff (X.sqrt_pos i).ne'] at h
      rw [h, mul_assoc, ← sq, X.sqrt_sq]
    have h1 : c = 1 := by
      simp only [hc, ← Finset.mul_sum, X.pi_sum_one, mul_one] at hsum
      exact hsum
    ext i
    rw [hc, h1, one_mul]

/-- **Definition 2.1**, "equivalently": for any matrix `Q` and any positive vector `π`, detailed
balance holds if and only if `Π^{1/2} Q Π^{-1/2}` is symmetric. -/
theorem def_2_1_balance_proof {S : Type*} [Fintype S] (Q : Matrix S S ℝ) (p : S → ℝ)
    (hp : ∀ i, 0 < p i) :
    (∀ i j, p i * Q i j = p j * Q j i) ↔
      (Matrix.of fun i j => √(p i) * Q i j / √(p j)).IsSymm := by
  have key (i j : S) : √(p i) * Q i j / √(p j) = √(p j) * Q j i / √(p i) ↔
      p i * Q i j = p j * Q j i := by
    rw [div_eq_div_iff (Real.sqrt_pos.mpr (hp j)).ne' (Real.sqrt_pos.mpr (hp i)).ne']
    have hi := Real.mul_self_sqrt (hp i).le
    have hj := Real.mul_self_sqrt (hp j).le
    rw [show √(p i) * Q i j * √(p i) = √(p i) * √(p i) * Q i j by ring,
      show √(p j) * Q j i * √(p j) = √(p j) * √(p j) * Q j i by ring, hi, hj]
  constructor
  · intro h
    ext i j
    exact (key j i).mpr (h j i)
  · intro h i j
    exact (key i j).mp (congrFun (congrFun h j) i)

omit [DecidableEq C] in
/-- **Theorem 2.2(1)**, the weights: with an orthonormal basis of eigenvectors `v_a` of `S_OO`,
`S_OO v_a = −λ_a v_a`, `λ_a > 0`, the open-dwell density is `∑_a (u_Oᵀ v_a)² / J · e^{−λ_a t}`. -/
theorem thm_2_2_1_weights_proof [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) :
    ∃ (lam : O → ℝ) (v : O → O → ℝ), (∀ a b, v a ⬝ᵥ v b = if a = b then 1 else 0) ∧
      (∀ a, X.SOO *ᵥ v a = -lam a • v a) ∧ (∀ a, 0 < lam a) ∧
      (∀ t : ℝ, X.fO t = ∑ a, (X.uO ⬝ᵥ v a) ^ 2 / X.J * Real.exp (-lam a * t)) ∧
      ∑ a, (X.uO ⬝ᵥ v a) ^ 2 / X.J / lam a = 1 := by
  have hS := X.open_pd
  let U : Matrix O O ℝ := hS.1.eigenvectorUnitary.val
  have hU : Uᵀ * U = 1 := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hS.1.eigenvectorUnitary
  have hU' : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  have hdot (a : O) : X.uO ⬝ᵥ Uᵀ a = (Uᵀ *ᵥ X.uO) a := dotProduct_comm _ _
  refine ⟨hS.1.eigenvalues, Uᵀ, ?_, ?_, hS.eigenvalues_pos, ?_, ?_⟩
  · intro a b
    have h := congrFun (congrFun hU a) b
    rw [one_apply] at h
    exact h
  · intro a
    have h := hS.1.mulVec_eigenvectorBasis a
    rw [← hS.1.eigenvectorUnitary_transpose_apply a, neg_mulVec] at h
    rw [neg_smul, ← h, neg_neg]
  · intro t
    rw [fO, exp_bilinear X.SOO hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hdot]
    change X.J⁻¹ * ((Uᵀ *ᵥ X.uO) a * (_ * (Uᵀ *ᵥ X.uO) a)) = _
    ring
  · have he (a : O) : (X.uO ⬝ᵥ Uᵀ a) ^ 2 / X.J / hS.1.eigenvalues a =
        (Uᵀ *ᵥ X.aO) a * (Uᵀ *ᵥ X.uO) a / X.J := by
      have h : (Uᵀ *ᵥ X.uO) a = hS.1.eigenvalues a * (Uᵀ *ᵥ X.aO) a := by
        rw [← X.uO_flux]
        exact eigen_action X.SOO hS X.aO a
      have hl := (hS.eigenvalues_pos a).ne'
      have hJ := X.J_pos.ne'
      rw [hdot, h]
      field_simp
    simp only [he, ← Finset.sum_div]
    have hs : ∑ a, (Uᵀ *ᵥ X.aO) a * (Uᵀ *ᵥ X.uO) a = X.J := by
      change (Uᵀ *ᵥ X.aO) ⬝ᵥ (Uᵀ *ᵥ X.uO) = _
      rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hU', one_mulVec, X.J_eq]
    rw [hs, div_self X.J_pos.ne']

/-- **Theorem 2.4(1), (2)**, the factorization. With the positive definite root `R` of `−S_CC`,
`B = S_OC R⁻¹` and `x = R Π_C^{1/2} 𝟙_C`: `rank B = r_gw`, `B x = u_O`, `‖x‖² = J`,
`x = Bᵀ Π_O^{1/2} 𝟙_O`, and `C_OO = J⁻¹ V B (I − x xᵀ/‖x‖²) Bᵀ Vᵀ` for every probe matrix `V`. In the
jointly conditioned case, with `F = V B/√J` and `b = Bᵀ r/√J` for the retention row `r`:
`p = ‖b‖²` and `C_OO^cond = p⁻¹ F (I − b bᵀ/p) Fᵀ`. -/
theorem thm_2_4_1_factor_proof [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) :
    ∃ R : Matrix C C ℝ, R.PosDef ∧ R * R = -X.SCC ∧
      (let B := X.SOC * R⁻¹
       let x := R *ᵥ X.aC
       1 ≤ X.gatewayRank ∧ B.rank = X.gatewayRank ∧ B *ᵥ x = X.uO ∧ x ⬝ᵥ x = X.J ∧ x = Bᵀ *ᵥ X.aO ∧
       (∀ (m : ℕ) (V : Matrix (Fin m) O ℝ),
         X.covOO V = X.J⁻¹ • (V * B * (1 - (x ⬝ᵥ x)⁻¹ • vecMulVec x x) * Bᵀ * Vᵀ)) ∧
       ∀ (t0 : ℝ), 0 ≤ t0 → ∀ (m : ℕ) (V : Matrix (Fin m) O ℝ),
         let F := (√X.J)⁻¹ • (V * B)
         let b := (√X.J)⁻¹ • (Bᵀ *ᵥ X.retO t0)
         X.pJoint t0 = b ⬝ᵥ b ∧
         X.covOOcond t0 V =
           (X.pJoint t0)⁻¹ • (F * (1 - (X.pJoint t0)⁻¹ • vecMulVec b b) * Fᵀ)) := by
  obtain ⟨R, hR, hRR⟩ := Factor.root_pd _ X.closed_pd
  obtain ⟨h1, h2, h3, h4, h5⟩ := Factor.split_core X.SOC _ R hR hRR X.aC X.aO
    (by rw [← X.SCO_eq, X.uC_flux]; rfl)
  rw [X.uC_flux, ← X.J_eq_C] at h3
  rw [← X.SCO_eq, ← KOO] at h5
  have hrank := (Nat.le_add_left 1 _).trans (X.covariance_bounds (0 : Matrix (Fin 1) O ℝ)).2.2
  refine ⟨R, hR, hRR, hrank, h1.trans X.SOC_rank, h2, h3, h4, ?_, ?_⟩
  · intro m V
    have h := gram_identity (X.SOC * R⁻¹) V (R *ᵥ X.aC) X.J
    rw [Matrix.mul_assoc V _ (X.SOC * R⁻¹)ᵀ, h5, h2] at h
    rw [h3]
    exact h
  · intro t0 _ m V
    generalize X.SOC * R⁻¹ = B at h5
    have hs : (√X.J)⁻¹ * (√X.J)⁻¹ = X.J⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt X.J_pos.le]
    constructor
    · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, hs, pJoint,
        ← h5, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    · have h := Factor.outer_center ((√X.J)⁻¹ • (V * B)) ((√X.J)⁻¹ • (Bᵀ *ᵥ X.retO t0))
        (X.pJoint t0)
      have hF : ((√X.J)⁻¹ • (V * B)) * ((√X.J)⁻¹ • (V * B))ᵀ = X.GOO V := by
        rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs, transpose_mul, GOO,
          ← h5]
        simp only [Matrix.mul_assoc]
      have hb : ((√X.J)⁻¹ • (V * B)) *ᵥ ((√X.J)⁻¹ • (Bᵀ *ᵥ X.retO t0)) =
          X.J⁻¹ • (V *ᵥ (X.KOO *ᵥ X.retO t0)) := by
        rw [smul_mulVec, mulVec_smul, smul_smul, hs, ← h5]
        simp only [mulVec_mulVec, Matrix.mul_assoc]
      rw [hF, hb] at h
      exact h

/-- **Theorem 2.4(2)**, "equality possible": if `r_gw = 1`, or if all open states have the same exit
rate (the open class is lumpable), then the two retention events are uncorrelated,
`p = ℙ(T^O ≥ t₀)²`. -/
theorem thm_2_4_2_equality_proof [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C)
    (hr : X.gatewayRank = 1 ∨ ∃ κ : ℝ, X.uO = κ • X.aO) (t0 : ℝ) (ht0 : 0 ≤ t0) :
    X.pJoint t0 = X.survO t0 ^ 2 := by
  rcases hr with hr | ⟨κ, hκ⟩
  · let V : Matrix (Fin 1) O ℝ := Matrix.of fun _ => X.retO t0
    obtain ⟨_, _, hrank⟩ := X.covariance_bounds V
    rw [hr] at hrank
    have h0 : X.covOO V = 0 := Factor.eq_zero_of_rank _ (by omega)
    have hG : X.GOO V 0 0 = X.pJoint t0 := by
      rw [GOO, Matrix.smul_apply, smul_eq_mul, pJoint, Matrix.mul_assoc, Matrix.mul_apply,
        dotProduct]
      rfl
    have hm : X.muO V 0 = X.survO t0 := by
      rw [X.survival_ret]
      rfl
    have h := congrFun (congrFun h0 0) 0
    rw [covOO, Matrix.sub_apply, vecMulVec_apply, hG, hm, Matrix.zero_apply] at h
    rw [sq]
    exact sub_eq_zero.mp h
  · have hret : X.retO t0 = Real.exp (-κ * t0) • X.aO := by
      have he := Factor.exp_eigen X.SOO X.open_pd X.aO κ (X.uO_flux.trans hκ) t0
      have hu : NormedSpace.exp (t0 • X.SOO) *ᵥ X.uO = Real.exp (-κ * t0) • X.uO := by
        rw [hκ, mulVec_smul, he, smul_comm]
      rw [retO, hu, mulVec_smul, X.inv_open]
    rw [pJoint, X.survival_ret, hret, mulVec_smul, X.KOO_flux, smul_dotProduct, smul_dotProduct,
      dotProduct_smul, ← X.J_eq]
    simp only [smul_eq_mul]
    have hJ := X.J_pos.ne'
    field_simp

/-- All entries of `M = e^{S h}` are positive. -/
private theorem M_entry_pos (X : ReversibleCTMC O C) (h : ℝ) (hh : 0 < h) (i j : O ⊕ C) :
    0 < X.M h i j := by
  rw [X.M_eq_P]
  exact div_pos (mul_pos (X.sqrt_pos i) (X.thm_2_3_1_irreducible_proof h hh i j)) (X.sqrt_pos j)

/-- The vector `w` of the box has positive entries. -/
private theorem wBox_pos [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) (h : ℝ) (hh : 0 < h)
    (LO : ℕ) (hLO : 1 ≤ LO) (o : O) : 0 < X.wBox h LO o := by
  have hu : ∀ i, 0 < X.uODT h i := Factor.mulVec_pos (X.MOC h)
    (fun i j => X.M_entry_pos h hh (.inl i) (.inr j)) _ fun j => X.sqrt_pos (.inr j)
  rw [wBox, Finset.sum_apply]
  exact Finset.sum_pos (fun k _ => Factor.pow_mulVec_pos (X.MOO h)
    (fun i j => X.M_entry_pos h hh (.inl i) (.inl j)) _ hu (k - 1) o)
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hLO⟩⟩

/-- The box has positive probability: `wᵀ K_{L_C} w ≥ ‖M_CO w‖² > 0`. -/
private theorem box_form_pos [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) (h : ℝ)
    (hh : 0 < h) (LO LC : ℕ) (hLO : 1 ≤ LO) (hLC : 1 ≤ LC) :
    0 < X.wBox h LO ⬝ᵥ (X.KBox h LC *ᵥ X.wBox h LO) := by
  have hinv := (Matrix.isUnit_iff_isUnit_det _).mp (X.MCC_strict h hh).2.isUnit
  have hsum : (∑ i ∈ Finset.range LC, X.MCC h ^ i).PosDef := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hLC
    rw [Finset.sum_range_succ', pow_zero]
    exact PosDef.posSemidef_add
      (posSemidef_sum _ fun i _ => (X.MCC_strict h hh).1.posSemidef.pow (i + 1)) PosDef.one
  have hy : X.MCO h *ᵥ X.wBox h LO ≠ 0 := by
    intro h0
    have hp := Factor.mulVec_pos (X.MCO h) (fun i j => X.M_entry_pos h hh (.inr i) (.inl j)) _
      (X.wBox_pos h hh LO hLO) (Classical.arbitrary C)
    rw [h0] at hp
    exact lt_irrefl _ hp
  have hp := hsum.dotProduct_mulVec_pos hy
  rw [star_trivial] at hp
  rw [KBox, ← geom_sum_mul_neg, Matrix.mul_assoc _ (1 - _) _, Matrix.mul_nonsing_inv _ hinv,
    Matrix.mul_one, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
    ← X.MCO_eq]
  exact hp

/-- **Theorem 2.4(3), (4)**, the factorizations in the frames. With the positive definite root `R` of
`I − M_CC`, `B = M_OC R⁻¹` and `x = R Π_C^{1/2} 𝟙_C = Bᵀ Π_O^{1/2} 𝟙_O`, the covariance is
`J_DT⁻¹ V B (I − x xᵀ/‖x‖²) Bᵀ Vᵀ`. With the positive semidefinite root `T` of `K_{L_C}` and
`t = T w`, the box covariance is `(p_box J_DT)⁻¹ V T (I − t tᵀ/‖t‖²) T Vᵀ`. -/
theorem thm_2_4_3_factor_proof [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) (h : ℝ) (hh : 0 < h) :
    (∃ R : Matrix C C ℝ, R.PosDef ∧ R * R = 1 - X.MCC h ∧
      (let B := X.MOC h * R⁻¹
       let x := R *ᵥ X.aC
       B.rank = X.gatewayRankDT h ∧ B *ᵥ x = X.uODT h ∧ x ⬝ᵥ x = X.JDT h ∧ x = Bᵀ *ᵥ X.aO ∧
       ∀ (m : ℕ) (V : Matrix (Fin m) O ℝ),
         X.covOODT h V = (X.JDT h)⁻¹ • (V * B * (1 - (x ⬝ᵥ x)⁻¹ • vecMulVec x x) * Bᵀ * Vᵀ))) ∧
    ∀ LO LC : ℕ, 1 ≤ LO → 1 ≤ LC →
      ∃ T : Matrix O O ℝ, T.PosSemidef ∧ T * T = X.KBox h LC ∧
        (let t := T *ᵥ X.wBox h LO
         t ⬝ᵥ t = X.pBox h LO LC * X.JDT h ∧ 0 < t ⬝ᵥ t ∧
         ∀ (m n0 : ℕ) (z : Fin m → ℝ), 1 ≤ n0 →
           X.covBox h n0 LO LC z = (X.pBox h LO LC * X.JDT h)⁻¹ •
             (X.VBox h n0 LO z * T * (1 - (t ⬝ᵥ t)⁻¹ • vecMulVec t t) * T *
               (X.VBox h n0 LO z)ᵀ)) := by
  constructor
  · obtain ⟨R, hR, hRR⟩ := Factor.root_pd _ (X.MCC_strict h hh).2
    obtain ⟨h1, h2, h3, h4, h5⟩ := Factor.split_core (X.MOC h) _ R hR hRR X.aC X.aO
      (by rw [← X.MCO_eq, ← X.uCDT_eq]; rfl)
    rw [← X.MCO_eq, ← KDT] at h5
    have hx : (R *ᵥ X.aC) ⬝ᵥ (R *ᵥ X.aC) = X.JDT h := by
      rw [h3, ← X.uCDT_eq, X.JDT_eq, uODT, uCDT, X.MCO_eq, mulVec_transpose, dotProduct_mulVec,
        dotProduct_comm]
    refine ⟨R, hR, hRR, h1, h2, hx, h4, ?_⟩
    intro m V
    have hg := gram_identity (X.MOC h * R⁻¹) V (R *ᵥ X.aC) (X.JDT h)
    rw [Matrix.mul_assoc V _ (X.MOC h * R⁻¹)ᵀ, h5, h2] at hg
    rw [hx]
    exact hg
  · intro LO LC hLO hLC
    obtain ⟨T, hT, hTT⟩ := Factor.root_psd _ (X.box_psd h hh LC)
    have hs : Tᵀ = T := real_symm hT
    have hJ := X.JDT_pos h hh
    have hq : (T *ᵥ X.wBox h LO) ⬝ᵥ (T *ᵥ X.wBox h LO) =
        X.wBox h LO ⬝ᵥ (X.KBox h LC *ᵥ X.wBox h LO) := by
      rw [← hTT, ← mulVec_mulVec, dotProduct_mulVec (X.wBox h LO), ← mulVec_transpose, hs]
    have ht : (T *ᵥ X.wBox h LO) ⬝ᵥ (T *ᵥ X.wBox h LO) = X.pBox h LO LC * X.JDT h := by
      rw [hq, pBox, mul_right_comm, inv_mul_cancel₀ hJ.ne', one_mul]
    refine ⟨T, hT, hTT, ht, ?_, ?_⟩
    · rw [hq]
      exact X.box_form_pos h hh LO LC hLO hLC
    · intro m n0 z _
      have hg := gram_identity T (X.VBox h n0 LO z) (T *ᵥ X.wBox h LO) (X.pBox h LO LC * X.JDT h)
      rw [hs, Matrix.mul_assoc _ T T, mulVec_mulVec _ T T, hTT] at hg
      rw [ht, ← hg, covBox, muBox]
      simp only [smul_smul, ← mul_inv]

end ReversibleCTMC

end GatingSDP
