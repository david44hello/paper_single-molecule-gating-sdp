-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Defs.Formulas
public import GatingSDP.Proofs.GramIntegral
public import GatingSDP.Proofs.Laplace
public import GatingSDP.Proofs.Conditioning
public import GatingSDP.Proofs.Flux
public import GatingSDP.Proofs.Sampling
public import GatingSDP.Proofs.Covariance
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.Analysis.Matrix.Normed

/-!
# Laplace links between the matrix formulas and the joint densities
-/

@[expose] public section

namespace GatingSDP

open Matrix MeasureTheory ProbabilityTheory Asymptotics Filter Topology

universe u

namespace ReversibleCTMC

variable {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C]
variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### Auxiliary lemmas -/

section Aux

/-- Renaming the states commutes with the matrix exponential, for the operator norm. -/
private theorem exp_map_equiv {𝔸 𝔹 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    [NormedRing 𝔹] [NormedAlgebra ℝ 𝔹] (f : 𝔸 ≃+* 𝔹) (hf : Continuous f) (x : 𝔸) :
    NormedSpace.exp (f x) = f (NormedSpace.exp x) := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  let _ : Algebra ℚ 𝔹 := Algebra.compHom 𝔹 (algebraMap ℚ ℝ)
  exact (NormedSpace.map_exp f hf x).symm

open scoped Matrix.Norms.Operator in
/-- Renaming the states commutes with the matrix exponential. -/
private theorem exp_submatrix {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (e : n ≃ m) (A : Matrix m m ℝ) :
    NormedSpace.exp (A.submatrix e e) = (NormedSpace.exp A).submatrix e e :=
  exp_map_equiv (Matrix.reindexRingEquiv ℝ e.symm)
    (continuous_id.matrix_submatrix e e) A

/-- The integral of a probe against the last factor of a chain of matrices. -/
private theorem last_factor {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (S : Matrix n n ℝ) (hS : (-S).PosDef) (B : Matrix k n ℝ) (u : k → ℝ) (v : n → ℝ)
    (s c d : ℝ) (hs : 0 ≤ s) :
    (∫ t in Set.Ioi (0 : ℝ), c * Real.exp (-s * t) *
        (d * (u ⬝ᵥ (B * NormedSpace.exp (t • S)) *ᵥ v))) =
      d * (c * (u ⬝ᵥ B *ᵥ (v ᵥ* (s • (1 : Matrix n n ℝ) - S)⁻¹))) := by
  have ht : Sᵀ = S := neg_injective (by rw [← transpose_neg, real_symm hS.posSemidef])
  have he (t : ℝ) : u ⬝ᵥ (B * NormedSpace.exp (t • S)) *ᵥ v =
      v ⬝ᵥ NormedSpace.exp (t • S) *ᵥ (u ᵥ* B) := by
    rw [← mulVec_mulVec, dotProduct_mulVec u B, ← dotProduct_transpose_mulVec,
      ← Matrix.exp_transpose, transpose_smul, ht]
  simp_rw [he, show ∀ x y : ℝ, c * x * (d * y) = d * (c * (x * y)) from fun x y => by ring]
  rw [integral_const_mul, integral_const_mul, plain_integral S hS _ _ _ hs, dotProduct_comm,
    ← dotProduct_mulVec]

/-- The double integral of two probes against a product of two killed semigroups. -/
private theorem two_probes {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    (S : Matrix n n ℝ) (hS : (-S).PosDef) (T : Matrix k k ℝ) (hT : (-T).PosDef)
    (L : Matrix n k ℝ) (u : n → ℝ) (v : k → ℝ) (s s' d : ℝ) (hs : 0 ≤ s) (hs' : 0 ≤ s') :
    (∫ t in Set.Ioi (0 : ℝ), ∫ tc in Set.Ioi (0 : ℝ), Real.exp (-s * t) * Real.exp (-s' * tc) *
        (d * (u ⬝ᵥ (NormedSpace.exp (t • S) * L * NormedSpace.exp (tc • T)) *ᵥ v))) =
      d * ((u ᵥ* (s • (1 : Matrix n n ℝ) - S)⁻¹) ⬝ᵥ
        L *ᵥ (v ᵥ* (s' • (1 : Matrix k k ℝ) - T)⁻¹)) := by
  simp_rw [last_factor T hT _ u v s' _ d hs', ← mulVec_mulVec]
  rw [integral_const_mul, plain_integral S hS _ _ _ hs]

variable (X : ReversibleCTMC O C)

omit [DecidableEq O] [DecidableEq C] in
private theorem swap_J : X.swap.J = X.J := by
  unfold J
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => X.detailedBalance _ _

omit [DecidableEq O] [DecidableEq C] in
/-- Exchanging the two classes twice gives the chain back. -/
private theorem swap_twice : X.swap.swap = X := by
  have hq : X.swap.swap.Q = X.Q := by
    ext i j
    exact congrArg₂ X.Q (Sum.swap_swap i) (Sum.swap_swap j)
  have hp : X.swap.swap.pi = X.pi := funext fun i => congrArg X.pi (Sum.swap_swap i)
  generalize X.swap.swap = Y at hq hp
  cases X
  cases Y
  subst hq hp
  rfl

private theorem swap_P (h : ℝ) : X.swap.P h = (X.P h).submatrix Sum.swap Sum.swap :=
  exp_submatrix (Equiv.sumComm C O) (h • X.Q)

private theorem swap_M (h : ℝ) : X.swap.M h = (X.M h).submatrix Sum.swap Sum.swap :=
  exp_submatrix (Equiv.sumComm C O) (h • X.S)

private theorem swap_JDT (h : ℝ) : X.swap.JDT h = X.JDT h := by
  unfold JDT
  rw [Finset.sum_comm, X.swap_P]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => X.P_balance h _ _

private theorem swap_MOO (h : ℝ) : X.swap.MOO h = X.MCC h := by
  rw [MOO, swap_M]
  rfl

private theorem swap_uODT (h : ℝ) : X.swap.uODT h = X.uCDT h := by
  rw [uODT, MOC, swap_M]
  rfl

omit [DecidableEq C] in
private theorem swap_covOO {m : ℕ} (W : Matrix (Fin m) C ℝ) : X.swap.covOO W = X.covCC W := by
  simp only [covOO, covCC, GOO, GCC, muO, muC, swap_J]
  rfl

omit [DecidableEq C] in
private theorem exp_SOO_symm (t : ℝ) :
    (NormedSpace.exp (t • X.SOO))ᵀ = NormedSpace.exp (t • X.SOO) := by
  have hs : X.SOOᵀ = X.SOO := by
    ext i j
    exact congrFun (congrFun X.S_symmetric (Sum.inl i)) (Sum.inl j)
  rw [← Matrix.exp_transpose, transpose_smul, hs]

/-- The joint density of an open dwell and the closed dwell after it, read backwards. -/
private theorem density_reversed (t tc : ℝ) : X.fOC t tc = X.fCO tc t := by
  have hc : (NormedSpace.exp (tc • X.SCC))ᵀ = NormedSpace.exp (tc • X.SCC) :=
    X.swap.exp_SOO_symm tc
  rw [fOC, fCO, X.SCO_eq, ← dotProduct_transpose_mulVec, transpose_mul, transpose_mul,
    X.exp_SOO_symm, hc, Matrix.mul_assoc]

private theorem cross_gram [Nonempty O] [Nonempty C] {m k : ℕ} (s : Fin m → ℝ)
    (hs : ∀ a, 0 ≤ s a) (s' : Fin k → ℝ) (hs' : ∀ b, 0 ≤ s' b) (a : Fin m) (b : Fin k) :
    X.GOC (X.VO s) (X.VC s') a b = ∫ t in Set.Ioi 0, ∫ tc in Set.Ioi 0,
      Real.exp (-s a * t) * Real.exp (-s' b * tc) * X.fOC t tc := by
  simp_rw [fOC]
  rw [two_probes _ X.open_pd _ X.closed_pd _ _ _ _ _ _ (hs a) (hs' b), dotProduct_mulVec, GOC,
    Matrix.smul_apply, smul_eq_mul]
  rfl

/-- The row of the masked probe matrix at rate `x`. -/
private noncomputable def maskedRow (t0 x : ℝ) : O → ℝ :=
  X.uO ᵥ* NormedSpace.exp (t0 • X.SOO) ᵥ* (x • (1 : Matrix O O ℝ) - X.SOO)⁻¹

omit [DecidableEq C] in
/-- The row at rate `0` is the retention direction. -/
private theorem maskedRow_zero [Nonempty C] (t0 : ℝ) : X.maskedRow t0 0 = X.retO t0 := by
  rw [maskedRow, zero_smul, zero_sub, ← mulVec_transpose, transpose_nonsing_inv,
    real_symm X.open_pd.posSemidef, ← mulVec_transpose, X.exp_SOO_symm]
  rfl

/-- The masked Gram entry of two arbitrary rates as an integral of the density. -/
private theorem pair_gram [Nonempty O] [Nonempty C] (t0 x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (∫ t1 in Set.Ici t0, ∫ tc in Set.Ioi 0, ∫ t2 in Set.Ici t0,
      Real.exp (-x * (t1 - t0)) * Real.exp (-y * (t2 - t0)) * X.fOCO t1 tc t2) =
      X.J⁻¹ * (X.maskedRow t0 x ⬝ᵥ X.KOO *ᵥ X.maskedRow t0 y) := by
  have hg := X.masked_gram t0 ![x, y] (Fin.forall_fin_two.mpr ⟨hx, hy⟩) 0 1
  rw [GOO, Matrix.smul_apply, smul_eq_mul] at hg
  rw [dotProduct_mulVec]
  exact hg.symm

end Aux

/-- **Theorem 2.2**, "identical statements hold for closed dwells": the closed dwells of `X` are the
open dwells of the chain with the two classes exchanged, in continuous time and in the frames. So
every statement about open dwells holds for closed ones. -/
theorem thm_2_2_closed_proof (X : ReversibleCTMC O C) :
    X.swap.swap = X ∧ X.swap.J = X.J ∧ X.swap.fO = X.fC ∧ X.swap.fC = X.fO ∧
    X.swap.gatewayRank = X.gatewayRank ∧ (∀ h, X.swap.JDT h = X.JDT h) ∧
    (∀ {m : ℕ} (s : Fin m → ℝ), X.swap.covOO (X.swap.VO s) = X.covCC (X.VC s)) ∧
    ∀ (h : ℝ) (n : ℕ), X.swap.pO h n =
      (X.JDT h)⁻¹ * (X.uCDT h ⬝ᵥ (X.MCC h ^ (n - 1) *ᵥ X.uCDT h)) := by
  refine ⟨X.swap_twice, X.swap_J, ?_, ?_, X.QCO_rank, X.swap_JDT, fun _ => X.swap_covOO _,
    fun h n => ?_⟩
  · funext t
    rw [fO, swap_J]
    rfl
  · funext t
    rw [fC, swap_J]
    rfl
  · rw [pO, swap_JDT, swap_uODT, swap_MOO]

/-- **Theorem 2.5(1)**, Laplace links and time reversal: the cross Gram matrices `G_OC` and `G_CO`
are the integrals of the probes against the joint densities of an open dwell and the closed dwell
after it, and of a closed dwell and the open dwell after it. The two densities are each other's
mirror images. `μ_C` and `G_CC` are the integrals against `f_C` and `f_COC`. -/
theorem thm_2_5_1_laplace_proof [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) {m k : ℕ}
    (s : Fin m → ℝ) (hs : ∀ a, 0 ≤ s a) (s' : Fin k → ℝ) (hs' : ∀ b, 0 ≤ s' b) :
    (∀ t tc : ℝ, X.fOC t tc = X.fCO tc t) ∧
    (∀ a b, X.GOC (X.VO s) (X.VC s') a b = ∫ t in Set.Ioi 0, ∫ tc in Set.Ioi 0,
      Real.exp (-s a * t) * Real.exp (-s' b * tc) * X.fOC t tc) ∧
    (∀ b a, X.GCO (X.VC s') (X.VO s) b a = ∫ tc in Set.Ioi 0, ∫ t in Set.Ioi 0,
      Real.exp (-s' b * tc) * Real.exp (-s a * t) * X.fCO tc t) ∧
    (∀ b, X.muC (X.VC s') b = ∫ t in Set.Ioi 0, Real.exp (-s' b * t) * X.fC t) ∧
    ∀ b b', X.GCC (X.VC s') b b' = ∫ t1 in Set.Ioi 0, ∫ t in Set.Ioi 0, ∫ t2 in Set.Ioi 0,
      Real.exp (-s' b * t1) * Real.exp (-s' b' * t2) * X.fCOC t1 t t2 := by
  refine ⟨X.density_reversed, X.cross_gram s hs s' hs', fun b a => ?_, fun b => ?_, fun b b' => ?_⟩
  · have hg := X.swap.cross_gram s' hs' s hs b a
    simp only [GOC, fOC, swap_J] at hg
    exact hg
  · have hg := X.swap.thm_2_4_1_mean_laplace_proof s' hs' b
    simp only [muO, fO, swap_J] at hg
    exact hg
  · have hg := X.swap.thm_2_4_1_gram_laplace_proof s' hs' b b'
    simp only [GOO, fOCO, swap_J] at hg
    exact hg

/-- **Theorem 2.4(2)**, joint conditioning, link to the density: `p` is the probability that both
open dwells are `≥ t₀`, and the conditional mean (of the first dwell and of the second) and the
conditional covariance are the ones of the density `f_OCO` restricted to this event. -/
theorem thm_2_4_2_joint_laplace_proof [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) (t0 : ℝ)
    (ht0 : 0 ≤ t0) {m : ℕ} (s : Fin m → ℝ) (hs : ∀ a, 0 ≤ s a) :
    let avg := fun F : ℝ → ℝ → ℝ =>
      ∫ t1 in Set.Ici t0, ∫ tc in Set.Ioi 0, ∫ t2 in Set.Ici t0, F t1 t2 * X.fOCO t1 tc t2
    X.pJoint t0 = avg (fun _ _ => 1) ∧
    (∀ a, X.muOcond t0 (X.VOt t0 s) a =
      avg (fun t1 _ => Real.exp (-s a * (t1 - t0))) / avg (fun _ _ => 1)) ∧
    (∀ a, X.muOcond t0 (X.VOt t0 s) a =
      avg (fun _ t2 => Real.exp (-s a * (t2 - t0))) / avg (fun _ _ => 1)) ∧
    ∀ a b, X.covOOcond t0 (X.VOt t0 s) a b =
      avg (fun t1 t2 => Real.exp (-s a * (t1 - t0)) * Real.exp (-s b * (t2 - t0))) /
        avg (fun _ _ => 1) -
      avg (fun t1 _ => Real.exp (-s a * (t1 - t0))) / avg (fun _ _ => 1) *
        (avg (fun _ t2 => Real.exp (-s b * (t2 - t0))) / avg (fun _ _ => 1)) := by
  -- the identities hold for every real `t0`, the sign is not needed
  have _ := ht0
  intro avg
  have hone : avg (fun _ _ => 1) = X.pJoint t0 := by
    have hg := X.pair_gram t0 0 0 le_rfl le_rfl
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, maskedRow_zero] at hg
    simpa only [avg, one_mul, pJoint] using hg
  have hfst (a : Fin m) : avg (fun t1 _ => Real.exp (-s a * (t1 - t0))) =
      X.J⁻¹ * (X.maskedRow t0 (s a) ⬝ᵥ X.KOO *ᵥ X.retO t0) := by
    have hg := X.pair_gram t0 (s a) 0 (hs a) le_rfl
    simpa only [neg_zero, zero_mul, Real.exp_zero, mul_one, maskedRow_zero] using hg
  have hsnd (a : Fin m) : avg (fun _ t2 => Real.exp (-s a * (t2 - t0))) =
      X.J⁻¹ * (X.maskedRow t0 (s a) ⬝ᵥ X.KOO *ᵥ X.retO t0) := by
    have hg := X.pair_gram t0 0 (s a) le_rfl (hs a)
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, maskedRow_zero] at hg
    rw [← dotProduct_transpose_mulVec, real_symm X.KOO_psd] at hg
    exact hg
  have hmean (a : Fin m) : X.muOcond t0 (X.VOt t0 s) a =
      X.J⁻¹ * (X.maskedRow t0 (s a) ⬝ᵥ X.KOO *ᵥ X.retO t0) / X.pJoint t0 := by
    rw [div_eq_inv_mul]
    rfl
  refine ⟨hone.symm, fun a => ?_, fun a => ?_, fun a b => ?_⟩
  · rw [hone, hfst, hmean]
  · rw [hone, hsnd, hmean]
  · rw [hone, hfst, hsnd, ← hmean, ← hmean, covOOcond, Matrix.sub_apply, vecMulVec_apply,
      Matrix.smul_apply, smul_eq_mul, X.masked_gram t0 s hs a b, div_eq_inv_mul]

end ReversibleCTMC

end GatingSDP
