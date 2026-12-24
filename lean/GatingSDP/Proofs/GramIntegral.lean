-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Proofs.Laplace

/-! # Moment formulas as integrals of the dwell densities -/

open Matrix MeasureTheory
namespace GatingSDP
noncomputable section

private theorem last_probe {n : Type*} [Fintype n] [DecidableEq n]
    (S B : Matrix n n ℝ) (hS : (-S).PosDef) (u : n → ℝ) (t₀ s c d : ℝ) (hs : 0 ≤ s) :
    (∫ t in Set.Ici t₀, c * Real.exp (-s * (t - t₀)) *
        (d * (u ⬝ᵥ (B * NormedSpace.exp (t • S)) *ᵥ u))) =
    d * (c * (u ⬝ᵥ B *ᵥ (u ᵥ* NormedSpace.exp (t₀ • S) ᵥ* (s • (1 : Matrix n n ℝ) - S)⁻¹))) := by
  have ht : Sᵀ = S := neg_injective (by rw [← transpose_neg, real_symm hS.posSemidef])
  have he (t : ℝ) : u ⬝ᵥ (B * NormedSpace.exp (t • S)) *ᵥ u =
      u ⬝ᵥ NormedSpace.exp (t • S) *ᵥ (u ᵥ* B) := by
    rw [← mulVec_mulVec, dotProduct_mulVec u B, ← dotProduct_transpose_mulVec,
      ← Matrix.exp_transpose, transpose_smul, ht]
  simp_rw [he, show ∀ x y : ℝ, c * x * (d * y) = d * (c * (x * y)) from fun x y => by ring]
  rw [integral_const_mul, integral_const_mul, probe_integral S hS _ _ _ _ hs, dotProduct_comm,
    ← dotProduct_mulVec]

private theorem middle_probe {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (S : Matrix m m ℝ) (hS : (-S).PosDef) (L : Matrix n m ℝ) (R : Matrix m n ℝ)
    (u v : n → ℝ) (c d : ℝ) :
    (∫ t in Set.Ioi (0 : ℝ), d * (c * (u ⬝ᵥ (L * NormedSpace.exp (t • S) * R) *ᵥ v))) =
    d * (c * (u ⬝ᵥ (L * (-S)⁻¹ * R) *ᵥ v)) := by
  have he := plain_integral S hS (u ᵥ* L) (R *ᵥ v) 0 le_rfl
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, zero_smul, zero_sub] at he
  simp only [← mulVec_mulVec, dotProduct_mulVec u L, integral_const_mul]
  rw [he, ← dotProduct_mulVec]

namespace ReversibleCTMC
variable {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C]
    [Nonempty C] (X : ReversibleCTMC O C)

omit [DecidableEq C] in
public theorem masked_mean {m : ℕ} (t0 : ℝ) (s : Fin m → ℝ) (hs : ∀ a, 0 ≤ s a) (a : Fin m) :
    X.muO (X.VOt t0 s) a = ∫ t in Set.Ici t0, Real.exp (-s a * (t - t0)) * X.fO t := by
  simp only [fO, mul_left_comm (Real.exp _) X.J⁻¹, integral_const_mul]
  rw [probe_integral _ X.open_pd _ _ _ _ (hs a)]
  rfl

public theorem masked_gram [Nonempty O] {m : ℕ} (t0 : ℝ) (s : Fin m → ℝ)
    (hs : ∀ a, 0 ≤ s a) (a b : Fin m) :
    X.GOO (X.VOt t0 s) a b = ∫ t1 in Set.Ici t0, ∫ tc in Set.Ioi 0, ∫ t2 in Set.Ici t0,
      Real.exp (-s a * (t1 - t0)) * Real.exp (-s b * (t2 - t0)) * X.fOCO t1 tc t2 := by
  simp_rw [fOCO, last_probe X.SOO _ X.open_pd X.uO t0 (s b) _ _ (hs b),
    middle_probe X.SCC X.closed_pd]
  have he (t : ℝ) : NormedSpace.exp (t • X.SOO) * X.SOC * (-X.SCC)⁻¹ * X.SCO =
      NormedSpace.exp (t • X.SOO) * X.KOO := by simp only [KOO, Matrix.mul_assoc]
  simp_rw [he, ← mulVec_mulVec]
  rw [integral_const_mul, probe_integral _ X.open_pd _ _ _ _ (hs a), dotProduct_mulVec]
  rw [GOO, Matrix.smul_apply, smul_eq_mul]
  rfl

omit [DecidableEq C] in
public theorem thm_2_4_1_mean_laplace_proof (X : ReversibleCTMC O C) {m : ℕ}
    (s : Fin m → ℝ) (hs : ∀ a, 0 ≤ s a) (a : Fin m) :
    X.muO (X.VO s) a = ∫ t in Set.Ioi 0, Real.exp (-s a * t) * X.fO t := by
  simpa only [VOt, VO, zero_smul, NormedSpace.exp_zero, vecMul_one,
    integral_Ici_eq_integral_Ioi, sub_zero] using X.masked_mean 0 s hs a

public theorem thm_2_4_1_gram_laplace_proof [Nonempty O] (X : ReversibleCTMC O C) {m : ℕ}
    (s : Fin m → ℝ) (hs : ∀ a, 0 ≤ s a) (a b : Fin m) :
    X.GOO (X.VO s) a b = ∫ t1 in Set.Ioi 0, ∫ tc in Set.Ioi 0, ∫ t2 in Set.Ioi 0,
      Real.exp (-s a * t1) * Real.exp (-s b * t2) * X.fOCO t1 tc t2 := by
  simpa only [VOt, VO, zero_smul, NormedSpace.exp_zero, vecMul_one,
    integral_Ici_eq_integral_Ioi, sub_zero] using X.masked_gram 0 s hs a b

public theorem thm_2_4_2_masked_laplace_proof [Nonempty O] (X : ReversibleCTMC O C) (t0 : ℝ)
    (_ht0 : 0 ≤ t0) {m : ℕ} (s : Fin m → ℝ) (hs : ∀ a, 0 ≤ s a) (a b : Fin m) :
    X.muO (X.VOt t0 s) a = ∫ t in Set.Ici t0, Real.exp (-s a * (t - t0)) * X.fO t ∧
    X.GOO (X.VOt t0 s) a b = ∫ t1 in Set.Ici t0, ∫ tc in Set.Ioi 0, ∫ t2 in Set.Ici t0,
      Real.exp (-s a * (t1 - t0)) * Real.exp (-s b * (t2 - t0)) * X.fOCO t1 tc t2 := by
  exact ⟨X.masked_mean t0 s hs a, X.masked_gram t0 s hs a b⟩

end ReversibleCTMC
end
end GatingSDP
