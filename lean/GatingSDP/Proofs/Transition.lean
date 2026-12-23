-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Proofs.Flux
public import GatingSDP.Proofs.Stroboscopic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.UniformSpace.Matrix

/-! # Uniformization and strict positivity at finite sampling times -/

open Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace GatingSDP
noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

public theorem exp_fixes (A : Matrix n n ℝ) (v : n → ℝ) (hv : A *ᵥ v = 0) :
    exp A *ᵥ v = v := by
  let L : Matrix n n ℝ →+ (n → ℝ) :=
    ⟨⟨fun X => X *ᵥ v, zero_mulVec _⟩, fun X Y => add_mulVec X Y v⟩
  have hc : Continuous L := continuous_id.matrix_mulVec continuous_const
  have h := (expSeries_summable' (𝕂 := ℝ) A).hasSum.map L hc
  rw [exp_eq_tsum ℝ]
  change L _ = _
  refine h.tsum_eq.symm.trans ?_
  rw [tsum_eq_single 0]
  · change (((↑(Nat.factorial 0) : ℝ)⁻¹ • A ^ 0) *ᵥ v) = v
    simp
  · intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    change (((↑(Nat.factorial (j + 1)) : ℝ)⁻¹ • A ^ (j + 1)) *ᵥ v) = 0
    rw [smul_mulVec, pow_succ, ← mulVec_mulVec, hv, mulVec_zero, smul_zero]

private theorem exp_pos_entry (A : Matrix n n ℝ) (hA : ∀ i j, 0 ≤ A i j) (i j : n)
    (path : Relation.ReflTransGen (fun a b => 0 < A a b) i j) : 0 < exp A i j := by
  have hn (k : ℕ) (a b : n) : 0 ≤ (A ^ k) a b := by
    induction k generalizing b with
    | zero => simp [one_apply, ite_nonneg]
    | succ k ih =>
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun c _ => mul_nonneg (ih c) (hA c b)
  have he : ∃ k : ℕ, 0 < (A ^ k) i j := by
    induction path with
    | refl => exact ⟨0, by simp⟩
    | @tail b c _ hbc ih =>
      obtain ⟨k, hk⟩ := ih
      refine ⟨k+1, ?_⟩
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_pos' (fun x _ => mul_nonneg (hn k i x) (hA x c))
        ⟨b, Finset.mem_univ b, mul_pos hk hbc⟩
  obtain ⟨k, hk⟩ := he
  have hs := (expSeries_summable' (𝕂 := ℝ) A).hasSum.map (entryAddMonoidHom ℝ i j)
    (continuous_id.matrix_elem i j)
  rw [exp_eq_tsum ℝ]
  change 0 < (entryAddMonoidHom ℝ i j) _
  refine lt_of_lt_of_eq ?_ hs.tsum_eq
  refine hs.summable.tsum_pos (fun m => ?_) k ?_
  · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hn m i j)
  · exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k))) hk

private theorem exp_scalar (c : ℝ) :
    exp (c • (1 : Matrix n n ℝ)) = Real.exp c • (1 : Matrix n n ℝ) := by
  rw [← diagonal_one, ← diagonal_smul, Matrix.exp_diagonal, ← diagonal_smul]
  congr 1
  funext i
  rw [Pi.coe_exp, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_one,
    mul_one, Real.exp_eq_exp_ℝ]

end

namespace ReversibleCTMC
variable {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C]

public theorem thm_2_3_1_irreducible_proof (X : ReversibleCTMC O C) (h : ℝ) (hh : 0 < h) :
    ∀ i j, 0 < X.P h i j := by
  intro i j
  let q := ∑ i, |h * X.Q i i|
  let A := h • X.Q + q • (1 : Matrix (O ⊕ C) (O ⊕ C) ℝ)
  have hq (a : O ⊕ C) : |h * X.Q a a| ≤ q :=
    Finset.single_le_sum (fun b _ => abs_nonneg (h * X.Q b b)) (Finset.mem_univ a)
  have hpos (a b : O ⊕ C) : 0 < X.Q a b → 0 < A a b := by
    intro hq'
    have hn : 0 ≤ q := (abs_nonneg _).trans (hq a)
    dsimp only [A]
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
      smul_eq_mul, smul_eq_mul, one_apply]
    exact add_pos_of_pos_of_nonneg (mul_pos hh hq') (mul_nonneg hn (by split <;> simp))
  have hnon (a b : O ⊕ C) : 0 ≤ A a b := by
    by_cases hab : a = b
    · subst b
      simpa [A] using neg_le_iff_add_nonneg'.mp ((neg_le_abs _).trans (hq a))
    · simpa [A, one_apply, hab] using mul_nonneg hh.le (X.offDiag_nonneg a b hab)
  have hp := exp_pos_entry A hnon i j (Relation.ReflTransGen.mono hpos i j (X.irreducible i j))
  dsimp only [A] at hp
  rw [Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right q),
    exp_scalar, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul] at hp
  exact pos_of_mul_pos_right hp (Real.exp_pos q).le

end ReversibleCTMC
end GatingSDP
