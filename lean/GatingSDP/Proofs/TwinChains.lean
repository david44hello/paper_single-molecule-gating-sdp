-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Proofs.Flux
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Four-state generators obtained by reversing the stationary similarity -/

open Matrix
namespace GatingSDP.Twins
noncomputable section

private abbrev Two := Fin 2
private abbrev Four := Two ⊕ Two

private theorem connected (S : Matrix Four Four ℝ) (hS : ∀ i j, S i j = S j i)
    (ho : 0 < S (.inl 0) (.inl 1)) (hc : 0 < S (.inr 0) (.inr 1))
    (hx : 0 < S (.inl 0) (.inr 0)) (i j : Four) :
    Relation.ReflTransGen (fun a b => 0 < S a b) i j := by
  let R (i j : Four) := 0 < S i j
  have root (k : Four) : Relation.ReflTransGen R (.inl 0) k := by
    rcases k with k | k <;> fin_cases k
    · exact .refl
    · exact .single ho
    · exact .single hx
    · exact .tail (.single hx) hc
  have back (k : Four) : Relation.ReflTransGen R k (.inl 0) := by
    rcases k with k | k <;> fin_cases k
    · exact .refl
    · exact .single (show 0 < S (.inl 1) (.inl 0) by rw [hS]; exact ho)
    · exact .single (show 0 < S (.inr 0) (.inl 0) by rw [hS]; exact hx)
    · exact .tail (.single (show 0 < S (.inr 1) (.inr 0) by rw [hS]; exact hc))
        (show 0 < S (.inr 0) (.inl 0) by rw [hS]; exact hx)
  exact (back i).trans (root j)

private theorem realize (S : Matrix Four Four ℝ) (r : Four → ℝ)
    (hr : ∀ i, 0 < r i) (hn : ∑ i, r i ^ 2 = 1)
    (hS : ∀ i j, S i j = S j i) (hzero : ∀ i, ∑ j, S i j * r j = 0)
    (hpos : ∀ i j, i ≠ j → 0 ≤ S i j)
    (ho : 0 < S (.inl 0) (.inl 1)) (hc : 0 < S (.inr 0) (.inr 1))
    (hx : 0 < S (.inl 0) (.inr 0)) :
    ∃ X : ReversibleCTMC Two Two, X.Q = unsymmetrize S r ∧
      (∀ i, X.pi i = r i ^ 2) ∧ X.S = S ∧ X.sqrtPi = r := by
  let Q := unsymmetrize S r
  have hp (i j : Four) (h : 0 < S i j) : 0 < Q i j := div_pos (mul_pos h (hr j)) (hr i)
  have hrow (i : Four) : ∑ j, Q i j = 0 := by
    simp only [Q, unsymmetrize, of_apply, ← Finset.sum_div, hzero, zero_div]
  have hb (i j : Four) : r i ^ 2 * Q i j = r j ^ 2 * Q j i := by
    have hi := (hr i).ne'
    have hj := (hr j).ne'
    simp only [Q, unsymmetrize, of_apply]
    rw [hS i j]
    field_simp
  let X : ReversibleCTMC Two Two := {
    Q := Q
    pi := fun i => r i ^ 2
    offDiag_nonneg := fun i j hij => div_nonneg (mul_nonneg (hpos i j hij) (hr j).le) (hr i).le
    rowSum_zero := hrow
    pi_pos := fun i => pow_pos (hr i) _
    pi_sum_one := hn
    detailedBalance := hb
    irreducible := fun i j => Relation.ReflTransGen.mono hp i j (connected S hS ho hc hx i j)
  }
  have he : X.sqrtPi = r := funext fun i => Real.sqrt_sq (hr i).le
  refine ⟨X, rfl, fun _ => rfl, ?_, he⟩
  ext i j
  rw [ReversibleCTMC.S, of_apply, he]
  change r i * (S i j * r j / r i) / r j = S i j
  have hi := (hr i).ne'
  have hj := (hr j).ne'
  field_simp

public theorem rotated :
    twinA' = !![-433 / 169, 59 / 169; 59 / 169, -74 / 169] ∧
    twinR *ᵥ twinVecA = ![7 / 26, 17 / 26] ∧
    twinE2 *ᵥ (twinR *ᵥ twinVecA) = twinR *ᵥ (twinE1 *ᵥ twinVecA) ∧
    twinRᵀ * twinR = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [twinA', twinR, twinA, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i
    fin_cases i <;> norm_num [twinR, twinVecA, mulVec, dotProduct, Fin.sum_univ_two]
  · ext i
    fin_cases i <;> norm_num [twinE2, twinR, twinVecA, twinE1, mulVec, dotProduct, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [twinR, Matrix.mul_apply, Fin.sum_univ_two, one_apply]

public theorem first :
    ∃ X : ReversibleCTMC (Fin 2) (Fin 2), X.Q = unsymmetrize twinS1 twinSqrtPi1 ∧
      (∀ i, X.pi i = twinSqrtPi1 i ^ 2) ∧ X.S = twinS1 ∧ X.sqrtPi = twinSqrtPi1 := by
  apply realize
  · rintro (i | i) <;> fin_cases i <;> norm_num [twinSqrtPi1, twinVecA]
  · norm_num [Fintype.sum_sum_type, Fin.sum_univ_two, twinSqrtPi1, twinVecA]
  · rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      norm_num [twinS1, twinA, twinE1]
  · rintro (i | i) <;> fin_cases i <;>
      norm_num [Fintype.sum_sum_type, Fin.sum_univ_two, twinS1, twinSqrtPi1, twinA, twinE1, twinVecA]
  · rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      norm_num [twinS1, twinA, twinE1]
  all_goals norm_num [twinS1, twinA, twinE1]

public theorem second :
    ∃ X : ReversibleCTMC (Fin 2) (Fin 2), X.Q = unsymmetrize twinS2 twinSqrtPi2 ∧
      (∀ i, X.pi i = twinSqrtPi2 i ^ 2) ∧ X.S = twinS2 ∧ X.sqrtPi = twinSqrtPi2 := by
  obtain ⟨ha, hv, _⟩ := rotated
  apply realize
  · rintro (i | i) <;> fin_cases i <;> norm_num [twinSqrtPi2, hv]
  · norm_num [Fintype.sum_sum_type, Fin.sum_univ_two, twinSqrtPi2, hv]
  · rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      norm_num [twinS2, ha, twinE2]
  · rintro (i | i) <;> fin_cases i <;>
      norm_num [Fintype.sum_sum_type, Fin.sum_univ_two, twinS2, twinSqrtPi2, ha, hv, twinE2]
  · rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      norm_num [twinS2, ha, twinE2]
  all_goals norm_num [twinS2, ha, twinE2]

end
end GatingSDP.Twins
