-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Proofs.Dwell
public import Mathlib.Tactic.LinearCombination

/-! # Duality for bins and the equal-width polynomial -/

open Matrix
namespace GatingSDP.ReversibleCTMC

variable {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O]

public theorem thm_2_2_3_farkas_proof [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) (Mb : ℕ)
    (τ : ℕ → ℝ) (hτ0 : 0 ≤ τ 0) (hτ : Monotone τ) (y : ℕ → ℝ)
    (hy : ∀ lam : ℝ, 0 < lam →
      0 ≤ (∑ k ∈ Finset.range Mb, y k * (Real.exp (-lam * (τ k - τ 0)) -
        Real.exp (-lam * (τ (k + 1) - τ 0)))) + y Mb * Real.exp (-lam * (τ Mb - τ 0))) :
    0 ≤ (∑ k ∈ Finset.range Mb, y k * X.binO (τ 0) (τ k) (τ (k + 1))) +
      y Mb * X.tailBinO (τ 0) (τ Mb) := by
  obtain ⟨lam, nu, hl, hn, _, hb, ht⟩ := X.thm_2_2_3_bins_proof (τ 0) hτ0
  have hbin (k : ℕ) := hb (τ k) (τ (k + 1)) (hτ (Nat.zero_le _)) (hτ (Nat.le_succ _))
  simp_rw [hbin, ht (τ Mb) (hτ (Nat.zero_le _)), Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro i _
  convert mul_nonneg (hn i) (hy (lam i) (hl i)) using 1
  rw [mul_add, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => by ring
  · ring


public theorem thm_2_2_3_poly_proof (K : ℕ) (y : ℕ → ℝ) (lam Δ : ℝ) :
    (∑ k ∈ Finset.range K, y k * (Real.exp (-lam * (k * Δ)) - Real.exp (-lam * ((k + 1) * Δ)))) +
      y K * Real.exp (-lam * (K * Δ)) =
    y 0 + ∑ k ∈ Finset.Icc 1 K, (y k - y (k - 1)) * Real.exp (-lam * Δ) ^ k := by
  have hex (j : ℕ) : Real.exp (-lam * (j * Δ)) = Real.exp (-lam * Δ) ^ j := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  induction K with
  | zero => simp
  | succ K ih =>
    have hr : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [Finset.sum_range_succ, hr, Finset.sum_insert (by simp), Nat.add_sub_cancel,
      Nat.cast_add, Nat.cast_one]
    have hex' := hex (K+1)
    rw [Nat.cast_add, Nat.cast_one] at hex'
    rw [hex']
    linear_combination ih

end GatingSDP.ReversibleCTMC
