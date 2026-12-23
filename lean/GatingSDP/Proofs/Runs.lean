-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Proofs.Sampling
public import GatingSDP.Proofs.Moments

/-! # Discrete run lengths, survival and all four Hankel conditions -/

open Matrix
namespace GatingSDP.ReversibleCTMC
noncomputable section

variable {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C]

public theorem thm_2_3_2_proof [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) (h : ℝ) (hh : 0 < h) :
    X.uODT h = (1 - X.MOO h) *ᵥ X.aO ∧ X.JDT h = X.aO ⬝ᵥ X.uODT h ∧ 0 < X.JDT h ∧
    ∃ ρ w : O → ℝ, (∀ a, 0 < ρ a ∧ ρ a < 1) ∧ (∀ a, 0 ≤ w a) ∧ ∑ a, w a / (1 - ρ a) = 1 ∧
      (∀ n : ℕ, 1 ≤ n → X.pO h n = ∑ a, w a * ρ a ^ (n - 1)) ∧
      ∀ n0 : ℕ, 1 ≤ n0 → 0 < X.tailO h n0 ∧
        X.tailO h n0 = ∑ a, w a * ρ a ^ (n0 - 1) / (1 - ρ a) ∧
        ∀ k : ℕ, X.mO h n0 k = ∑ a, (w a * ρ a ^ (n0 - 1) / X.tailO h n0) * ρ a ^ k := by
  obtain ⟨hpos, hlt⟩ := X.MOO_strict h hh
  obtain ⟨r, w, hr, hw, hn, hmix⟩ := dwell_mixture _ _ _ _ hpos hlt
    (X.uODT_eq h).symm (X.JDT_eq h).symm (X.JDT_pos h hh)
  let q (i : O) := w i * (1 - r i)
  have hp (k : ℕ) : X.pO h k = ∑ i, q i * r i ^ (k-1) := by
    simpa only [pO, q, div_eq_inv_mul] using hmix (k-1)
  refine ⟨X.uODT_eq h, X.JDT_eq h, X.JDT_pos h hh, r, q, hr,
    fun i => mul_nonneg (hw i) (sub_nonneg.mpr (hr i).2.le), ?_, fun n _ => hp n, ?_⟩
  · simp only [q, mul_div_cancel_right₀ _ (sub_pos.mpr (hr _).2).ne', hn]
  intro n0 hn0
  have hseries (i : O) :
      HasSum (fun k : ℕ => q i * r i ^ (n0 - 1) * r i ^ k)
        (q i * r i ^ (n0 - 1) / (1 - r i)) := by
    rw [div_eq_mul_inv]
    exact (hasSum_geometric_of_lt_one (hr i).1.le (hr i).2).mul_left _
  have hn' (k : ℕ) : n0 + k - 1 = n0 - 1 + k := by omega
  have ht : X.tailO h n0 = ∑ i, q i * r i ^ (n0 - 1) / (1 - r i) := by
    rw [tailO]
    simp_rw [hp, hn', pow_add, ← mul_assoc]
    exact (hasSum_sum fun i _ => hseries i).tsum_eq
  refine ⟨?_, ht, ?_⟩
  · rw [ht]
    have he := (survival_tilt w r hw hn (fun i => (hr i).1) (n0-1)).1
    refine lt_of_lt_of_eq he (Finset.sum_congr rfl ?_)
    intro i _
    dsimp only [q]
    rw [mul_right_comm, mul_div_cancel_right₀ _ (sub_pos.mpr (hr i).2).ne']
  · intro k
    rw [mO, hp, hn', Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_add]
    ring

public theorem thm_2_3_3_chain_proof [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) (h : ℝ) (hh : 0 < h)
    (n0 : ℕ) (hn0 : 1 ≤ n0) (d : ℕ) : HausdorffLMI (X.mO h n0) d := by
  obtain ⟨_, _, _, r, q, hr, hq, _, _, ht⟩ := X.thm_2_3_2_proof h hh
  obtain ⟨htpos, _, hm⟩ := ht n0 hn0
  have hw (i : O) : 0 ≤ q i * r i ^ (n0 - 1) / X.tailO h n0 :=
    div_nonneg (mul_nonneg (hq i) (pow_nonneg (hr i).1.le _)) htpos.le
  have hL := moment_constraints _ r hw (fun i => ⟨(hr i).1.le, (hr i).2.le⟩) _ hm
  let K := d / 2
  exact ⟨fun _ => ⟨(hL (K+1) 0).1, (hL K 1).2⟩,
         fun _ => ⟨(hL (K+1) 1).1, (hL (K+1) 0).2⟩⟩


end
end GatingSDP.ReversibleCTMC
