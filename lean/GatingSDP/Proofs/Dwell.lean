-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Proofs.Flux
public import GatingSDP.Proofs.Continuous
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Continuous dwell-time distributions, survival, and interval probabilities -/

open MeasureTheory
open Matrix
namespace GatingSDP.ReversibleCTMC
noncomputable section

variable {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C]

omit [DecidableEq C] in
public theorem thm_2_2_1_open_proof [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) :
    ∃ lam w : O → ℝ, (∀ a, 0 < lam a) ∧ (∀ a, -lam a ∈ spectrum ℝ X.SOO) ∧ (∀ a, 0 ≤ w a) ∧
      ∑ a, w a / lam a = 1 ∧ ∀ t : ℝ, X.fO t = ∑ a, w a * Real.exp (-lam a * t) := by
  obtain ⟨lam, w, hl, he, hw, hsum, hd⟩ := continuous_mixture (-X.SOO) X.aO X.uO X.J
    X.open_pd X.uO_flux X.J_eq.symm X.J_pos
  refine ⟨lam, fun i => w i * lam i, hl, ?_, fun i => mul_nonneg (hw i) (hl i).le, ?_, ?_⟩
  · intro i
    have hm := he i
    rw [← spectrum.neg_eq, Set.mem_neg] at hm
    exact hm
  · simpa only [mul_div_cancel_right₀ _ (hl _).ne'] using (show (∑ i, w i * lam i / lam i) = 1 by
      simp only [mul_div_cancel_right₀ _ (hl _).ne', hsum])
  · intro t
    simpa only [fO, neg_smul, smul_neg, neg_neg, neg_mul, div_eq_inv_mul] using hd t

omit [DecidableEq O] in
public theorem thm_2_2_1_closed_proof [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) :
    ∃ lam w : C → ℝ, (∀ a, 0 < lam a) ∧ (∀ a, -lam a ∈ spectrum ℝ X.SCC) ∧ (∀ a, 0 ≤ w a) ∧
      ∑ a, w a / lam a = 1 ∧ ∀ t : ℝ, X.fC t = ∑ a, w a * Real.exp (-lam a * t) := by
  obtain ⟨lam, w, hl, he, hw, hsum, hd⟩ := continuous_mixture (-X.SCC) X.aC X.uC X.J
    X.closed_pd X.uC_flux X.J_eq_C.symm X.J_pos
  refine ⟨lam, fun i => w i * lam i, hl, ?_, fun i => mul_nonneg (hw i) (hl i).le, ?_, ?_⟩
  · intro i
    have hm := he i
    rw [← spectrum.neg_eq, Set.mem_neg] at hm
    exact hm
  · simpa only [mul_div_cancel_right₀ _ (hl _).ne'] using (show (∑ i, w i * lam i / lam i) = 1 by
      simp only [mul_div_cancel_right₀ _ (hl _).ne', hsum])
  · intro t
    simpa only [fC, neg_smul, smul_neg, neg_neg, neg_mul, div_eq_inv_mul] using hd t


private theorem surv_eval {n : Type*} [Fintype n] (lam w : n → ℝ) (hl : ∀ i, 0 < lam i)
    (f : ℝ → ℝ) (hf : ∀ t, f t = ∑ i, w i * Real.exp (-lam i * t)) (t₀ : ℝ) :
    IntegrableOn f (Set.Ioi t₀) ∧
    (∫ t in Set.Ici t₀, f t) = ∑ i, w i * Real.exp (-lam i * t₀) / lam i := by
  have hi (i : n) : IntegrableOn (fun t => w i * Real.exp (-lam i * t)) (Set.Ioi t₀) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (hl i)) t₀).const_mul (w i)
  rw [funext hf, integral_Ici_eq_integral_Ioi]
  constructor
  · exact integrable_finsetSum _ fun i _ => hi i
  · rw [integral_finsetSum _ fun i _ => hi i]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr (hl i)), neg_div_neg_eq,
      ← mul_div_assoc]

omit [DecidableEq C] in
public theorem thm_2_2_2_proof [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) (t0 : ℝ) (_ht0 : 0 ≤ t0) :
    ∃ lam w : O → ℝ, (∀ a, 0 < lam a) ∧ (∀ a, 0 ≤ w a) ∧ ∑ a, w a / lam a = 1 ∧
      (∀ t : ℝ, X.fO t = ∑ a, w a * Real.exp (-lam a * t)) ∧
      0 < X.survO t0 ∧ X.survO t0 = ∑ a, w a * Real.exp (-lam a * t0) / lam a ∧
      ∑ a, (Real.exp (-lam a * t0) / X.survO t0 * w a) / lam a = 1 ∧
      ∀ s : ℝ, X.fO (t0 + s) / X.survO t0 =
        ∑ a, (Real.exp (-lam a * t0) / X.survO t0 * w a) * Real.exp (-lam a * s) := by
  obtain ⟨lam, w, hl, _, hw, hn, hf⟩ := X.thm_2_2_1_open_proof
  have he : X.survO t0 = _ := (surv_eval lam w hl X.fO hf t0).2
  have hs : 0 < X.survO t0 := by
    obtain ⟨i, hi⟩ : ∃ i, 0 < w i := by
      by_contra! h
      have hz := Finset.sum_nonpos (s := Finset.univ) fun i _ => div_nonpos_of_nonpos_of_nonneg
        (h i) (hl i).le
      rw [hn] at hz
      exact one_pos.not_ge hz
    rw [he]
    exact Finset.sum_pos' (fun j _ => div_nonneg (mul_nonneg (hw j) (Real.exp_pos _).le)
      (hl j).le) ⟨i, Finset.mem_univ i, div_pos (mul_pos hi (Real.exp_pos _)) (hl i)⟩
  refine ⟨lam, w, hl, hw, hn, hf, hs, he, ?_, ?_⟩
  · calc
      _ = (∑ a, w a * Real.exp (-lam a * t0) / lam a) / X.survO t0 := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ = 1 := by rw [← he, div_self hs.ne']
  · intro s
    rw [hf, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_add, Real.exp_add]
    ring


omit [DecidableEq C] in
public theorem thm_2_2_3_bins_proof [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) (t0 : ℝ) (ht0 : 0 ≤ t0) :
    ∃ lam nu : O → ℝ, (∀ a, 0 < lam a) ∧ (∀ a, 0 ≤ nu a) ∧ ∑ a, nu a = 1 ∧
      (∀ lo hi : ℝ, t0 ≤ lo → lo ≤ hi → X.binO t0 lo hi =
        ∑ a, nu a * (Real.exp (-lam a * (lo - t0)) - Real.exp (-lam a * (hi - t0)))) ∧
      ∀ lo : ℝ, t0 ≤ lo → X.tailBinO t0 lo = ∑ a, nu a * Real.exp (-lam a * (lo - t0)) := by
  obtain ⟨lam, w, hl, hw, _, hf, hs, _, hn, _⟩ := X.thm_2_2_2_proof t0 ht0
  let nu (i : O) := Real.exp (-lam i * t0) / X.survO t0 * w i / lam i
  have tail (lo : ℝ) : X.tailBinO t0 lo = ∑ i, nu i * Real.exp (-lam i * (lo - t0)) := by
    rw [tailBinO, survO, (surv_eval lam w hl X.fO hf lo).2, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    have hex : Real.exp (-lam i * lo) =
        Real.exp (-lam i * t0) * Real.exp (-lam i * (lo - t0)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hex]
    dsimp only [nu]
    ring
  refine ⟨lam, nu, hl, fun i => div_nonneg
    (mul_nonneg (div_nonneg (Real.exp_pos _).le hs.le) (hw i)) (hl i).le, hn, ?_, fun lo _ => tail lo⟩
  intro lo hi _ hle
  have hbin : X.binO t0 lo hi = X.tailBinO t0 lo - X.tailBinO t0 hi := by
    rw [binO, tailBinO, tailBinO, ← sub_div]
    congr 1
    unfold survO
    rw [integral_Ici_eq_integral_Ioi,
      integral_Ici_eq_integral_Ioi, intervalIntegral.integral_Ioi_sub_Ioi
        (surv_eval lam w hl X.fO hf lo).1 hle, intervalIntegral.integral_of_le hle,
        integral_Ico_eq_integral_Ioc]
  rw [hbin, tail, tail, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => (mul_sub _ _ _).symm


end
end GatingSDP.ReversibleCTMC
