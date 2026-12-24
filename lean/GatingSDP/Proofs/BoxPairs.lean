-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Proofs.BoxLaw
import all GatingSDP.Proofs.BoxLaw

/-!
# The pooled sampler for pairs of runs
-/

@[expose] public section

namespace GatingSDP

open Matrix MeasureTheory ProbabilityTheory Asymptotics Filter Topology

universe u

namespace ReversibleCTMC

variable {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C]
variable {Ω : Type*} [MeasurableSpace Ω]

/-- On an event where two run lengths lie in finite boxes, the product of two functions of them is
integrable. -/
private theorem integrable_pair {Pr : Measure Ω} [IsProbabilityMeasure Pr] {S : Set Ω}
    (hS : MeasurableSet S) {N1 N2 : Ω → ℕ} (h1 : Measurable N1) (h2 : Measurable N2) (L1 L2 : ℕ)
    (hbox : ∀ ω ∈ S, N1 ω ∈ Set.Icc 1 L1 ∧ N2 ω ∈ Set.Icc 1 L2) (f g : ℕ → ℝ) :
    Integrable (S.indicator fun ω => f (N1 ω) * g (N2 ω)) Pr := by
  have hmeas : Measurable fun ω => f (N1 ω) * g (N2 ω) :=
    ((measurable_of_countable f).comp h1).mul ((measurable_of_countable g).comp h2)
  refine Integrable.of_bound (C := (∑ n ∈ Finset.Icc 1 L1, |f n|) * ∑ c ∈ Finset.Icc 1 L2, |g c|)
    (hmeas.indicator hS).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  by_cases hω : ω ∈ S
  · obtain ⟨hn, hc⟩ := hbox ω hω
    rw [Set.indicator_of_mem hω, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul
      (Finset.single_le_sum (f := fun n => |f n|) (fun _ _ => abs_nonneg _) (Finset.mem_Icc.2 hn))
      (Finset.single_le_sum (f := fun c => |g c|) (fun _ _ => abs_nonneg _) (Finset.mem_Icc.2 hc))
      (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  · rw [Set.indicator_of_notMem hω, norm_zero]
    exact mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- **Theorem 2.4(4)**, the pooled sampler for pairs. In a recording of `T` frames keep the entries
with `t_start + L_O + L_C < T`. For all probes `f`, `g` the ratio of the expected totals over the
open-closed pairs in the box equals the one over the closed-open pairs, and both equal the box
average at any single entry. -/
theorem thm_2_4_4_pooled_pairs_proof [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) {Pr : Measure Ω}
    {ξ : ℝ → Ω → O ⊕ C} (hξ : X.IsStationaryChain Pr ξ) (h : ℝ) (hh : 0 < h) (T LO LC : ℕ)
    (hLO : 1 ≤ LO) (hLC : 1 ≤ LC) (hT : 1 + LO + LC < T) (f g : ℕ → ℝ) :
    let kept := (Finset.range T).filter (fun s => s + 1 + LO + LC < T)
    let totalOC := fun F : ℕ → ℕ → ℝ => ∫ ω, ∑ s ∈ kept,
      {ω | BoxOC (frames ξ h ω) s LO LC}.indicator
        (fun ω => F (runO (frames ξ h ω) s) (runOC (frames ξ h ω) s)) ω ∂Pr
    let totalCO := fun F : ℕ → ℕ → ℝ => ∫ ω, ∑ s ∈ kept,
      {ω | BoxCO (frames ξ h ω) s LO LC}.indicator
        (fun ω => F (runCO (frames ξ h ω) s) (runC (frames ξ h ω) s)) ω ∂Pr
    0 < totalOC (fun _ _ => 1) ∧ 0 < totalCO (fun _ _ => 1) ∧
    totalOC (fun n c => f n * g c) / totalOC (fun _ _ => 1) =
      totalCO (fun n c => f n * g c) / totalCO (fun _ _ => 1) ∧
    ∀ s : ℕ, totalOC (fun n c => f n * g c) / totalOC (fun _ _ => 1) =
      ∫ ω, f (runO (frames ξ h ω) s) * g (runOC (frames ξ h ω) s)
        ∂Pr[|{ω | BoxOC (frames ξ h ω) s LO LC}] := by
  intro kept totalOC totalCO
  have := hξ.isProbabilityMeasure
  -- the total over the kept entries is their number times the value at one entry
  have hOC : ∀ f g : ℕ → ℝ, totalOC (fun n c => f n * g c) =
      kept.card * (BoxLaw.openVec X h LO f ⬝ᵥ (X.MOC h *ᵥ BoxLaw.closedVec X h LC g)) := by
    intro f g
    have hterm : ∀ s ∈ kept, ∫ ω, {ω | BoxOC (frames ξ h ω) s LO LC}.indicator
        (fun ω => f (runO (frames ξ h ω) s) * g (runOC (frames ξ h ω) s)) ω ∂Pr =
        BoxLaw.openVec X h LO f ⬝ᵥ (X.MOC h *ᵥ BoxLaw.closedVec X h LC g) := fun s _ => by
      rw [integral_indicator (BoxLaw.measurable_box hξ h hh s LO LC).2.1,
        BoxLaw.integral_OC hξ h hh s LO LC f g]
    change ∫ ω, ∑ s ∈ kept, _ ∂Pr = _
    rw [integral_finsetSum _ fun s _ => ?_, Finset.sum_congr rfl hterm, Finset.sum_const,
      nsmul_eq_mul]
    obtain ⟨-, -, h1, h2, -⟩ := hξ.measurable_runs h hh.le s
    exact integrable_pair (BoxLaw.measurable_box hξ h hh s LO LC).2.1 h1 h2 LO LC
      (fun ω hω => ⟨hω.2.1, hω.2.2⟩) f g
  have hCO : ∀ f g : ℕ → ℝ, totalCO (fun n c => f n * g c) =
      kept.card * (BoxLaw.openVec X h LO f ⬝ᵥ (X.MOC h *ᵥ BoxLaw.closedVec X h LC g)) := by
    intro f g
    have hterm : ∀ s ∈ kept, ∫ ω, {ω | BoxCO (frames ξ h ω) s LO LC}.indicator
        (fun ω => f (runCO (frames ξ h ω) s) * g (runC (frames ξ h ω) s)) ω ∂Pr =
        BoxLaw.openVec X h LO f ⬝ᵥ (X.MOC h *ᵥ BoxLaw.closedVec X h LC g) := fun s _ => by
      rw [integral_indicator (BoxLaw.measurable_box hξ h hh s LO LC).2.2,
        ← BoxLaw.integral_CO hξ h hh s LO LC f g]
      simp only [mul_comm]
    change ∫ ω, ∑ s ∈ kept, _ ∂Pr = _
    rw [integral_finsetSum _ fun s _ => ?_, Finset.sum_congr rfl hterm, Finset.sum_const,
      nsmul_eq_mul]
    obtain ⟨-, -, -, -, -, h1, h2⟩ := hξ.measurable_runs h hh.le s
    exact integrable_pair (BoxLaw.measurable_box hξ h hh s LO LC).2.2 h2 h1 LO LC
      (fun ω hω => ⟨hω.2.2, hω.2.1⟩) f g
  have hone : (fun _ _ => 1 : ℕ → ℕ → ℝ) = fun n c => (fun _ => 1 : ℕ → ℝ) n * (fun _ => 1) c :=
    funext fun _ => funext fun _ => (one_mul 1).symm
  have hcard : (0 : ℝ) < kept.card := by
    refine Nat.cast_pos.2 (Finset.card_pos.2 ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, ?_⟩⟩) <;>
      omega
  -- the measure of the box event is the value for the constant probes
  have hmass : ∀ s, Pr.real {ω | BoxOC (frames ξ h ω) s LO LC} =
      BoxLaw.openVec X h LO (fun _ => 1) ⬝ᵥ (X.MOC h *ᵥ BoxLaw.closedVec X h LC fun _ => 1) := by
    intro s
    rw [← BoxLaw.integral_OC hξ h hh s LO LC (fun _ => 1) fun _ => 1, BoxLaw.real_eq_integral]
    simp only [one_mul]
  have hpos : 0 < BoxLaw.openVec X h LO (fun _ => 1) ⬝ᵥ
      (X.MOC h *ᵥ BoxLaw.closedVec X h LC fun _ => 1) := by
    rw [← hmass 0]
    exact ENNReal.toReal_pos
      (X.thm_2_4_4_box_symm_proof hξ h hh 0 0 LO LC hLO hLC f g).1.ne' (measure_ne_top _ _)
  rw [hone, hOC f g, hCO f g, hOC (fun _ => 1) (fun _ => 1), hCO (fun _ => 1) (fun _ => 1)]
  refine ⟨mul_pos hcard hpos, mul_pos hcard hpos, rfl, fun s => ?_⟩
  rw [mul_div_mul_left _ _ hcard.ne', BoxLaw.integral_cond, hmass,
    BoxLaw.integral_OC hξ h hh s LO LC f g, div_eq_inv_mul]

end ReversibleCTMC

end GatingSDP
