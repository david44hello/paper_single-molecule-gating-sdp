-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Proofs.Cylinders
public import GatingSDP.Proofs.Discrete
public import GatingSDP.Proofs.Transition
public import GatingSDP.Proofs.Stroboscopic
public import GatingSDP.Proofs.Positivity
public import Mathlib.Analysis.Asymptotics.Theta

/-!
# Recordings of fixed length, and the entry rate
-/

@[expose] public section

namespace GatingSDP

open Matrix MeasureTheory ProbabilityTheory Asymptotics Filter Topology

universe u

/-! ## Runs that are decided by finitely many frames -/

section Agreement

variable {O C : Type*}

/-- A positive infimum of a set of natural numbers is its least element. -/
private theorem sInf_eq_iff_least {A : Set ℕ} {n : ℕ} (hn : 1 ≤ n) :
    sInf A = n ↔ (∀ j < n, j ∉ A) ∧ n ∈ A := by
  constructor
  · intro he
    have hne : A.Nonempty := by
      by_contra hc
      rw [Set.not_nonempty_iff_eq_empty.mp hc, Nat.sInf_empty] at he
      omega
    refine ⟨fun j hj => Nat.notMem_of_lt_sInf (by omega), ?_⟩
    rw [← he]
    exact Nat.sInf_mem hne
  · rintro ⟨hlt, hmem⟩
    refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨n, hmem⟩ fun j hj => ?_)
    by_contra hc
    exact hlt j (by omega) hj

/-- An open run from frame `s` on has the length `n ≥ 1` exactly if the frames
`s, …, s + n − 1` are open and frame `s + n` is closed. -/
private theorem openRun_eq_iff (y : ℕ → O ⊕ C) (s : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    openRun y s = n ↔ (∀ j < n, ¬ (y (s + j)).isRight) ∧ (y (s + n)).isRight :=
  sInf_eq_iff_least hn

/-- The same for a closed run. -/
private theorem closedRun_eq_iff (y : ℕ → O ⊕ C) (s : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    closedRun y s = n ↔ (∀ j < n, ¬ (y (s + j)).isLeft) ∧ (y (s + n)).isLeft :=
  sInf_eq_iff_least hn

/-- Records that agree on the open frames agree on the closed frames. -/
private theorem isRight_agree {y y' : ℕ → O ⊕ C} {k : ℕ} (hk : (y k).isLeft = (y' k).isLeft) :
    (y k).isRight = (y' k).isRight := by
  cases hl : y k <;> cases hr : y' k <;> simp_all

/-- An open run that ends inside the common part of two records has the same length in both. -/
private theorem openRun_agree {y y' : ℕ → O ⊕ C} {T : ℕ}
    (hy : ∀ k < T, (y k).isLeft = (y' k).isLeft) {s : ℕ} (h1 : 1 ≤ openRun y s)
    (hT : s + openRun y s < T) : openRun y' s = openRun y s := by
  obtain ⟨hlt, hend⟩ := (openRun_eq_iff y s h1).mp rfl
  refine (openRun_eq_iff y' s h1).mpr ⟨fun j hj => ?_, ?_⟩
  · rw [← isRight_agree (hy (s + j) (by omega))]
    exact hlt j hj
  · rw [← isRight_agree (hy _ hT)]
    exact hend

/-- A closed run that ends inside the common part of two records has the same length in both. -/
private theorem closedRun_agree {y y' : ℕ → O ⊕ C} {T : ℕ}
    (hy : ∀ k < T, (y k).isLeft = (y' k).isLeft) {s : ℕ} (h1 : 1 ≤ closedRun y s)
    (hT : s + closedRun y s < T) : closedRun y' s = closedRun y s := by
  obtain ⟨hlt, hend⟩ := (closedRun_eq_iff y s h1).mp rfl
  refine (closedRun_eq_iff y' s h1).mpr ⟨fun j hj => ?_, ?_⟩
  · rw [← hy (s + j) (by omega)]
    exact hlt j hj
  · rw [← hy _ hT]
    exact hend

/-- The paired box at an open entry passes from a record to every record that agrees with it, with
the same run lengths. -/
private theorem boxOC_transfer {y y' : ℕ → O ⊕ C} {T : ℕ}
    (hy : ∀ k < T, (y k).isLeft = (y' k).isLeft) {s LO LC : ℕ} (hT : s + 1 + LO + LC < T)
    (hb : BoxOC y s LO LC) :
    BoxOC y' s LO LC ∧ runO y' s = runO y s ∧ runOC y' s = runOC y s := by
  obtain ⟨⟨he0, he1⟩, ⟨hO1, hO2⟩, hC1, hC2⟩ := hb
  have hO : runO y' s = runO y s := openRun_agree hy hO1 (by unfold runO at hO2; omega)
  have hC : runOC y' s = runOC y s := by
    unfold runOC at hC1 hC2 ⊢
    rw [hO]
    exact closedRun_agree hy hC1 (by omega)
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, hO, hC⟩
  · rw [← isRight_agree (hy s (by omega))]
    exact he0
  · rw [← hy (s + 1) (by omega)]
    exact he1
  · rw [hO]
    exact ⟨hO1, hO2⟩
  · rw [hC]
    exact ⟨hC1, hC2⟩

/-- The same for the paired box at a closed entry. -/
private theorem boxCO_transfer {y y' : ℕ → O ⊕ C} {T : ℕ}
    (hy : ∀ k < T, (y k).isLeft = (y' k).isLeft) {s LO LC : ℕ} (hT : s + 1 + LO + LC < T)
    (hb : BoxCO y s LO LC) :
    BoxCO y' s LO LC ∧ runC y' s = runC y s ∧ runCO y' s = runCO y s := by
  obtain ⟨⟨he0, he1⟩, ⟨hC1, hC2⟩, hO1, hO2⟩ := hb
  have hC : runC y' s = runC y s := closedRun_agree hy hC1 (by unfold runC at hC2; omega)
  have hO : runCO y' s = runCO y s := by
    unfold runCO at hO1 hO2 ⊢
    rw [hC]
    exact openRun_agree hy hO1 (by omega)
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, hC, hO⟩
  · rw [← hy s (by omega)]
    exact he0
  · rw [← isRight_agree (hy (s + 1) (by omega))]
    exact he1
  · rw [hC]
    exact ⟨hC1, hC2⟩
  · rw [hO]
    exact ⟨hO1, hO2⟩

/-- The same for the box with three runs. -/
private theorem boxOCO_transfer {y y' : ℕ → O ⊕ C} {T : ℕ}
    (hy : ∀ k < T, (y k).isLeft = (y' k).isLeft) {s LO LC : ℕ} (hT : s + 1 + 2 * LO + LC < T)
    (hb : BoxOCO y s LO LC) :
    BoxOCO y' s LO LC ∧ runO y' s = runO y s ∧ runOC y' s = runOC y s ∧
      runOCO y' s = runOCO y s := by
  obtain ⟨he, hO, hC, hO1, hO2⟩ := hb
  obtain ⟨⟨he', hO', hC'⟩, hrO, hrC⟩ :=
    boxOC_transfer hy (by omega : s + 1 + LO + LC < T) ⟨he, hO, hC⟩
  have hrO2 : runOCO y' s = runOCO y s := by
    have h1 := hO.2
    have h2 := hC.2
    unfold runOCO at hO1 hO2 ⊢
    rw [hrO, hrC]
    exact openRun_agree hy hO1 (by omega)
  refine ⟨⟨he', hO', hC', ?_⟩, hrO, hrC, hrO2⟩
  rw [hrO2]
  exact ⟨hO1, hO2⟩

end Agreement

namespace ReversibleCTMC

variable {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C]
variable {Ω : Type*} [MeasurableSpace Ω]

omit [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C] in
/-- **Theorem 2.4(4)**, the box is decided inside the recording. Let two records agree, open or
closed, on the frames `0, …, T − 1`. At an entry with `t_start = s + 1` and
`t_start + 2 L_O + L_C < T` the box event and the three run lengths are the same for both, and for
the paired boxes `t_start + L_O + L_C < T` is enough. -/
theorem thm_2_4_4_observed_proof (y y' : ℕ → O ⊕ C) (T : ℕ)
    (hy : ∀ k < T, (y k).isLeft = (y' k).isLeft) (s LO LC : ℕ) :
    (s + 1 + 2 * LO + LC < T → (BoxOCO y s LO LC ↔ BoxOCO y' s LO LC) ∧
      (BoxOCO y s LO LC → runO y s = runO y' s ∧ runOC y s = runOC y' s ∧
        runOCO y s = runOCO y' s)) ∧
    (s + 1 + LO + LC < T → (BoxOC y s LO LC ↔ BoxOC y' s LO LC) ∧
      (BoxOC y s LO LC → runO y s = runO y' s ∧ runOC y s = runOC y' s) ∧
      (BoxCO y s LO LC ↔ BoxCO y' s LO LC) ∧
      (BoxCO y s LO LC → runC y s = runC y' s ∧ runCO y s = runCO y' s)) := by
  have hy' : ∀ k < T, (y' k).isLeft = (y k).isLeft := fun k hk => (hy k hk).symm
  refine ⟨fun hT => ⟨⟨fun hb => (boxOCO_transfer hy hT hb).1,
    fun hb => (boxOCO_transfer hy' hT hb).1⟩, fun hb => ?_⟩, fun hT =>
    ⟨⟨fun hb => (boxOC_transfer hy hT hb).1, fun hb => (boxOC_transfer hy' hT hb).1⟩,
      fun hb => ?_, ⟨fun hb => (boxCO_transfer hy hT hb).1,
        fun hb => (boxCO_transfer hy' hT hb).1⟩, fun hb => ?_⟩⟩
  · obtain ⟨_, h1, h2, h3⟩ := boxOCO_transfer hy hT hb
    exact ⟨h1.symm, h2.symm, h3.symm⟩
  · obtain ⟨_, h1, h2⟩ := boxOC_transfer hy hT hb
    exact ⟨h1.symm, h2.symm⟩
  · obtain ⟨_, h1, h2⟩ := boxCO_transfer hy hT hb
    exact ⟨h1.symm, h2.symm⟩

end ReversibleCTMC

/-! ## The chain with two states and a recording of six frames -/

section TwoStates

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The run lengths of a complete triple inside a recording of six frames. -/
private def sixCases : Finset (ℕ × ℕ × ℕ) := {(1, 1, 1), (2, 1, 1), (1, 2, 1), (1, 1, 2)}

/-- The event of an entry at frame `1` that is followed by three runs of given lengths. -/
private def runEvent (y : Ω → ℕ → Fin 1 ⊕ Fin 1) (q : ℕ × ℕ × ℕ) : Set Ω :=
  {ω | OpenEntry (y ω) 0 ∧ runO (y ω) 0 = q.1 ∧ runOC (y ω) 0 = q.2.1 ∧ runOCO (y ω) 0 = q.2.2}

/-- A complete triple inside six frames has one of the four listed length triples. -/
private theorem complete_iff (y : ℕ → Fin 1 ⊕ Fin 1) :
    CompleteOCO y 0 6 ↔ OpenEntry y 0 ∧ (runO y 0, runOC y 0, runOCO y 0) ∈ sixCases := by
  simp only [CompleteOCO, sixCases, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨he, h1, h2, h3, h4⟩
    exact ⟨he, by omega⟩
  · rintro ⟨he, hq⟩
    exact ⟨he, by omega, by omega, by omega, by omega⟩

omit [MeasurableSpace Ω] in
/-- A function of the lengths of the two open runs, cut to the complete triples, is a sum over the
four cases. -/
private theorem indicator_cases (y : Ω → ℕ → Fin 1 ⊕ Fin 1) (g : ℕ → ℕ → ℝ) (ω : Ω) :
    {ω | CompleteOCO (y ω) 0 6}.indicator (fun ω => g (runO (y ω) 0) (runOCO (y ω) 0)) ω =
      ∑ q ∈ sixCases, (runEvent y q).indicator (fun _ => g q.1 q.2.2) ω := by
  classical
  by_cases hc : CompleteOCO (y ω) 0 6
  · obtain ⟨he, hq⟩ := (complete_iff (y ω)).mp hc
    rw [Set.indicator_of_mem (show ω ∈ {ω | CompleteOCO (y ω) 0 6} from hc),
      Finset.sum_eq_single_of_mem _ hq, Set.indicator_of_mem]
    · exact ⟨he, rfl, rfl, rfl⟩
    · intro q _ hne
      refine Set.indicator_of_notMem (fun hmem => hne ?_) _
      obtain ⟨_, h1, h2, h3⟩ := hmem
      rw [h1, h2, h3]
  · rw [Set.indicator_of_notMem (show ω ∉ {ω | CompleteOCO (y ω) 0 6} from hc)]
    refine (Finset.sum_eq_zero fun q hq => Set.indicator_of_notMem (fun hmem => hc ?_) _).symm
    obtain ⟨he, h1, h2, h3⟩ := hmem
    exact (complete_iff (y ω)).mpr ⟨he, by rw [h1, h2, h3]; exact hq⟩

variable {X : ReversibleCTMC (Fin 1) (Fin 1)} {Pr : Measure Ω} {ξ : ℝ → Ω → Fin 1 ⊕ Fin 1}

/-- The events with given run lengths are measurable. -/
private theorem measurableSet_runEvent (hξ : X.IsStationaryChain Pr ξ) (h : ℝ) (hh : 0 < h)
    (q : ℕ × ℕ × ℕ) : MeasurableSet (runEvent (frames ξ h) q) := by
  obtain ⟨he, _, h1, h2, h3, _⟩ := hξ.measurable_runs h hh.le 0
  exact he.inter ((h1 (measurableSet_singleton q.1)).inter
    ((h2 (measurableSet_singleton q.2.1)).inter (h3 (measurableSet_singleton q.2.2))))

/-- The event of a complete triple is measurable. -/
private theorem measurableSet_complete (hξ : X.IsStationaryChain Pr ξ) (h : ℝ) (hh : 0 < h) :
    MeasurableSet {ω | CompleteOCO (frames ξ h ω) 0 6} := by
  have he : {ω | CompleteOCO (frames ξ h ω) 0 6} = ⋃ q ∈ sixCases, runEvent (frames ξ h) q := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    rw [complete_iff]
    constructor
    · rintro ⟨h0, hq⟩
      exact ⟨_, hq, h0, rfl, rfl, rfl⟩
    · rintro ⟨q, hq, h0, h1, h2, h3⟩
      exact ⟨h0, by rw [h1, h2, h3]; exact hq⟩
  rw [he]
  exact Finset.measurableSet_biUnion _ fun q _ => measurableSet_runEvent hξ h hh q

/-- On the diagonal the matrices `P` and `M` agree. -/
private theorem P_diag (X : ReversibleCTMC (Fin 1) (Fin 1)) (h : ℝ) (i : Fin 1 ⊕ Fin 1) :
    X.P h i i = X.M h i i := by
  rw [X.P_eq_M, mul_div_cancel_right₀ _ (X.sqrt_pos i).ne']

/-- There is a weight `w > 0` such that the four cases have the probabilities
`w a^(n−1) b^(c−1) a^(n'−1)`. -/
private theorem runEvent_prob (hξ : X.IsStationaryChain Pr ξ) (h : ℝ) (hh : 0 < h) :
    ∃ w : ℝ, 0 < w ∧ ∀ q ∈ sixCases, Pr.real (runEvent (frames ξ h) q) =
      w * (X.P h (Sum.inl 0) (Sum.inl 0) ^ (q.1 - 1) * X.P h (Sum.inr 0) (Sum.inr 0) ^ (q.2.1 - 1) *
        X.P h (Sum.inl 0) (Sum.inl 0) ^ (q.2.2 - 1)) := by
  have hM : 0 < X.M h (Sum.inl 0) (Sum.inr 0) := by
    rw [X.M_eq_P]
    exact div_pos (mul_pos (X.sqrt_pos _) (X.thm_2_3_1_irreducible_proof h hh _ _)) (X.sqrt_pos _)
  have hu : 0 < X.uODT h 0 := by
    have he : X.uODT h 0 = X.M h (Sum.inl 0) (Sum.inr 0) * X.sqrtPi (Sum.inr 0) := by
      simp only [ReversibleCTMC.uODT, mulVec, dotProduct, Fin.sum_univ_one]
      rfl
    rw [he]
    exact mul_pos hM (X.sqrt_pos _)
  refine ⟨X.uODT h 0 ^ 2 * X.M h (Sum.inl 0) (Sum.inr 0) ^ 2, by positivity, fun q hq => ?_⟩
  have hq1 : 1 ≤ q.1 ∧ 1 ≤ q.2.1 ∧ 1 ≤ q.2.2 := by
    revert q
    decide
  have hpow (A : Matrix (Fin 1) (Fin 1) ℝ) (k : ℕ) : (A ^ k) 0 0 = A 0 0 ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, Matrix.mul_apply, Fin.sum_univ_one, ih]
  rw [runEvent, hξ.run_prob_OCO h hh 0 _ _ _ hq1.1 hq1.2.1 hq1.2.2, X.MCO_eq, P_diag, P_diag]
  simp only [mulVec, dotProduct, Fin.sum_univ_one, Matrix.mul_apply, hpow, transpose_apply]
  change X.uODT h 0 * (X.M h (Sum.inl 0) (Sum.inl 0) ^ (q.1 - 1) * X.M h (Sum.inl 0) (Sum.inr 0) *
    X.M h (Sum.inr 0) (Sum.inr 0) ^ (q.2.1 - 1) * X.M h (Sum.inl 0) (Sum.inr 0) *
    X.M h (Sum.inl 0) (Sum.inl 0) ^ (q.2.2 - 1) * X.uODT h 0) = _
  ring

/-- The complete triple has a positive probability, and the conditional mean of a function of the
two open run lengths is the weighted mean over the four cases. -/
private theorem integral_cases (hξ : X.IsStationaryChain Pr ξ) (h : ℝ) (hh : 0 < h) :
    let a := X.P h (Sum.inl 0) (Sum.inl 0)
    let b := X.P h (Sum.inr 0) (Sum.inr 0)
    0 < Pr {ω | CompleteOCO (frames ξ h ω) 0 6} ∧ ∀ g : ℕ → ℕ → ℝ,
      ∫ ω, g (runO (frames ξ h ω) 0) (runOCO (frames ξ h ω) 0)
        ∂Pr[|{ω | CompleteOCO (frames ξ h ω) 0 6}] =
      (g 1 1 + g 2 1 * a + g 1 1 * b + g 1 2 * a) / (1 + 2 * a + b) := by
  intro a b
  have := hξ.isProbabilityMeasure
  have ha : 0 < a := X.thm_2_3_1_irreducible_proof h hh _ _
  have hb : 0 < b := X.thm_2_3_1_irreducible_proof h hh _ _
  obtain ⟨w, hw, hq⟩ := runEvent_prob hξ h hh
  have hE := measurableSet_complete hξ h hh
  have hsum (g : ℕ → ℕ → ℝ) :
      ∫ ω in {ω | CompleteOCO (frames ξ h ω) 0 6},
        g (runO (frames ξ h ω) 0) (runOCO (frames ξ h ω) 0) ∂Pr =
      w * (g 1 1 + g 2 1 * a + g 1 1 * b + g 1 2 * a) := by
    rw [← integral_indicator hE]
    simp_rw [indicator_cases (frames ξ h) g]
    rw [integral_finsetSum _ fun q _ =>
      (integrable_const _).indicator (measurableSet_runEvent hξ h hh q)]
    simp_rw [integral_indicator_const _ (measurableSet_runEvent hξ h hh _)]
    rw [Finset.sum_congr rfl fun q hmem => by rw [hq q hmem]]
    simp only [sixCases, smul_eq_mul]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num
    ring
  have hP : Pr.real {ω | CompleteOCO (frames ξ h ω) 0 6} = w * (1 + 2 * a + b) := by
    have h1 := hsum fun _ _ => 1
    rw [setIntegral_const, smul_eq_mul, mul_one] at h1
    rw [h1]
    ring
  have hpos : 0 < Pr.real {ω | CompleteOCO (frames ξ h ω) 0 6} := by
    rw [hP]
    positivity
  refine ⟨(ENNReal.toReal_pos_iff.mp hpos).1, fun g => ?_⟩
  rw [ProbabilityTheory.cond, integral_smul_measure, hsum, ENNReal.toReal_inv, ← Measure.real, hP,
    smul_eq_mul]
  field_simp

end TwoStates

/-- **Theorem 2.4(4)**, why the box is needed. For every chain with one open and one closed state
take a recording of six frames and the entry at frame `1`. Given a complete triple inside the
recording, the covariance of the probes of the two open runs is
`−a² (1 − z)² / (1 + 2a + b)²`, where `a` and `b` are the probabilities to stay open and to stay
closed for one step. So it is negative for every probe `z ≠ 1`, although the chain is reversible. -/
theorem thm_2_4_4_naive_proof {Ω : Type*} [MeasurableSpace Ω] (X : ReversibleCTMC (Fin 1) (Fin 1))
    {Pr : Measure Ω} {ξ : ℝ → Ω → Fin 1 ⊕ Fin 1} (hξ : X.IsStationaryChain Pr ξ) (h : ℝ)
    (hh : 0 < h) (z : ℝ) :
    let a := X.P h (Sum.inl 0) (Sum.inl 0)
    let b := X.P h (Sum.inr 0) (Sum.inr 0)
    let covC := cov[fun ω => probe 1 z (runO (frames ξ h ω) 0),
      fun ω => probe 1 z (runOCO (frames ξ h ω) 0); Pr[|{ω | CompleteOCO (frames ξ h ω) 0 6}]]
    0 < Pr {ω | CompleteOCO (frames ξ h ω) 0 6} ∧
      covC = -(a ^ 2 * (1 - z) ^ 2 / (1 + 2 * a + b) ^ 2) ∧ (z ≠ 1 → covC < 0) := by
  intro a b covC
  have ha : 0 < a := X.thm_2_3_1_irreducible_proof h hh _ _
  have hb : 0 < b := X.thm_2_3_1_irreducible_proof h hh _ _
  obtain ⟨hpos, hint⟩ := integral_cases hξ h hh
  have hcov : covC = -(a ^ 2 * (1 - z) ^ 2 / (1 + 2 * a + b) ^ 2) := by
    have h1 := hint fun n _ => probe 1 z n
    have h2 := hint fun _ n => probe 1 z n
    have h3 := hint fun n n' =>
      (probe 1 z n - (1 + z * a + b + a) / (1 + 2 * a + b)) *
        (probe 1 z n' - (1 + a + b + z * a) / (1 + 2 * a + b))
    have hp1 : probe 1 z 1 = 1 := by simp [probe]
    have hp2 : probe 1 z 2 = z := by simp [probe]
    simp only [hp1, hp2, one_mul] at h1 h2 h3
    change ∫ ω, (_ - ∫ ω, _ ∂_) * (_ - ∫ ω, _ ∂_) ∂_ = _
    rw [h1, h2, h3]
    change _ / (1 + 2 * a + b) = _
    field_simp
    ring
  refine ⟨hpos, hcov, fun hz => ?_⟩
  rw [hcov, neg_lt_zero]
  have hz' : 0 < (1 - z) ^ 2 := by
    have : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
    positivity
  positivity

namespace ReversibleCTMC

variable {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C]
variable {Ω : Type*} [MeasurableSpace Ω]

omit [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C] [MeasurableSpace Ω] in
open Classical in
/-- The number of entries before frame `n` is a sum of indicators. -/
private theorem entries_ncard (y : ℕ → O ⊕ C) (n : ℕ) :
    ({s | s < n ∧ OpenEntry y s}.ncard : ℝ) =
      ∑ s ∈ Finset.range n, if OpenEntry y s then 1 else 0 := by
  have he : {s | s < n ∧ OpenEntry y s} = ((Finset.range n).filter (OpenEntry y) : Set ℕ) := by
    ext s
    simp
  rw [he, Set.ncard_coe_finset, Finset.card_filter]
  push_cast
  rfl

/-- The expected number of entries before frame `n` is `n J_DT`. -/
private theorem integral_entries {X : ReversibleCTMC O C} {Pr : Measure Ω} {ξ : ℝ → Ω → O ⊕ C}
    (hξ : X.IsStationaryChain Pr ξ) (h : ℝ) (hh : 0 < h) (n : ℕ) :
    ∫ ω, ({s | s < n ∧ OpenEntry (frames ξ h ω) s}.ncard : ℝ) ∂Pr = n * X.JDT h := by
  classical
  have := hξ.isProbabilityMeasure
  have hE (s : ℕ) : MeasurableSet {ω | OpenEntry (frames ξ h ω) s} :=
    (hξ.measurable_runs h hh.le s).1
  have hi (s : ℕ) : (fun ω => if OpenEntry (frames ξ h ω) s then (1 : ℝ) else 0) =
      {ω | OpenEntry (frames ξ h ω) s}.indicator fun _ => 1 := by
    ext ω
    simp [Set.indicator_apply]
  simp_rw [entries_ncard]
  rw [integral_finsetSum]
  · simp_rw [hi, integral_indicator_const _ (hE _), (hξ.entry_prob h hh _).1]
    simp
  · intro s _
    rw [hi]
    exact (integrable_const _).indicator (hE s)

/-- **Proposition 2.11**, the entry rate. The expected number of open runs that start in `n` steps
of length `h` is `r_entry(h) · n h`. As `h → ∞`, `h r_entry(h) → π_O^tot π_C^tot > 0`, so `r_entry`
is of the exact order `1/h`, and the recording time `T_req = N_req / r_entry` for `N_req(h) > 0`
pairs satisfies `T_req(h) / (h N_req(h)) → 1 / (π_O^tot π_C^tot)`. -/
theorem prop_2_11_entry_rate_proof [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) {Pr : Measure Ω}
    {ξ : ℝ → Ω → O ⊕ C} (hξ : X.IsStationaryChain Pr ξ) :
    (∀ (h : ℝ) (n : ℕ), 0 < h → ∫ ω, ({s | s < n ∧ OpenEntry (frames ξ h ω) s}.ncard : ℝ) ∂Pr =
      X.rEntry h * (n * h)) ∧
    0 < X.piOtot * ∑ c, X.pi (Sum.inr c) ∧
    Tendsto (fun h => h * X.rEntry h) atTop (𝓝 (X.piOtot * ∑ c, X.pi (Sum.inr c))) ∧
    X.rEntry =Θ[atTop] (fun h : ℝ => 1 / h) ∧
    ∀ Nreq : ℝ → ℝ, (∀ h, 0 < Nreq h) →
      Tendsto (fun h => Nreq h / X.rEntry h / (h * Nreq h)) atTop
        (𝓝 (1 / (X.piOtot * ∑ c, X.pi (Sum.inr c)))) := by
  have hO : 0 < X.piOtot := Finset.sum_pos (fun o _ => X.pi_pos _) Finset.univ_nonempty
  have hC : 0 < ∑ c, X.pi (Sum.inr c) :=
    Finset.sum_pos (fun c _ => X.pi_pos _) Finset.univ_nonempty
  have hpos := mul_pos hO hC
  have hlim : Tendsto (fun h => h * X.rEntry h) atTop
      (𝓝 (X.piOtot * ∑ c, X.pi (Sum.inr c))) := by
    refine X.prop_2_11_flux_limit_proof.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with h hh
    rw [rEntry, mul_div_cancel₀ _ hh.ne']
  refine ⟨fun h n hh => ?_, hpos, hlim, ?_, fun Nreq hN => ?_⟩
  · rw [integral_entries hξ h hh, rEntry]
    field_simp
  · refine (isTheta_of_div_tendsto_nhds_ne_zero (hlim.congr fun h => ?_) hpos.ne').symm
    rw [div_div_eq_mul_div, div_one, mul_comm]
  · refine (by simpa only [one_div] using hlim.inv₀ hpos.ne' :
      Tendsto (fun h => (h * X.rEntry h)⁻¹) atTop _).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with h hh
    have h1 := (hN h).ne'
    have h2 : X.rEntry h ≠ 0 := (div_pos (X.JDT_pos h hh) hh).ne'
    field_simp

end ReversibleCTMC

end GatingSDP
