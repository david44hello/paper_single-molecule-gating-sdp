-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Defs.Formulas
public import GatingSDP.Proofs.Sampling

/-!
# Probabilities of finite records of the stationary chain

The probability that the states at finitely many times lie in given sets is a product of transition
matrices, cut to these sets. From this follow the probabilities of one, two and three successive
runs of the frames.
-/

@[expose] public section

namespace GatingSDP

open Matrix MeasureTheory

namespace ReversibleCTMC

variable {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C]
variable (X : ReversibleCTMC O C)

open Classical in
/-- `cylTail t A k m i`: the probability, starting in state `i` at time `t k`, that the states at
the times `t k, …, t (k + m)` lie in the sets `A k, …, A (k + m)`. -/
noncomputable def cylTail (t : ℕ → ℝ) (A : ℕ → Set (O ⊕ C)) : ℕ → ℕ → (O ⊕ C → ℝ)
  | k, 0 => fun i => if i ∈ A k then 1 else 0
  | k, m + 1 => fun i =>
      if i ∈ A k then (X.P (t (k + 1) - t k) *ᵥ cylTail t A (k + 1) m) i else 0

variable {Ω : Type*} [MeasurableSpace Ω] {X} {Pr : Measure Ω} {ξ : ℝ → Ω → O ⊕ C}

/-! ### Splitting an event by the state at one time -/

/-- The transition probabilities of a step `h ≥ 0` are nonnegative. -/
private theorem P_nonneg (X : ReversibleCTMC O C) (h : ℝ) (hh : 0 ≤ h) (i j : O ⊕ C) :
    0 ≤ X.P h i j := by
  rcases hh.eq_or_lt with rfl | hh
  · rw [P, zero_smul, NormedSpace.exp_zero, Matrix.one_apply]
    split <;> norm_num
  · exact (X.thm_2_3_1_irreducible_proof h hh i j).le

/-- The probability of an event is the sum over the states at time `r` of the probabilities of the
event together with this state. -/
private theorem measure_split (hξ : X.IsStationaryChain Pr ξ) (r : ℝ) (hr : 0 ≤ r) (E : Set Ω) :
    Pr E = ∑ x, Pr ({ω | ξ r ω = x} ∩ E) := by
  have hU : (⋃ x, {ω | ξ r ω = x}) = Set.univ := by
    ext ω
    simp
  have hd : Pairwise (Function.onFun Disjoint fun x => {ω | ξ r ω = x}) := by
    intro x y hxy
    refine Set.disjoint_left.mpr fun ω hx hy => hxy ?_
    exact (show ξ r ω = x from hx).symm.trans hy
  calc Pr E = Pr.restrict E (⋃ x, {ω | ξ r ω = x}) := by
        rw [hU, Measure.restrict_apply_univ]
    _ = ∑ x, Pr.restrict E {ω | ξ r ω = x} := by
        rw [measure_iUnion hd fun x => hξ.measurable r hr x, tsum_fintype]
    _ = ∑ x, Pr ({ω | ξ r ω = x} ∩ E) :=
        Finset.sum_congr rfl fun x _ => Measure.restrict_apply (hξ.measurable r hr x)

/-- The law of the process is a probability measure. -/
theorem IsStationaryChain.isProbabilityMeasure (hξ : X.IsStationaryChain Pr ξ) :
    IsProbabilityMeasure Pr := by
  have h1 (x : O ⊕ C) : Pr ({ω | ξ 0 ω = x} ∩ Set.univ) = ENNReal.ofReal (X.pi x) := by
    have hl := hξ.law 0 (fun _ => 0) (fun _ => x) le_rfl monotone_const
    simpa using hl
  refine ⟨?_⟩
  rw [measure_split hξ 0 le_rfl, Finset.sum_congr rfl fun x _ => h1 x,
    ← ENNReal.ofReal_sum_of_nonneg fun x _ => (X.pi_pos x).le, X.pi_sum_one, ENNReal.ofReal_one]

/-- The weight `π(i₀) ∏_{j<k} P(i_j, i_{j+1})` of the first `k + 1` states of a path. -/
private noncomputable def weight (X : ReversibleCTMC O C) (t : ℕ → ℝ) (i : ℕ → O ⊕ C) (k : ℕ) : ℝ :=
  X.pi (i 0) * ∏ j ∈ Finset.range k, X.P (t (j + 1) - t j) (i j) (i (j + 1))

/-- One more state multiplies the weight with one transition probability. -/
private theorem weight_update (t : ℕ → ℝ) (i : ℕ → O ⊕ C) (k : ℕ) (x : O ⊕ C) :
    weight X t (Function.update i (k + 1) x) (k + 1) =
      weight X t i k * X.P (t (k + 1) - t k) (i k) x := by
  have hu (j : ℕ) (hj : j ≤ k) : Function.update i (k + 1) x j = i j :=
    Function.update_of_ne (by omega) _ _
  rw [weight, weight, Finset.prod_range_succ, hu 0 (Nat.zero_le k), hu k le_rfl,
    Function.update_self, ← mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  rw [hu j hj'.le, hu (j + 1) hj']

/-- The states up to time `t k` are given, and the states at the times `t k, …, t (k + m)` lie in
given sets. The probability is the weight of the given states times `cylTail`. -/
private theorem cylinder_prefix (hξ : X.IsStationaryChain Pr ξ) (t : ℕ → ℝ) (h0 : 0 ≤ t 0)
    (hm : Monotone t) (A : ℕ → Set (O ⊕ C)) (m : ℕ) : ∀ (k : ℕ) (i : ℕ → O ⊕ C),
    Pr.real {ω | (∀ j ≤ k, ξ (t j) ω = i j) ∧ ∀ j, k ≤ j → j ≤ k + m → ξ (t j) ω ∈ A j} =
      weight X t i k * X.cylTail t A k m (i k) := by
  have := hξ.isProbabilityMeasure
  induction m with
  | zero =>
    intro k i
    by_cases hk : i k ∈ A k
    · have he : {ω | (∀ j ≤ k, ξ (t j) ω = i j) ∧ ∀ j, k ≤ j → j ≤ k + 0 → ξ (t j) ω ∈ A j} =
          {ω | ∀ j ≤ k, ξ (t j) ω = i j} := by
        ext ω
        refine ⟨fun hω => hω.1, fun hω => ⟨hω, fun j hj hj' => ?_⟩⟩
        obtain rfl : j = k := by omega
        rw [hω j le_rfl]
        exact hk
      have hw : 0 ≤ weight X t i k := mul_nonneg (X.pi_pos _).le <| Finset.prod_nonneg fun j _ =>
        P_nonneg X _ (sub_nonneg.mpr (hm (Nat.le_succ j))) _ _
      rw [he, measureReal_def, hξ.law k t i h0 hm]
      simp only [cylTail, hk, ite_true, mul_one]
      exact ENNReal.toReal_ofReal hw
    · have he : {ω | (∀ j ≤ k, ξ (t j) ω = i j) ∧ ∀ j, k ≤ j → j ≤ k + 0 → ξ (t j) ω ∈ A j} =
          ∅ := by
        refine Set.eq_empty_of_forall_notMem fun ω hω => hk ?_
        rw [← hω.1 k le_rfl]
        exact hω.2 k le_rfl (by omega)
      rw [he]
      simp [cylTail, hk]
  | succ m ih =>
    intro k i
    by_cases hk : i k ∈ A k
    · have hs (x : O ⊕ C) : {ω | ξ (t (k + 1)) ω = x} ∩
          {ω | (∀ j ≤ k, ξ (t j) ω = i j) ∧ ∀ j, k ≤ j → j ≤ k + (m + 1) → ξ (t j) ω ∈ A j} =
          {ω | (∀ j ≤ k + 1, ξ (t j) ω = Function.update i (k + 1) x j) ∧
            ∀ j, k + 1 ≤ j → j ≤ k + 1 + m → ξ (t j) ω ∈ A j} := by
        ext ω
        constructor
        · rintro ⟨hx, hi, hA⟩
          refine ⟨fun j hj => ?_, fun j hj hj' => hA j (by omega) (by omega)⟩
          rcases Nat.lt_or_ge k j with hkj | hkj
          · obtain rfl : j = k + 1 := by omega
            rw [Function.update_self]
            exact hx
          · rw [Function.update_of_ne (by omega)]
            exact hi j hkj
        · rintro ⟨hi, hA⟩
          have hi' (j : ℕ) (hj : j ≤ k) : ξ (t j) ω = i j := by
            rw [hi j (by omega), Function.update_of_ne (by omega)]
          refine ⟨?_, hi', fun j hj hj' => ?_⟩
          · exact (hi (k + 1) le_rfl).trans (Function.update_self ..)
          · rcases hj.eq_or_lt with rfl | hj
            · rw [hi' k le_rfl]
              exact hk
            · exact hA j hj (by omega)
      rw [measureReal_def, measure_split hξ (t (k + 1)) (h0.trans (hm (Nat.zero_le _))),
        ENNReal.toReal_sum fun x _ => measure_ne_top _ _]
      simp only [hs, ← measureReal_def, ih, weight_update, Function.update_self, cylTail, hk,
        ite_true, mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    · have he : {ω | (∀ j ≤ k, ξ (t j) ω = i j) ∧
          ∀ j, k ≤ j → j ≤ k + (m + 1) → ξ (t j) ω ∈ A j} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun ω hω => hk ?_
        rw [← hω.1 k le_rfl]
        exact hω.2 k le_rfl (by omega)
      rw [he]
      simp [cylTail, hk]

/-- The states at finitely many times lie in given sets with the probability `π · cylTail`. -/
theorem IsStationaryChain.cylinder (hξ : X.IsStationaryChain Pr ξ) (n : ℕ) (t : ℕ → ℝ)
    (h0 : 0 ≤ t 0) (hm : Monotone t) (A : ℕ → Set (O ⊕ C)) :
    Pr.real {ω | ∀ k ≤ n, ξ (t k) ω ∈ A k} = X.pi ⬝ᵥ X.cylTail t A 0 n := by
  have := hξ.isProbabilityMeasure
  have hs (x : O ⊕ C) : {ω | ξ (t 0) ω = x} ∩ {ω | ∀ k ≤ n, ξ (t k) ω ∈ A k} =
      {ω | (∀ j ≤ 0, ξ (t j) ω = (fun _ => x) j) ∧
        ∀ j, 0 ≤ j → j ≤ 0 + n → ξ (t j) ω ∈ A j} := by
    ext ω
    simp
  rw [measureReal_def, measure_split hξ (t 0) h0, ENNReal.toReal_sum fun x _ => measure_ne_top _ _]
  simp only [hs, ← measureReal_def, cylinder_prefix hξ t h0 hm A n, weight, Finset.range_zero,
    Finset.prod_empty, mul_one, dotProduct]

/-- Every event that is a condition on the record of the frames is measurable, if it is a condition
on finitely many frames or a countable combination of such conditions. Here the record is a
measurable map into the sequences of states, with the product of the discrete `σ`-algebras. -/
theorem IsStationaryChain.measurable_frames (hξ : X.IsStationaryChain Pr ξ) (h : ℝ) (hh : 0 ≤ h) :
    @Measurable Ω (ℕ → O ⊕ C) _ (@MeasurableSpace.pi ℕ (fun _ => O ⊕ C) fun _ => ⊤)
      (frames ξ h) := by
  let _ : MeasurableSpace (O ⊕ C) := ⊤
  refine measurable_pi_iff.mpr fun k => measurable_to_countable' fun i => ?_
  exact hξ.measurable (k * h) (mul_nonneg k.cast_nonneg hh) i

/-! ### Runs of a sequence of states -/

/-- An open run has the length `n ≥ 1` if and only if `n` open frames are followed by a closed
frame. -/
private theorem openRun_eq_iff {O C : Type*} (y : ℕ → O ⊕ C) (s n : ℕ) (hn : 1 ≤ n) :
    openRun y s = n ↔ (∀ j < n, (y (s + j)).isLeft) ∧ (y (s + n)).isRight := by
  constructor
  · rintro rfl
    have hne : {n | (y (s + n)).isRight}.Nonempty := Nat.nonempty_of_pos_sInf hn
    refine ⟨fun j hj => ?_, Nat.sInf_mem hne⟩
    have := Nat.notMem_of_lt_sInf hj
    simpa using this
  · rintro ⟨h1, h2⟩
    refine le_antisymm (Nat.sInf_le h2) (le_csInf ⟨n, h2⟩ fun j hj => ?_)
    by_contra hlt
    have h3 := h1 j (not_le.mp hlt)
    have h4 : (y (s + j)).isRight := hj
    rw [← Sum.not_isLeft] at h4
    simp [h3] at h4

/-- The same for a closed run. -/
private theorem closedRun_eq_iff {O C : Type*} (y : ℕ → O ⊕ C) (s n : ℕ) (hn : 1 ≤ n) :
    closedRun y s = n ↔ (∀ j < n, (y (s + j)).isRight) ∧ (y (s + n)).isLeft := by
  have hc : closedRun y s = openRun (fun k => (y k).swap) s := by
    simp only [closedRun, openRun, Sum.isRight_swap]
  rw [hc, openRun_eq_iff _ _ _ hn]
  simp only [Sum.isRight_swap, Sum.isLeft_swap]

/-- A family of measurable functions, taken at a measurable index, is measurable. -/
private theorem measurable_at_index {g : Ω → ℕ} (hg : Measurable g) {F : ℕ → Ω → ℕ}
    (hF : ∀ a, Measurable (F a)) : Measurable fun ω => F (g ω) ω := by
  refine measurable_to_countable' fun b => ?_
  have he : (fun ω => F (g ω) ω) ⁻¹' {b} = ⋃ a, g ⁻¹' {a} ∩ F a ⁻¹' {b} := by
    ext ω
    simp
  rw [he]
  exact MeasurableSet.iUnion fun a =>
    (hg (measurableSet_singleton a)).inter (hF a (measurableSet_singleton b))

/-- The entry events and the run lengths are measurable. -/
theorem IsStationaryChain.measurable_runs (hξ : X.IsStationaryChain Pr ξ) (h : ℝ) (hh : 0 ≤ h)
    (s : ℕ) :
    MeasurableSet {ω | OpenEntry (frames ξ h ω) s} ∧
    MeasurableSet {ω | ClosedEntry (frames ξ h ω) s} ∧
    Measurable (fun ω => runO (frames ξ h ω) s) ∧ Measurable (fun ω => runOC (frames ξ h ω) s) ∧
    Measurable (fun ω => runOCO (frames ξ h ω) s) ∧ Measurable (fun ω => runC (frames ξ h ω) s) ∧
    Measurable (fun ω => runCO (frames ξ h ω) s) := by
  have hset (S : Set (O ⊕ C)) (k : ℕ) : MeasurableSet {ω | frames ξ h ω k ∈ S} := by
    let _ : MeasurableSpace (O ⊕ C) := ⊤
    exact (measurable_pi_iff.mp (hξ.measurable_frames h hh) k) (MeasurableSpace.measurableSet_top)
  have hR (k : ℕ) : MeasurableSet {ω | (frames ξ h ω k).isRight = true} := hset {i | i.isRight} k
  have hL (k : ℕ) : MeasurableSet {ω | (frames ξ h ω k).isLeft = true} := hset {i | i.isLeft} k
  have hO (r : ℕ) : Measurable fun ω => openRun (frames ξ h ω) r := by
    refine measurable_to_countable' fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have he : (fun ω => openRun (frames ξ h ω) r) ⁻¹' {0} =
          {ω | (frames ξ h ω r).isRight = true} ∪
            ⋂ j, {ω | (frames ξ h ω (r + j)).isRight = true}ᶜ := by
        ext ω
        simp [openRun, Nat.sInf_eq_zero, Set.eq_empty_iff_forall_notMem]
      rw [he]
      exact (hR r).union (MeasurableSet.iInter fun j => (hR _).compl)
    · have he : (fun ω => openRun (frames ξ h ω) r) ⁻¹' {n} =
          (⋂ j, ⋂ _ : j < n, {ω | (frames ξ h ω (r + j)).isLeft = true}) ∩
            {ω | (frames ξ h ω (r + n)).isRight = true} := by
        ext ω
        simp [openRun_eq_iff _ _ _ hn]
      rw [he]
      exact (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => hL _).inter (hR _)
  have hC (r : ℕ) : Measurable fun ω => closedRun (frames ξ h ω) r := by
    refine measurable_to_countable' fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have he : (fun ω => closedRun (frames ξ h ω) r) ⁻¹' {0} =
          {ω | (frames ξ h ω r).isLeft = true} ∪
            ⋂ j, {ω | (frames ξ h ω (r + j)).isLeft = true}ᶜ := by
        ext ω
        simp [closedRun, Nat.sInf_eq_zero, Set.eq_empty_iff_forall_notMem]
      rw [he]
      exact (hL r).union (MeasurableSet.iInter fun j => (hL _).compl)
    · have he : (fun ω => closedRun (frames ξ h ω) r) ⁻¹' {n} =
          (⋂ j, ⋂ _ : j < n, {ω | (frames ξ h ω (r + j)).isRight = true}) ∩
            {ω | (frames ξ h ω (r + n)).isLeft = true} := by
        ext ω
        simp [closedRun_eq_iff _ _ _ hn]
      rw [he]
      exact (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => hR _).inter (hL _)
  have h2 : Measurable fun ω => runOC (frames ξ h ω) s :=
    measurable_at_index (hO (s + 1)) fun a => hC (s + 1 + a)
  have h3 : Measurable fun ω => runOCO (frames ξ h ω) s :=
    measurable_at_index (F := fun b ω => openRun (frames ξ h ω) b)
      (((hO (s + 1)).const_add (s + 1)).add h2) hO
  exact ⟨(hR s).inter (hL (s + 1)), (hL s).inter (hR (s + 1)), hO (s + 1), h2, h3, hC (s + 1),
    measurable_at_index (hC (s + 1)) fun a => hO (s + 1 + a)⟩

/-! ### Records of equally spaced frames -/

/-- The set of the closed states. -/
private def shut : Set (O ⊕ C) := {i | i.isRight}
/-- The set of the open states. -/
private def opened : Set (O ⊕ C) := {i | i.isLeft}

/-- The time of frame `s + j`. -/
private def tm (h : ℝ) (s j : ℕ) : ℝ := (s + j : ℕ) * h

private theorem tm_step (h : ℝ) (s j : ℕ) : tm h s (j + 1) - tm h s j = h := by
  simp only [tm]
  push_cast
  ring

/-- The probability that the frames `s, …, s + n` lie in given sets. -/
private theorem frames_cylinder (hξ : X.IsStationaryChain Pr ξ) (h : ℝ) (hh : 0 < h) (s n : ℕ)
    (A : ℕ → Set (O ⊕ C)) :
    Pr.real {ω | ∀ k ≤ n, frames ξ h ω (s + k) ∈ A k} = X.pi ⬝ᵥ X.cylTail (tm h s) A 0 n := by
  refine hξ.cylinder n (tm h s) (mul_nonneg (Nat.cast_nonneg _) hh.le) (fun a b hab => ?_) A
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.add_le_add_left hab s)) hh.le

/-- An open run, and a closed run, starts at a given frame with probability `J_DT`. -/
theorem IsStationaryChain.entry_prob (hξ : X.IsStationaryChain Pr ξ) (h : ℝ) (hh : 0 < h) (s : ℕ) :
    Pr.real {ω | OpenEntry (frames ξ h ω) s} = X.JDT h ∧
    Pr.real {ω | ClosedEntry (frames ξ h ω) s} = X.JDT h := by
  have he (S T : Set (O ⊕ C)) : {ω | frames ξ h ω s ∈ S ∧ frames ξ h ω (s + 1) ∈ T} =
      {ω | ∀ k ≤ 1, frames ξ h ω (s + k) ∈ (fun k => if k = 0 then S else T) k} := by
    ext ω
    constructor
    · rintro ⟨h1, h2⟩ k hk
      interval_cases k
      · simpa using h1
      · simpa using h2
    · intro hω
      exact ⟨by simpa using hω 0 (by omega), by simpa using hω 1 le_rfl⟩
  constructor
  · refine (congrArg Pr.real (he shut opened)).trans ?_
    rw [frames_cylinder hξ h hh]
    simp [cylTail, tm_step, shut, opened, dotProduct, mulVec, Fintype.sum_sum_type, JDT,
      Finset.mul_sum]
  · refine (congrArg Pr.real (he opened shut)).trans ?_
    rw [frames_cylinder hξ h hh, JDT, Finset.sum_comm]
    simp [cylTail, tm_step, shut, opened, dotProduct, mulVec, Fintype.sum_sum_type,
      Finset.mul_sum, X.P_balance h (Sum.inr _) (Sum.inl _)]

/-! ### The tail of a record along one run -/

/-- A function on the states, divided by `√π`. -/
private noncomputable def scaled (X : ReversibleCTMC O C) (f : O ⊕ C → ℝ) : O ⊕ C → ℝ :=
  fun i => f i / X.sqrtPi i

/-- The division by `√π` turns `P` into `M`. -/
private theorem P_scaled (h : ℝ) (f : O ⊕ C → ℝ) :
    X.P h *ᵥ scaled X f = scaled X (X.M h *ᵥ f) := by
  funext i
  simp only [scaled, mulVec, dotProduct, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [X.P_eq_M]
  have hj := (X.sqrt_pos j).ne'
  field_simp

private theorem M_open (h : ℝ) (v : O → ℝ) (w : C → ℝ) (o : O) :
    (X.M h *ᵥ Sum.elim v w) (Sum.inl o) = (X.MOO h *ᵥ v) o + (X.MOC h *ᵥ w) o := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rfl

private theorem M_shut (h : ℝ) (v : O → ℝ) (w : C → ℝ) (c : C) :
    (X.M h *ᵥ Sum.elim v w) (Sum.inr c) = (X.MCO h *ᵥ v) c + (X.MCC h *ᵥ w) c := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rfl

/-- One step back in time from an open frame. -/
private theorem tail_open (h : ℝ) (s : ℕ) (A : ℕ → Set (O ⊕ C)) (k m : ℕ) (hk : A k = opened)
    (v : O → ℝ) (w : C → ℝ) (ht : X.cylTail (tm h s) A (k + 1) m = scaled X (Sum.elim v w)) :
    X.cylTail (tm h s) A k (m + 1) =
      scaled X (Sum.elim (X.MOO h *ᵥ v + X.MOC h *ᵥ w) 0) := by
  funext i
  simp only [cylTail, tm_step, ht, P_scaled]
  rcases i with o | c
  · have ho : Sum.inl o ∈ A k := hk ▸ rfl
    simp [ho, scaled, M_open]
  · have hc : Sum.inr c ∉ A k := by simp [hk, opened]
    simp [hc, scaled]

/-- One step back in time from a closed frame. -/
private theorem tail_shut (h : ℝ) (s : ℕ) (A : ℕ → Set (O ⊕ C)) (k m : ℕ) (hk : A k = shut)
    (v : O → ℝ) (w : C → ℝ) (ht : X.cylTail (tm h s) A (k + 1) m = scaled X (Sum.elim v w)) :
    X.cylTail (tm h s) A k (m + 1) =
      scaled X (Sum.elim 0 (X.MCO h *ᵥ v + X.MCC h *ᵥ w)) := by
  funext i
  simp only [cylTail, tm_step, ht, P_scaled]
  rcases i with o | c
  · have ho : Sum.inl o ∉ A k := by simp [hk, shut]
    simp [ho, scaled]
  · have hc : Sum.inr c ∈ A k := hk ▸ rfl
    simp [hc, scaled, M_shut]

/-- The last frame is open. -/
private theorem last_open (h : ℝ) (s : ℕ) (A : ℕ → Set (O ⊕ C)) (k : ℕ) (hk : A k = opened) :
    X.cylTail (tm h s) A k 0 = scaled X (Sum.elim X.aO 0) := by
  funext i
  rcases i with o | c
  · simp [cylTail, hk, opened, scaled, aO, (X.sqrt_pos (Sum.inl o)).ne']
  · simp [cylTail, hk, opened, scaled]

/-- The last frame is closed. -/
private theorem last_shut (h : ℝ) (s : ℕ) (A : ℕ → Set (O ⊕ C)) (k : ℕ) (hk : A k = shut) :
    X.cylTail (tm h s) A k 0 = scaled X (Sum.elim 0 X.aC) := by
  funext i
  rcases i with o | c
  · simp [cylTail, hk, shut, scaled]
  · simp [cylTail, hk, shut, scaled, aC, (X.sqrt_pos (Sum.inr c)).ne']

/-- The frames `k, …, k + r` are open and the frame after them is closed. -/
private theorem tail_open_run (h : ℝ) (s : ℕ) (A : ℕ → Set (O ⊕ C)) (m : ℕ) (w : C → ℝ) (r : ℕ) :
    ∀ k, (∀ j, k ≤ j → j ≤ k + r → A j = opened) →
      X.cylTail (tm h s) A (k + r + 1) m = scaled X (Sum.elim 0 w) →
      X.cylTail (tm h s) A k (m + r + 1) =
        scaled X (Sum.elim (X.MOO h ^ r *ᵥ (X.MOC h *ᵥ w)) 0) := by
  induction r with
  | zero =>
    intro k hA ht
    rw [tail_open h s A k (m + 0) (hA k le_rfl le_rfl) 0 w ht]
    simp
  | succ r ih =>
    intro k hA ht
    have hi := ih (k + 1) (fun j hj hj' => hA j (by omega) (by omega))
      (by rw [show k + 1 + r + 1 = k + (r + 1) + 1 by omega]; exact ht)
    rw [tail_open h s A k (m + (r + 1)) (hA k le_rfl (by omega)) _ 0 hi, mulVec_zero, add_zero,
      mulVec_mulVec, ← pow_succ']

/-- The frames `k, …, k + r` are closed and the frame after them is open. -/
private theorem tail_shut_run (h : ℝ) (s : ℕ) (A : ℕ → Set (O ⊕ C)) (m : ℕ) (v : O → ℝ) (r : ℕ) :
    ∀ k, (∀ j, k ≤ j → j ≤ k + r → A j = shut) →
      X.cylTail (tm h s) A (k + r + 1) m = scaled X (Sum.elim v 0) →
      X.cylTail (tm h s) A k (m + r + 1) =
        scaled X (Sum.elim 0 (X.MCC h ^ r *ᵥ (X.MCO h *ᵥ v))) := by
  induction r with
  | zero =>
    intro k hA ht
    rw [tail_shut h s A k (m + 0) (hA k le_rfl le_rfl) v 0 ht]
    simp
  | succ r ih =>
    intro k hA ht
    have hi := ih (k + 1) (fun j hj hj' => hA j (by omega) (by omega))
      (by rw [show k + 1 + r + 1 = k + (r + 1) + 1 by omega]; exact ht)
    rw [tail_shut h s A k (m + (r + 1)) (hA k le_rfl (by omega)) 0 _ hi, mulVec_zero, zero_add,
      mulVec_mulVec, ← pow_succ']

/-- The first frame is closed and the second one is open. -/
private theorem first_shut (h : ℝ) (s : ℕ) (A : ℕ → Set (O ⊕ C)) (m : ℕ) (h0 : A 0 = shut)
    (v : O → ℝ) (ht : X.cylTail (tm h s) A 1 m = scaled X (Sum.elim v 0)) :
    X.pi ⬝ᵥ X.cylTail (tm h s) A 0 (m + 1) = X.uODT h ⬝ᵥ v := by
  have hd : X.uODT h ⬝ᵥ v = X.aC ⬝ᵥ (X.MCO h *ᵥ v) := by
    rw [uODT, X.MCO_eq, dotProduct_mulVec, vecMul_transpose]
  rw [tail_shut h s A 0 m h0 v 0 ht, mulVec_zero, add_zero, hd]
  simp only [dotProduct, Fintype.sum_sum_type, scaled, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
    zero_div, mul_zero, Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← X.sqrt_sq, aC]
  have hc := (X.sqrt_pos (Sum.inr c)).ne'
  field_simp

/-- The first frame is open and the second one is closed. -/
private theorem first_open (h : ℝ) (s : ℕ) (A : ℕ → Set (O ⊕ C)) (m : ℕ) (h0 : A 0 = opened)
    (w : C → ℝ) (ht : X.cylTail (tm h s) A 1 m = scaled X (Sum.elim 0 w)) :
    X.pi ⬝ᵥ X.cylTail (tm h s) A 0 (m + 1) = X.uCDT h ⬝ᵥ w := by
  have hd : X.uCDT h ⬝ᵥ w = X.aO ⬝ᵥ (X.MOC h *ᵥ w) := by
    rw [uCDT, X.MCO_eq, dotProduct_mulVec, mulVec_transpose]
  rw [tail_open h s A 0 m h0 0 w ht, mulVec_zero, zero_add, hd]
  simp only [dotProduct, Fintype.sum_sum_type, scaled, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
    zero_div, mul_zero, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [← X.sqrt_sq, aO]
  have ho := (X.sqrt_pos (Sum.inl o)).ne'
  field_simp

/-! ### Successive runs as records -/

/-- Frame `0` in `S`, then `a` frames in `T`, `b` frames in `S`, `c` frames in `T`, and all later
frames in `S`. -/
private def pattern (S T : Set (O ⊕ C)) (a b c k : ℕ) : Set (O ⊕ C) :=
  if k = 0 then S else if k ≤ a then T else if k ≤ a + b then S else if k ≤ a + b + c then T else S

section Pattern

variable (S T : Set (O ⊕ C)) (a b c : ℕ)

omit [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C] in
private theorem pattern_zero : pattern S T a b c 0 = S := by
  simp [pattern]

omit [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C] in
private theorem pattern_one (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ a) : pattern S T a b c k = T := by
  simp [pattern, h2, show k ≠ 0 by omega]

omit [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C] in
private theorem pattern_two (k : ℕ) (h1 : a + 1 ≤ k) (h2 : k ≤ a + b) :
    pattern S T a b c k = S := by
  simp [pattern, h2, show k ≠ 0 by omega, show ¬k ≤ a by omega]

omit [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C] in
private theorem pattern_three (k : ℕ) (h1 : a + b + 1 ≤ k) (h2 : k ≤ a + b + c) :
    pattern S T a b c k = T := by
  simp [pattern, h2, show k ≠ 0 by omega, show ¬k ≤ a by omega, show ¬k ≤ a + b by omega]

omit [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C] in
private theorem pattern_four (k : ℕ) (h1 : a + b + c + 1 ≤ k) : pattern S T a b c k = S := by
  simp [pattern, show k ≠ 0 by omega, show ¬k ≤ a by omega, show ¬k ≤ a + b by omega,
    show ¬k ≤ a + b + c by omega]

omit [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C] in
/-- A record that follows the pattern up to the frame after the first block. -/
private theorem record_one (y : ℕ → O ⊕ C) (s : ℕ) :
    (∀ k ≤ a + 1, y (s + k) ∈ pattern S T a 1 c k) ↔
      y s ∈ S ∧ (∀ j < a, y (s + 1 + j) ∈ T) ∧ y (s + 1 + a) ∈ S := by
  constructor
  · intro hy
    refine ⟨?_, fun j hj => ?_, ?_⟩
    · simpa only [pattern_zero, Nat.add_zero] using hy 0 (by omega)
    · have := hy (1 + j) (by omega)
      rwa [pattern_one S T a 1 c _ (by omega) (by omega), ← add_assoc] at this
    · have := hy (1 + a) (by omega)
      rwa [pattern_two S T a 1 c _ (by omega) (by omega), ← add_assoc] at this
  · rintro ⟨h0, h1, h2⟩ k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rwa [pattern_zero]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk0
    rw [← add_assoc]
    rcases Nat.lt_or_ge j a with hj | hj
    · rw [pattern_one S T a 1 c _ (by omega) (by omega)]
      exact h1 j hj
    · obtain rfl : j = a := by omega
      rwa [pattern_two S T j 1 c _ (by omega) (by omega)]

omit [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C] in
/-- A record that follows the pattern up to the frame after the second block. -/
private theorem record_two (hb : 1 ≤ b) (y : ℕ → O ⊕ C) (s : ℕ) :
    (∀ k ≤ a + b + 1, y (s + k) ∈ pattern S T a b 1 k) ↔
      (y s ∈ S ∧ (∀ j < a, y (s + 1 + j) ∈ T) ∧ y (s + 1 + a) ∈ S) ∧
      (∀ j < b, y (s + 1 + a + j) ∈ S) ∧ y (s + 1 + a + b) ∈ T := by
  constructor
  · intro hy
    have h2 (j : ℕ) (hj : j < b) : y (s + 1 + a + j) ∈ S := by
      have := hy (1 + a + j) (by omega)
      rwa [pattern_two S T a b 1 _ (by omega) (by omega), ← add_assoc, ← add_assoc] at this
    refine ⟨⟨?_, fun j hj => ?_, h2 0 hb⟩, h2, ?_⟩
    · simpa only [pattern_zero, Nat.add_zero] using hy 0 (by omega)
    · have := hy (1 + j) (by omega)
      rwa [pattern_one S T a b 1 _ (by omega) (by omega), ← add_assoc] at this
    · have := hy (1 + a + b) (by omega)
      rwa [pattern_three S T a b 1 _ (by omega) (by omega), ← add_assoc, ← add_assoc] at this
  · rintro ⟨⟨h0, h1, -⟩, h2, h3⟩ k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rwa [pattern_zero]
    rcases Nat.lt_or_ge a k with hka | hka
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 1 + a ≤ k by omega)
      rw [← add_assoc, ← add_assoc]
      rcases Nat.lt_or_ge j b with hj | hj
      · rw [pattern_two S T a b 1 _ (by omega) (by omega)]
        exact h2 j hj
      · obtain rfl : j = b := by omega
        rwa [pattern_three S T a j 1 _ (by omega) (by omega)]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk0
      rw [pattern_one S T a b 1 _ (by omega) (by omega), ← add_assoc]
      exact h1 j (by omega)

omit [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C] in
/-- A record that follows the pattern up to the frame after the third block. -/
private theorem record_three (hb : 1 ≤ b) (hc : 1 ≤ c) (y : ℕ → O ⊕ C) (s : ℕ) :
    (∀ k ≤ a + b + c + 1, y (s + k) ∈ pattern S T a b c k) ↔
      ((y s ∈ S ∧ (∀ j < a, y (s + 1 + j) ∈ T) ∧ y (s + 1 + a) ∈ S) ∧
      (∀ j < b, y (s + 1 + a + j) ∈ S) ∧ y (s + 1 + a + b) ∈ T) ∧
      (∀ j < c, y (s + 1 + a + b + j) ∈ T) ∧ y (s + 1 + a + b + c) ∈ S := by
  have hp (k : ℕ) (hk : k ≤ a + b + 1) : pattern S T a b c k = pattern S T a b 1 k := by
    rcases Nat.lt_or_ge (a + b) k with h1 | h1
    · rw [pattern_three S T a b c k h1 (by omega), pattern_three S T a b 1 k h1 hk]
    · simp [pattern, h1]
  rw [← record_two S T a b hb]
  constructor
  · intro hy
    refine ⟨fun k hk => hp k hk ▸ hy k (by omega), fun j hj => ?_, ?_⟩
    · have := hy (1 + a + b + j) (by omega)
      rwa [pattern_three S T a b c _ (by omega) (by omega), ← add_assoc, ← add_assoc,
        ← add_assoc] at this
    · have := hy (1 + a + b + c) (by omega)
      rwa [pattern_four S T a b c _ (by omega), ← add_assoc, ← add_assoc, ← add_assoc] at this
  · rintro ⟨h1, h2, h3⟩ k hk
    rcases Nat.lt_or_ge (a + b) k with hka | hka
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 1 + a + b ≤ k by omega)
      rw [← add_assoc, ← add_assoc, ← add_assoc]
      rcases Nat.lt_or_ge j c with hj | hj
      · rw [pattern_three S T a b c _ (by omega) (by omega)]
        exact h2 j hj
      · obtain rfl : j = c := by omega
        rwa [pattern_four S T a b j _ (by omega)]
    · rw [hp k (by omega)]
      exact h1 k (by omega)

end Pattern

/-- One open run as a record. -/
private theorem open_run_iff {O C : Type*} (y : ℕ → O ⊕ C) (s n : ℕ) (hn : 1 ≤ n) :
    OpenEntry y s ∧ runO y s = n ↔ y s ∈ (shut : Set (O ⊕ C)) ∧
      (∀ j < n, y (s + 1 + j) ∈ (opened : Set (O ⊕ C))) ∧
        y (s + 1 + n) ∈ (shut : Set (O ⊕ C)) := by
  rw [runO, openRun_eq_iff _ _ _ hn, OpenEntry]
  exact ⟨fun hy => ⟨hy.1.1, hy.2⟩, fun hy => ⟨⟨hy.1, hy.2.1 0 hn⟩, hy.2⟩⟩

/-- One closed run as a record. -/
private theorem closed_run_iff {O C : Type*} (y : ℕ → O ⊕ C) (s n : ℕ) (hn : 1 ≤ n) :
    ClosedEntry y s ∧ runC y s = n ↔ y s ∈ (opened : Set (O ⊕ C)) ∧
      (∀ j < n, y (s + 1 + j) ∈ (shut : Set (O ⊕ C))) ∧
        y (s + 1 + n) ∈ (opened : Set (O ⊕ C)) := by
  rw [runC, closedRun_eq_iff _ _ _ hn, ClosedEntry]
  exact ⟨fun hy => ⟨hy.1.1, hy.2⟩, fun hy => ⟨⟨hy.1, hy.2.1 0 hn⟩, hy.2⟩⟩

/-- One open run of length `n`. -/
theorem IsStationaryChain.run_prob (hξ : X.IsStationaryChain Pr ξ) (h : ℝ) (hh : 0 < h) (s n : ℕ)
    (hn : 1 ≤ n) :
    Pr.real {ω | OpenEntry (frames ξ h ω) s ∧ runO (frames ξ h ω) s = n} =
      X.uODT h ⬝ᵥ (X.MOO h ^ (n - 1) *ᵥ X.uODT h) := by
  have he : {ω | OpenEntry (frames ξ h ω) s ∧ runO (frames ξ h ω) s = n} =
      {ω | ∀ k ≤ n + 1, frames ξ h ω (s + k) ∈ pattern shut opened n 1 1 k} := by
    ext ω
    exact (open_run_iff _ s n hn).trans (record_one shut opened n 1 _ s).symm
  rw [he, frames_cylinder hξ h hh]
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 := last_shut (X := X) h s (pattern shut opened (a + 1) 1 1) (a + 1 + 1)
    (pattern_two _ _ _ _ _ _ le_rfl le_rfl)
  have h2 := tail_open_run h s (pattern shut opened (a + 1) 1 1) 0 X.aC a 1
    (fun j hj hj' => pattern_one _ _ _ _ _ _ hj (by omega)) (by rwa [Nat.add_comm 1 a])
  rw [Nat.zero_add] at h2
  exact first_shut h s _ (a + 1) (pattern_zero ..) _ h2

/-- An open run of length `n` and the closed run of length `c` after it. -/
theorem IsStationaryChain.run_prob_OC (hξ : X.IsStationaryChain Pr ξ) (h : ℝ) (hh : 0 < h)
    (s n c : ℕ) (hn : 1 ≤ n) (hc : 1 ≤ c) :
    Pr.real {ω | OpenEntry (frames ξ h ω) s ∧ runO (frames ξ h ω) s = n ∧
        runOC (frames ξ h ω) s = c} =
      X.uODT h ⬝ᵥ ((X.MOO h ^ (n - 1) * X.MOC h * X.MCC h ^ (c - 1)) *ᵥ X.uCDT h) := by
  have he : {ω | OpenEntry (frames ξ h ω) s ∧ runO (frames ξ h ω) s = n ∧
      runOC (frames ξ h ω) s = c} =
      {ω | ∀ k ≤ n + c + 1, frames ξ h ω (s + k) ∈ pattern shut opened n c 1 k} := by
    ext ω
    refine Iff.trans ?_ (record_two shut opened n c hc _ s).symm
    rw [← open_run_iff _ s n hn, Set.mem_ofPred_eq, ← and_assoc]
    refine and_congr_right fun hy => ?_
    rw [runOC, hy.2]
    exact closedRun_eq_iff _ _ _ hc
  rw [he, frames_cylinder hξ h hh]
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hc
  have h1 := last_open (X := X) h s (pattern shut opened (a + 1) (b + 1) 1) (a + 1 + 1 + b + 1)
    (pattern_three _ _ _ _ _ _ (by omega) (by omega))
  have h2 := tail_shut_run h s _ 0 X.aO b (a + 1 + 1)
    (fun j hj hj' => pattern_two _ _ _ _ _ _ hj (by omega)) h1
  have h3 := tail_open_run h s (pattern shut opened (a + 1) (b + 1) 1) _ _ a 1
    (fun j hj hj' => pattern_one _ _ _ _ _ _ hj (by omega))
    (by rw [Nat.add_comm 1 a]; exact h2)
  have h4 := first_shut h s _ _ (pattern_zero ..) _ h3
  rw [show 0 + b + 1 + a + 1 + 1 = a + 1 + (b + 1) + 1 by omega] at h4
  simpa only [Nat.add_sub_cancel, mulVec_mulVec, uCDT, Matrix.mul_assoc] using h4

/-- A closed run of length `c` and the open run of length `n` after it. -/
theorem IsStationaryChain.run_prob_CO (hξ : X.IsStationaryChain Pr ξ) (h : ℝ) (hh : 0 < h)
    (s c n : ℕ) (hc : 1 ≤ c) (hn : 1 ≤ n) :
    Pr.real {ω | ClosedEntry (frames ξ h ω) s ∧ runC (frames ξ h ω) s = c ∧
        runCO (frames ξ h ω) s = n} =
      X.uCDT h ⬝ᵥ ((X.MCC h ^ (c - 1) * X.MCO h * X.MOO h ^ (n - 1)) *ᵥ X.uODT h) := by
  have he : {ω | ClosedEntry (frames ξ h ω) s ∧ runC (frames ξ h ω) s = c ∧
      runCO (frames ξ h ω) s = n} =
      {ω | ∀ k ≤ c + n + 1, frames ξ h ω (s + k) ∈ pattern opened shut c n 1 k} := by
    ext ω
    refine Iff.trans ?_ (record_two opened shut c n hn _ s).symm
    rw [← closed_run_iff _ s c hc, Set.mem_ofPred_eq, ← and_assoc]
    refine and_congr_right fun hy => ?_
    rw [runCO, hy.2]
    exact openRun_eq_iff _ _ _ hn
  rw [he, frames_cylinder hξ h hh]
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hc
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 := last_shut (X := X) h s (pattern opened shut (a + 1) (b + 1) 1) (a + 1 + 1 + b + 1)
    (pattern_three _ _ _ _ _ _ (by omega) (by omega))
  have h2 := tail_open_run h s _ 0 X.aC b (a + 1 + 1)
    (fun j hj hj' => pattern_two _ _ _ _ _ _ hj (by omega)) h1
  have h3 := tail_shut_run h s (pattern opened shut (a + 1) (b + 1) 1) _ _ a 1
    (fun j hj hj' => pattern_one _ _ _ _ _ _ hj (by omega))
    (by rw [Nat.add_comm 1 a]; exact h2)
  have h4 := first_open h s _ _ (pattern_zero ..) _ h3
  rw [show 0 + b + 1 + a + 1 + 1 = a + 1 + (b + 1) + 1 by omega] at h4
  simpa only [Nat.add_sub_cancel, mulVec_mulVec, uODT, Matrix.mul_assoc] using h4

/-- Three successive runs: open of length `n`, closed of length `c`, open of length `n'`. -/
theorem IsStationaryChain.run_prob_OCO (hξ : X.IsStationaryChain Pr ξ) (h : ℝ) (hh : 0 < h)
    (s n c n' : ℕ) (hn : 1 ≤ n) (hc : 1 ≤ c) (hn' : 1 ≤ n') :
    Pr.real {ω | OpenEntry (frames ξ h ω) s ∧ runO (frames ξ h ω) s = n ∧
        runOC (frames ξ h ω) s = c ∧ runOCO (frames ξ h ω) s = n'} =
      X.uODT h ⬝ᵥ ((X.MOO h ^ (n - 1) * X.MOC h * X.MCC h ^ (c - 1) * X.MCO h *
        X.MOO h ^ (n' - 1)) *ᵥ X.uODT h) := by
  have he : {ω | OpenEntry (frames ξ h ω) s ∧ runO (frames ξ h ω) s = n ∧
      runOC (frames ξ h ω) s = c ∧ runOCO (frames ξ h ω) s = n'} =
      {ω | ∀ k ≤ n + c + n' + 1, frames ξ h ω (s + k) ∈ pattern shut opened n c n' k} := by
    ext ω
    refine Iff.trans ?_ (record_three shut opened n c n' hc hn' _ s).symm
    rw [← open_run_iff _ s n hn, Set.mem_ofPred_eq, ← and_assoc, ← and_assoc]
    refine Iff.trans (and_congr_right fun hy => ?_) (and_congr_left' (and_congr_right fun hy => ?_))
    · rw [runOCO, hy.1.2, hy.2]
      exact openRun_eq_iff _ _ _ hn'
    · rw [runOC, hy.2]
      exact closedRun_eq_iff _ _ _ hc
  rw [he, frames_cylinder hξ h hh]
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hc
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn'
  have h1 := last_shut (X := X) h s (pattern shut opened (a + 1) (b + 1) (d + 1))
    (a + 1 + 1 + b + 1 + d + 1) (pattern_four _ _ _ _ _ _ (by omega))
  have h2 := tail_open_run h s _ 0 X.aC d (a + 1 + 1 + b + 1)
    (fun j hj hj' => pattern_three _ _ _ _ _ _ (by omega) (by omega)) h1
  have h3 := tail_shut_run h s _ _ _ b (a + 1 + 1)
    (fun j hj hj' => pattern_two _ _ _ _ _ _ hj (by omega)) h2
  have h4 := tail_open_run h s (pattern shut opened (a + 1) (b + 1) (d + 1)) _ _ a 1
    (fun j hj hj' => pattern_one _ _ _ _ _ _ hj (by omega))
    (by rw [Nat.add_comm 1 a]; exact h3)
  have h5 := first_shut h s _ _ (pattern_zero ..) _ h4
  rw [show 0 + d + 1 + b + 1 + a + 1 + 1 = a + 1 + (b + 1) + (d + 1) + 1 by omega] at h5
  simpa only [Nat.add_sub_cancel, mulVec_mulVec, uODT, Matrix.mul_assoc] using h5

end ReversibleCTMC

end GatingSDP
