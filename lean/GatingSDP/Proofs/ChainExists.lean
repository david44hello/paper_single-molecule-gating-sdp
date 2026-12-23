-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib
public import GatingSDP.Defs.Formulas
public import GatingSDP.Proofs.Sampling
public import GatingSDP.Proofs.Transition

/-!
# A stationary version of the chain with right-continuous paths

The construction has four steps.

1. For a stochastic matrix, a chain on the natural numbers with all its finite-dimensional laws.
2. For the matrices `P h`, a law on the functions `ℚ → S` with the finite-dimensional laws of the
   chain at the rational times. It is a limit point of the chains on the grids with step `1 / m!`,
   and it exists because the probability measures on a compact space form a compact space.
3. Almost every path on the rational times has finite variation up to every time, because the mean
   variation on the grids is bounded. So it has a value immediately after every real time. These
   values form a right-continuous path.
4. The laws at real times are limits of the laws at rational times.
-/

@[expose] public section

namespace GatingSDP

open Matrix MeasureTheory ProbabilityTheory Asymptotics Filter Topology
open scoped ENNReal

universe u

namespace ChainExists

/-! ## A chain on the natural numbers -/

section Chain

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

omit [Fintype S] [DecidableEq S] in
/-- The paths with the state `l` at one time form a measurable set. -/
theorem measurableSet_coord {ι : Type*} (k : ι) (l : S) :
    MeasurableSet {y : ι → S | y k = l} := by
  have h : Measurable fun y : ι → S => y k := measurable_pi_apply k
  exact h (MeasurableSet.singleton l)

/-- The kernel of one step of a chain with transition matrix `T`. -/
noncomputable def step (T : Matrix S S ℝ) : Kernel S S :=
  Kernel.ofFunOfCountable fun i => ∑ j, ENNReal.ofReal (T i j) • Measure.dirac j

/-- The step kernel gives the state `j` the mass `T i j`. -/
theorem step_singleton (T : Matrix S S ℝ) (i j : S) :
    step T i {j} = ENNReal.ofReal (T i j) := by
  change (∑ k, ENNReal.ofReal (T i k) • Measure.dirac k) {j} = _
  simp [Measure.finsetSum_apply, Set.indicator_apply]

omit [DecidableEq S] in
/-- The step kernel of a stochastic matrix is a Markov kernel. -/
theorem step_markov {T : Matrix S S ℝ} (h0 : ∀ i j, 0 ≤ T i j) (h1 : ∀ i, ∑ j, T i j = 1) :
    IsMarkovKernel (step T) := by
  refine ⟨fun i => ⟨?_⟩⟩
  change (∑ k, ENNReal.ofReal (T i k) • Measure.dirac k) Set.univ = _
  simp [Measure.finsetSum_apply, ← ENNReal.ofReal_sum_of_nonneg fun j _ => h0 i j, h1]

/-- The kernel from the first `n + 1` states to the next state. -/
noncomputable def hist (T : Matrix S S ℝ) (n : ℕ) :
    Kernel (∀ _ : Finset.Iic n, S) S :=
  (step T).comap (fun y => y ⟨n, Finset.mem_Iic.2 le_rfl⟩) (measurable_pi_apply _)

/-- The initial law with weights `p`. -/
noncomputable def start (p : S → ℝ) : Measure S := ∑ j, ENNReal.ofReal (p j) • Measure.dirac j

/-- The initial law gives the state `j` the mass `p j`. -/
theorem start_singleton (p : S → ℝ) (j : S) : start p {j} = ENNReal.ofReal (p j) := by
  simp [start, Measure.finsetSum_apply, Set.indicator_apply]

omit [DecidableEq S] [DiscreteMeasurableSpace S] in
/-- Nonnegative weights with sum `1` give a probability measure. -/
theorem start_prob {p : S → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) :
    IsProbabilityMeasure (start p) := by
  refine ⟨?_⟩
  simp [start, Measure.finsetSum_apply, ← ENNReal.ofReal_sum_of_nonneg fun j _ => h0 j, h1]

/-- **Chain on the natural numbers**: a law on sequences under which the first state has weights
`p` and one more step is made with the matrix `T`, whatever the past was. -/
theorem exists_steps {p : S → ℝ} {T : Matrix S S ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (h0 : ∀ i j, 0 ≤ T i j) (h1 : ∀ i, ∑ j, T i j = 1) :
    ∃ ν : Measure (ℕ → S), IsProbabilityMeasure ν ∧
      (∀ i, ν {y | y 0 = i} = ENNReal.ofReal (p i)) ∧
      ∀ (n : ℕ) (A : Set (ℕ → S)), (∀ y z, (∀ k ≤ n, y k = z k) → y ∈ A → z ∈ A) → ∀ i j,
        ν (A ∩ {y | y n = i} ∩ {y | y (n + 1) = j}) =
          ν (A ∩ {y | y n = i}) * ENNReal.ofReal (T i j) := by
  have := step_markov h0 h1
  have := start_prob hp0 hp1
  have : ∀ n, IsMarkovKernel (hist T n) := fun n => by unfold hist; infer_instance
  let ν : Measure (ℕ → S) := Kernel.trajMeasure (X := fun _ => S) (start p) (hist T)
  have hν : IsProbabilityMeasure ν := by dsimp only [ν]; infer_instance
  refine ⟨ν, hν, fun i => ?_, fun n A hA i j => ?_⟩
  · have hm : ν.map (Preorder.frestrictLe (π := fun _ => S) 0) =
        (start p).map (MeasurableEquiv.piUnique _).symm := by
      dsimp only [ν]
      rw [Kernel.trajMeasure, Measure.map_comp _ _ (by fun_prop), Kernel.traj_map_frestrictLe,
        Kernel.partialTraj_self, Measure.id_comp]
    have hs : {y : ℕ → S | y 0 = i} = Preorder.frestrictLe (π := fun _ => S) 0 ⁻¹'
        {z | z ⟨0, Finset.mem_Iic.2 le_rfl⟩ = i} := rfl
    have hz : MeasurableSet {z : ∀ _ : Finset.Iic 0, S | z ⟨0, Finset.mem_Iic.2 le_rfl⟩ = i} :=
      measurableSet_coord _ i
    rw [hs, ← Measure.map_apply (by fun_prop) hz, hm, Measure.map_apply (by fun_prop) hz,
      ← start_singleton]
    rfl
  · let r : (ℕ → S) → (∀ _ : Finset.Iic n, S) := Preorder.frestrictLe (π := fun _ => S) n
    have hr : Measurable r := by dsimp only [r]; fun_prop
    let B : Set (∀ _ : Finset.Iic n, S) := r '' (A ∩ {y | y n = i})
    have hB : MeasurableSet B := (Set.toFinite B).measurableSet
    have hAB : A ∩ {y | y n = i} = r ⁻¹' B := by
      refine Set.Subset.antisymm (Set.subset_preimage_image _ _) ?_
      rintro y ⟨z, ⟨hzA, hzi⟩, hzy⟩
      have hk : ∀ k ≤ n, z k = y k := fun k hk => congrFun hzy ⟨k, Finset.mem_Iic.2 hk⟩
      exact ⟨hA z y hk hzA, (hk n le_rfl).symm.trans hzi⟩
    have hBi : ∀ z ∈ B, z ⟨n, Finset.mem_Iic.2 le_rfl⟩ = i := by
      rintro _ ⟨z, ⟨_, hzi⟩, rfl⟩
      exact hzi
    have key := congrArg (fun m => m (B ×ˢ ({j} : Set S)))
      (Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure (X := fun _ => S)
        (μ₀ := start p) (κ := hist T) (a := n))
    rw [Measure.compProd_apply_prod hB (MeasurableSet.singleton j),
      Measure.map_apply (by fun_prop) (hB.prod (MeasurableSet.singleton j))] at key
    have hset : A ∩ {y | y n = i} ∩ {y | y (n + 1) = j} =
        (fun y : ℕ → S => (r y, y (n + 1))) ⁻¹' (B ×ˢ ({j} : Set S)) := by
      rw [hAB]; rfl
    rw [hset]
    refine key.symm.trans ?_
    rw [setLIntegral_congr_fun (g := fun _ => ENNReal.ofReal (T i j)) hB, setLIntegral_const,
      Measure.map_apply hr hB, hAB, mul_comm]
    intro z hz
    change step T (z ⟨n, Finset.mem_Iic.2 le_rfl⟩) {j} = _
    rw [hBi z hz, step_singleton]

/-- Several steps at once are made with the power of the matrix. -/
theorem steps_pow {T : Matrix S S ℝ} (h0 : ∀ i j, 0 ≤ T i j) {ν : Measure (ℕ → S)}
    (hν : ∀ (n : ℕ) (A : Set (ℕ → S)), (∀ y z, (∀ k ≤ n, y k = z k) → y ∈ A → z ∈ A) → ∀ i j,
        ν (A ∩ {y | y n = i} ∩ {y | y (n + 1) = j}) =
          ν (A ∩ {y | y n = i}) * ENNReal.ofReal (T i j))
    (n : ℕ) (A : Set (ℕ → S)) (hA : ∀ y z, (∀ k ≤ n, y k = z k) → y ∈ A → z ∈ A) (i : S)
    (d : ℕ) (j : S) :
    ν (A ∩ {y | y n = i} ∩ {y | y (n + d) = j}) =
      ν (A ∩ {y | y n = i}) * ENNReal.ofReal ((T ^ d) i j) := by
  have hpow : ∀ d i j, 0 ≤ (T ^ d) i j := by
    intro d
    induction d with
    | zero => intro i j; rw [pow_zero, one_apply]; split_ifs <;> norm_num
    | succ d ih =>
      intro i j
      rw [pow_succ, mul_apply]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (ih i k) (h0 k j)
  have hmeas : ∀ k l, MeasurableSet {y : ℕ → S | y k = l} := measurableSet_coord
  induction d generalizing j with
  | zero =>
    rw [pow_zero, one_apply, add_zero]
    split_ifs with hij
    · subst hij
      rw [Set.inter_assoc, Set.inter_self, ENNReal.ofReal_one, mul_one]
    · rw [ENNReal.ofReal_zero, mul_zero]
      refine measure_mono_null ?_ (measure_empty (μ := ν))
      rintro y ⟨⟨_, h2⟩, h3⟩
      exact hij (h2.symm.trans h3)
  | succ d ih =>
    have hsplit : A ∩ {y | y n = i} ∩ {y | y (n + (d + 1)) = j} =
        ⋃ l, A ∩ {y | y n = i} ∩ {y | y (n + d) = l} ∩ {y | y (n + d + 1) = j} := by
      ext y
      simp [and_assoc, add_assoc]
    have hAm : MeasurableSet A := by
      let r : (ℕ → S) → (∀ _ : Finset.Iic n, S) := Preorder.frestrictLe (π := fun _ => S) n
      have hr : Measurable r := by dsimp only [r]; fun_prop
      have hAB : A = r ⁻¹' (r '' A) := by
        refine Set.Subset.antisymm (Set.subset_preimage_image _ _) ?_
        rintro y ⟨z, hzA, hzy⟩
        exact hA z y (fun k hk => congrFun hzy ⟨k, Finset.mem_Iic.2 hk⟩) hzA
      rw [hAB]
      exact hr (Set.toFinite _).measurableSet
    rw [hsplit, measure_iUnion, tsum_fintype]
    · have hl : ∀ l, ν (A ∩ {y | y n = i} ∩ {y | y (n + d) = l} ∩ {y | y (n + d + 1) = j}) =
          ν (A ∩ {y | y n = i}) * ENNReal.ofReal ((T ^ d) i l * T l j) := by
        intro l
        rw [hν (n + d) (A ∩ {y | y n = i}) _ l j, ih l, mul_assoc,
          ENNReal.ofReal_mul (hpow d i l)]
        rintro y z hyz ⟨hy1, hy2⟩
        exact ⟨hA y z (fun k hk => hyz k (hk.trans (Nat.le_add_right n d))) hy1,
          (hyz n (Nat.le_add_right n d)).symm.trans hy2⟩
      rw [Finset.sum_congr rfl fun l _ => hl l, ← Finset.mul_sum,
        ← ENNReal.ofReal_sum_of_nonneg fun l _ => mul_nonneg (hpow d i l) (h0 l j), pow_succ,
        mul_apply]
    · intro a b hab
      refine Set.disjoint_left.2 ?_
      rintro y ⟨⟨_, h2⟩, _⟩ ⟨⟨_, h3⟩, _⟩
      exact hab (h2.symm.trans h3)
    · exact fun l => (((hAm.inter (hmeas _ _)).inter (hmeas _ _)).inter (hmeas _ _))

/-- **Finite-dimensional laws of a stationary chain on the natural numbers.** -/
theorem exists_chain {p : S → ℝ} {T : Matrix S S ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (h0 : ∀ i j, 0 ≤ T i j) (h1 : ∀ i, ∑ j, T i j = 1) (hs : p ᵥ* T = p) :
    ∃ ν : Measure (ℕ → S), IsProbabilityMeasure ν ∧
      ∀ (n : ℕ) (a : ℕ → ℕ) (i : ℕ → S), Monotone a →
        ν {y | ∀ k ≤ n, y (a k) = i k} = ENNReal.ofReal
          (p (i 0) * ∏ k ∈ Finset.range n, (T ^ (a (k + 1) - a k)) (i k) (i (k + 1))) := by
  obtain ⟨ν, hν, hν0, hν1⟩ := exists_steps hp0 hp1 h0 h1
  have hpow := steps_pow h0 hν1
  have hp : ∀ d, p ᵥ* T ^ d = p := by
    intro d
    induction d with
    | zero => rw [pow_zero, vecMul_one]
    | succ d ih => rw [pow_succ, ← vecMul_vecMul, ih, hs]
  have hTnn : ∀ d i j, 0 ≤ (T ^ d) i j := by
    intro d
    induction d with
    | zero => intro i j; rw [pow_zero, one_apply]; split_ifs <;> norm_num
    | succ d ih =>
      intro i j
      rw [pow_succ, mul_apply]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (ih i k) (h0 k j)
  have hmeas : ∀ k l, MeasurableSet {y : ℕ → S | y k = l} := measurableSet_coord
  have hone : ∀ d j, ν {y | y d = j} = ENNReal.ofReal (p j) := by
    intro d j
    have hsplit : {y : ℕ → S | y d = j} =
        ⋃ i, Set.univ ∩ {y | y 0 = i} ∩ {y | y (0 + d) = j} := by
      ext y
      simp
    rw [hsplit, measure_iUnion, tsum_fintype]
    · rw [Finset.sum_congr rfl fun i _ => hpow 0 Set.univ (fun _ _ _ _ => trivial) i d j]
      simp only [Set.univ_inter, hν0]
      rw [Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_mul (hp0 i)).symm,
        ← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hp0 i) (hTnn d i j)]
      exact congrArg ENNReal.ofReal (congrFun (hp d) j)
    · intro b c hbc
      refine Set.disjoint_left.2 ?_
      rintro y ⟨⟨_, h2⟩, _⟩ ⟨⟨_, h3⟩, _⟩
      exact hbc (h2.symm.trans h3)
    · exact fun l => ((MeasurableSet.univ.inter (hmeas _ _)).inter (hmeas _ _))
  refine ⟨ν, hν, fun n a i ha => ?_⟩
  induction n with
  | zero => simpa using hone (a 0) (i 0)
  | succ n ih =>
    have hset : {y : ℕ → S | ∀ k ≤ n + 1, y (a k) = i k} =
        {y | ∀ k ≤ n, y (a k) = i k} ∩ {y | y (a n) = i n} ∩
          {y | y (a n + (a (n + 1) - a n)) = i (n + 1)} := by
      ext y
      simp only [Nat.add_sub_cancel' (ha n.le_succ), Set.mem_ofPred_eq, Set.mem_inter_iff]
      refine ⟨fun h => ⟨⟨fun k hk => h k (hk.trans n.le_succ), h n n.le_succ⟩, h _ le_rfl⟩, ?_⟩
      rintro ⟨⟨h2, _⟩, h3⟩ k hk
      rcases Nat.le_succ_iff.1 hk with hk | rfl
      · exact h2 k hk
      · exact h3
    have hself : {y : ℕ → S | ∀ k ≤ n, y (a k) = i k} ∩ {y | y (a n) = i n} =
        {y | ∀ k ≤ n, y (a k) = i k} :=
      Set.inter_eq_left.2 fun y hy => hy n le_rfl
    rw [hset, hpow, hself, ih, Finset.prod_range_succ, ← mul_assoc,
      ENNReal.ofReal_mul (mul_nonneg (hp0 _) (Finset.prod_nonneg fun k _ => hTnn _ _ _))]
    intro y z hyz hy k hk
    exact (hyz (a k) (ha hk)).symm.trans (hy k hk)

end Chain

/-! ## The chain at the rational times -/

section Rational

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Weights `p` and matrices `P h` for `h ≥ 0` that belong to a stationary chain in continuous
time on a finite set. -/
structure IsTransition (p : S → ℝ) (P : ℝ → Matrix S S ℝ) : Prop where
  weight_nonneg : ∀ i, 0 ≤ p i
  weight_sum : ∑ i, p i = 1
  zero : P 0 = 1
  add : ∀ s t, 0 ≤ s → 0 ≤ t → P (s + t) = P s * P t
  nonneg : ∀ h, 0 ≤ h → ∀ i j, 0 ≤ P h i j
  row : ∀ h, 0 ≤ h → ∀ i, ∑ j, P h i j = 1
  stationary : ∀ h, 0 ≤ h → p ᵥ* P h = p
  continuous : Continuous P
  bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ h, 0 ≤ h → ∀ i, 1 - B * h ≤ P h i i

/-- The semigroup property for `d` equal steps: `P h ^ d = P (d h)`. -/
theorem IsTransition.pow {p : S → ℝ} {P : ℝ → Matrix S S ℝ} (hP : IsTransition p P) {h : ℝ}
    (hh : 0 ≤ h) (d : ℕ) : P h ^ d = P (d * h) := by
  induction d with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, hP.zero]
  | succ d ih =>
    rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, hP.add _ _ (by positivity) hh]

/-- A rational number `q ≥ 0` lies on the grid with step `1 / m!` for all large `m`. -/
theorem eventually_grid {q : ℚ} (hq : 0 ≤ q) :
    ∀ᶠ m : ℕ in atTop, ((⌊q * (m.factorial : ℚ)⌋₊ : ℕ) : ℚ) = q * (m.factorial : ℚ) := by
  filter_upwards [eventually_ge_atTop q.den] with m hm
  obtain ⟨c, hc⟩ := Nat.dvd_factorial q.den_pos hm
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.2 hq)
  have h : q * (m.factorial : ℚ) = ((a * c : ℕ) : ℚ) := by
    rw [hc]
    push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num, ha]
    push_cast
    ring
  rw [h, Nat.floor_natCast]

/-- Finitely many rational numbers `≥ 0` lie on a common grid with step `1 / m!`, for all large
`m`. -/
theorem eventually_grid_le {q : ℕ → ℚ} (hq : ∀ k, 0 ≤ q k) (n : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ k ≤ n,
      ((⌊q k * (m.factorial : ℚ)⌋₊ : ℕ) : ℚ) = q k * (m.factorial : ℚ) := by
  have h := (Filter.eventually_all_finset (l := (atTop : Filter ℕ)) (Finset.range (n + 1))
    (p := fun k m => ((⌊q k * (m.factorial : ℚ)⌋₊ : ℕ) : ℚ) = q k * (m.factorial : ℚ))).2
      fun k _ => eventually_grid (hq k)
  exact h.mono fun m hm k hk => hm k (Finset.mem_range.2 (Nat.lt_succ_of_le hk))

variable [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- The state at the rational time `q` of a path on the grid with step `1 / m!`. -/
def onGrid (m : ℕ) (y : ℕ → S) (q : ℚ) : S := y ⌊q * (m.factorial : ℚ)⌋₊

/-- **The chain at the rational times**: a law on the functions `ℚ → S` with the finite-dimensional
laws of the chain. It is a limit point of the laws of the chains on the grids with step `1 / m!`,
which exists because the space of functions is compact. The laws at finitely many times pass to
the limit because they belong to sets that are open and closed. -/
theorem exists_rat_law {p : S → ℝ} {P : ℝ → Matrix S S ℝ} (hP : IsTransition p P) :
    ∃ μ : Measure (ℚ → S), IsProbabilityMeasure μ ∧
      ∀ (n : ℕ) (q : ℕ → ℚ) (i : ℕ → S), 0 ≤ q 0 → Monotone q →
        μ {x | ∀ k ≤ n, x (q k) = i k} = ENNReal.ofReal
          (p (i 0) * ∏ k ∈ Finset.range n, P ((q (k + 1) : ℝ) - q k) (i k) (i (k + 1))) := by
  let _ : TopologicalSpace S := ⊥
  have : DiscreteTopology S := ⟨rfl⟩
  have hstep : ∀ m : ℕ, (0 : ℝ) ≤ 1 / (m.factorial : ℝ) := fun m => by positivity
  choose ν hν hlaw using fun m : ℕ => exists_chain hP.weight_nonneg hP.weight_sum
    (hP.nonneg _ (hstep m)) (hP.row _ (hstep m)) (hP.stationary _ (hstep m))
  have hmeas : ∀ m, Measurable (onGrid (S := S) m) := fun m =>
    Measurable.of_eval fun q => measurable_pi_apply (X := fun _ : ℕ => S) _
  let μs : ℕ → ProbabilityMeasure (ℚ → S) := fun m =>
    ⟨(ν m).map (onGrid m), (inferInstance : IsProbabilityMeasure _)⟩
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hlim : Tendsto μs U (𝓝 (U.map μs).lim) := (U.map μs).le_nhds_lim
  refine ⟨(U.map μs).lim, inferInstance, fun n q i hq0 hq => ?_⟩
  have hqk : ∀ k, 0 ≤ q k := fun k => hq0.trans (hq (Nat.zero_le k))
  have hclopen : IsClopen {x : ℚ → S | ∀ k ≤ n, x (q k) = i k} := by
    have hset : {x : ℚ → S | ∀ k ≤ n, x (q k) = i k} =
        ⋂ k ∈ Set.Iic n, (fun x : ℚ → S => x (q k)) ⁻¹' {i k} := by
      ext x; simp
    rw [hset]
    exact (Set.finite_Iic n).isClopen_biInter fun k _ =>
      (isClopen_discrete _).preimage (continuous_apply _)
  have h1 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hlim
    (E := {x : ℚ → S | ∀ k ≤ n, x (q k) = i k}) (by rw [hclopen.frontier_eq, measure_empty])
  refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  refine EventuallyEq.symm (hU ?_)
  filter_upwards [eventually_grid_le hqk n] with m hm
  have hfac : (0 : ℝ) < (m.factorial : ℝ) := by positivity
  change ((ν m).map (onGrid m)) _ = _
  rw [Measure.map_apply (hmeas m) hclopen.1.measurableSet]
  refine (hlaw m n (fun k => ⌊q k * (m.factorial : ℚ)⌋₊) i ?_).trans ?_
  · exact fun a b hab => Nat.floor_mono (mul_le_mul_of_nonneg_right (hq hab) (by positivity))
  · congr 2
    refine Finset.prod_congr rfl fun k hk => ?_
    have hkn := Finset.mem_range.1 hk
    rw [hP.pow (hstep m)]
    congr 2
    have h2 := hm (k + 1) hkn
    have h3 := hm k hkn.le
    rw [Nat.cast_sub (Nat.floor_mono (mul_le_mul_of_nonneg_right (hq k.le_succ)
      (by positivity)))]
    have h2' : ((⌊q (k + 1) * (m.factorial : ℚ)⌋₊ : ℕ) : ℝ) = q (k + 1) * (m.factorial : ℝ) := by
      exact_mod_cast h2
    have h3' : ((⌊q k * (m.factorial : ℚ)⌋₊ : ℕ) : ℝ) = q k * (m.factorial : ℝ) := by
      exact_mod_cast h3
    rw [h2', h3']
    field_simp

end Rational

/-! ## The value of a path immediately after a time -/

section Paths

/-- The total size of the changes of `x` along the grid with step `1 / m!` up to time `T`. -/
noncomputable def variation (x : ℚ → ℕ) (T m : ℕ) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (T * m.factorial),
    edist (x ((k : ℚ) / m.factorial)) (x (((k + 1 : ℕ) : ℚ) / m.factorial))

/-- If the changes along infinitely many of the grids are bounded by `M`, then so is the variation
over all rational times: finitely many rational times lie on a common grid. -/
theorem variation_le {x : ℚ → ℕ} {T : ℕ} {M : ℝ≥0∞}
    (h : ∃ᶠ m in atTop, variation x T m ≤ M) : eVariationOn x (Set.Icc 0 (T : ℚ)) ≤ M := by
  refine iSup_le ?_
  rintro ⟨n, u, hu, hus⟩
  obtain ⟨m, hm, hgrid⟩ :=
    (h.and_eventually (eventually_grid_le (fun k => (hus k).1) n)).exists
  have hfac : (0 : ℚ) < (m.factorial : ℚ) := by positivity
  let g : ℕ → ℕ := fun k => x ((k : ℚ) / m.factorial)
  let a : ℕ → ℕ := fun k => ⌊u k * (m.factorial : ℚ)⌋₊
  have hval : ∀ k ≤ n, g (a k) = x (u k) := by
    intro k hk
    dsimp only [g, a]
    rw [hgrid k hk, mul_div_cancel_right₀ _ hfac.ne']
  have ha : Monotone a := fun b c hbc =>
    Nat.floor_mono (mul_le_mul_of_nonneg_right (hu hbc) hfac.le)
  have haT : ∀ k, a k ∈ Set.Iic (T * m.factorial) := by
    intro k
    refine Nat.floor_le_of_le ?_
    push_cast
    exact mul_le_mul_of_nonneg_right (hus k).2 hfac.le
  calc ∑ k ∈ Finset.range n, edist (x (u (k + 1))) (x (u k))
      = ∑ k ∈ Finset.range n, edist (g (a (k + 1))) (g (a k)) :=
        Finset.sum_congr rfl fun k hk => by
          have hkn := Finset.mem_range.1 hk
          rw [hval _ hkn, hval _ hkn.le]
    _ ≤ eVariationOn g (Set.Iic (T * m.factorial)) := eVariationOn.sum_le ha haT
    _ = variation x T m := by
        have h1 := eVariationOn.image_range_of_monotone g monotone_id (T * m.factorial)
        rw [Set.image_id] at h1
        exact h1
    _ ≤ M := hm

variable {S : Type*}

/-- The path `x` on the rational times has the constant value `i` immediately after time `t`. -/
def RightLim (x : ℚ → S) (t : ℝ) (i : S) : Prop :=
  ∀ᶠ q in comap ((↑) : ℚ → ℝ) (𝓝[>] t), x q = i

/-- A path of locally finite variation with values in the natural numbers has a value immediately
after every time. -/
theorem exists_rightLim {x : ℚ → ℕ} (h : ∀ T : ℕ, eVariationOn x (Set.Icc 0 (T : ℚ)) ≠ ∞)
    {t : ℝ} (ht : 0 ≤ t) : ∃ i, RightLim x t i := by
  obtain ⟨T, hT⟩ := exists_nat_gt t
  have hf : BoundedVariationOn x (Set.Icc 0 (T : ℚ)) := h T
  let s : Set ℚ := {q | t < q ∧ q ≤ T}
  have hsT : s ⊆ Set.Icc 0 (T : ℚ) := fun q hq =>
    ⟨by exact_mod_cast ht.trans hq.1.le, hq.2⟩
  have hd := (hf.mono hsT).ofDual
  let L : Filter ℚᵒᵈ := comap (fun q => ((OrderDual.ofDual q : ℚ) : ℝ)) (𝓝[>] t)
  obtain ⟨l, hl⟩ := hd.exists_tendsto_left_of_filter L (fun y hy => by
      refine ⟨Set.Ioc t ((OrderDual.ofDual y : ℚ) : ℝ), Ioc_mem_nhdsGT hy.1, fun q hq => ?_⟩
      have h2 : OrderDual.ofDual q ≤ OrderDual.ofDual y := (Rat.cast_le (K := ℝ)).1 hq.2
      exact ⟨⟨hq.1, h2.trans hy.2⟩, h2⟩) (by
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hT
      exact ⟨OrderDual.toDual q, hq1, by exact_mod_cast hq2.le⟩)
  refine ⟨l, ?_⟩
  rw [nhds_discrete, tendsto_pure] at hl
  exact hl

/-- Rational times above `t` that tend to `t`. -/
noncomputable def approx (m : ℕ) (t : ℝ) : ℚ := ((⌊t * ((m : ℝ) + 1)⌋₊ : ℚ) + 1) / ((m : ℚ) + 1)

/-- The approximating times are not negative. -/
theorem approx_nonneg (m : ℕ) (t : ℝ) : 0 ≤ approx m t := by unfold approx; positivity

/-- The approximating times keep the order of the times. -/
theorem approx_mono (m : ℕ) {t r : ℝ} (h : t ≤ r) : approx m t ≤ approx m r := by
  have h1 : ⌊t * ((m : ℝ) + 1)⌋₊ ≤ ⌊r * ((m : ℝ) + 1)⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right h (by positivity))
  unfold approx
  gcongr

/-- The approximating times tend to `t` from above. -/
theorem tendsto_approx {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun m => (approx m t : ℝ)) atTop (𝓝[>] t) := by
  have hc : ∀ m : ℕ, (approx m t : ℝ) =
      ((⌊t * ((m : ℝ) + 1)⌋₊ : ℝ) + 1) / ((m : ℝ) + 1) := fun m => by
    unfold approx; push_cast; ring
  have hlow : ∀ m : ℕ, t < approx m t := by
    intro m
    rw [hc, lt_div_iff₀ (by positivity)]
    exact Nat.lt_floor_add_one _
  have hup : ∀ m : ℕ, (approx m t : ℝ) ≤ t + 1 / ((m : ℝ) + 1) := by
    intro m
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [hc, div_le_iff₀ hm, add_mul, one_div, inv_mul_cancel₀ hm.ne']
    have := Nat.floor_le (a := t * ((m : ℝ) + 1)) (by positivity)
    linarith
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hlow⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun m => (hlow m).le) hup
  simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- The value immediately after `t` is the value at all late approximating times. -/
theorem RightLim.approx {x : ℚ → S} {t : ℝ} {i : S} (h : RightLim x t i) (ht : 0 ≤ t) :
    ∀ᶠ m in atTop, x (approx m t) = i :=
  (tendsto_comap_iff.2 (tendsto_approx ht)).eventually h

/-- There is at most one value immediately after `t`. -/
theorem RightLim.unique {x : ℚ → S} {t : ℝ} {i j : S} (hi : RightLim x t i) (hj : RightLim x t j)
    (ht : 0 ≤ t) : i = j := by
  obtain ⟨m, h1, h2⟩ := ((hi.approx ht).and (hj.approx ht)).exists
  exact h1.symm.trans h2

/-- The value immediately after `t` is also the value immediately after every time `r > t` close
to `t`. -/
theorem RightLim.right {x : ℚ → S} {t : ℝ} {i : S} (h : RightLim x t i) :
    ∀ᶠ r in 𝓝[>] t, RightLim x r i := by
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (eventually_comap.1 h)
  filter_upwards [Ioo_mem_nhdsGT hu] with r hr
  refine eventually_comap.2 (mem_of_superset (Ioo_mem_nhdsGT hr.2) fun z hz => ?_)
  exact hsub ⟨hr.1.trans hz.1, hz.2⟩

end Paths

/-! ## The regular version -/

section Regular

variable {N : ℕ}

/-- Two rational times: the law of the pair of states. -/
theorem law_pair {p : Fin N → ℝ} {P : ℝ → Matrix (Fin N) (Fin N) ℝ} {μ : Measure (ℚ → Fin N)}
    (hμ : ∀ (n : ℕ) (q : ℕ → ℚ) (i : ℕ → Fin N), 0 ≤ q 0 → Monotone q →
        μ {x | ∀ k ≤ n, x (q k) = i k} = ENNReal.ofReal
          (p (i 0) * ∏ k ∈ Finset.range n, P ((q (k + 1) : ℝ) - q k) (i k) (i (k + 1))))
    {q r : ℚ} (hq : 0 ≤ q) (hqr : q ≤ r) (i j : Fin N) :
    μ {x | x q = i ∧ x r = j} = ENNReal.ofReal (p i * P ((r : ℝ) - q) i j) := by
  have h := hμ 1 (fun k => if k = 0 then q else r) (fun k => if k = 0 then i else j) (by simpa)
    (by
      refine monotone_nat_of_le_succ fun k => ?_
      rcases k with _ | k <;> simp [hqr])
  have hset : {x : ℚ → Fin N | x q = i ∧ x r = j} =
      {x | ∀ k ≤ 1, x (if k = 0 then q else r) = if k = 0 then i else j} := by
    ext x
    refine ⟨?_, fun hx => ⟨by simpa using hx 0 zero_le_one, by simpa using hx 1 le_rfl⟩⟩
    rintro ⟨h1, h2⟩ k hk
    split_ifs
    exacts [h1, h2]
  rw [hset, h]
  simp

/-- The mean size of the change between two rational times is at most proportional to the time
between them. -/
theorem lintegral_edist_le {p : Fin N → ℝ} {P : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hP : IsTransition p P) {B : ℝ} (hB : ∀ h, 0 ≤ h → ∀ i, 1 - B * h ≤ P h i i)
    {μ : Measure (ℚ → Fin N)} [IsProbabilityMeasure μ]
    (hμ : ∀ (n : ℕ) (q : ℕ → ℚ) (i : ℕ → Fin N), 0 ≤ q 0 → Monotone q →
        μ {x | ∀ k ≤ n, x (q k) = i k} = ENNReal.ofReal
          (p (i 0) * ∏ k ∈ Finset.range n, P ((q (k + 1) : ℝ) - q k) (i k) (i (k + 1))))
    {q r : ℚ} (hq : 0 ≤ q) (hqr : q ≤ r) :
    ∫⁻ x, edist (x q : ℕ) (x r : ℕ) ∂μ ≤ N * ENNReal.ofReal (B * ((r : ℝ) - q)) := by
  have hh : (0 : ℝ) ≤ (r : ℝ) - q := sub_nonneg.2 (Rat.cast_le.2 hqr)
  let E : Set (ℚ → Fin N) := {x | x q = x r}
  have hEU : E = ⋃ i, {x : ℚ → Fin N | x q = i ∧ x r = i} := by
    ext x
    simp [E, eq_comm]
  have hEi : ∀ i, MeasurableSet {x : ℚ → Fin N | x q = i ∧ x r = i} := fun i =>
    (measurableSet_coord q i).inter (measurableSet_coord r i)
  have hE : MeasurableSet E := by
    rw [hEU]
    exact MeasurableSet.iUnion hEi
  have hEμ : ENNReal.ofReal (1 - B * ((r : ℝ) - q)) ≤ μ E := by
    rw [hEU, measure_iUnion _ hEi, tsum_fintype,
      Finset.sum_congr rfl fun i _ => law_pair hμ hq hqr i i,
      ← ENNReal.ofReal_sum_of_nonneg fun i _ =>
        mul_nonneg (hP.weight_nonneg i) (hP.nonneg _ hh i i)]
    · refine ENNReal.ofReal_le_ofReal ?_
      calc 1 - B * ((r : ℝ) - q) = ∑ i, p i * (1 - B * ((r : ℝ) - q)) := by
            rw [← Finset.sum_mul, hP.weight_sum, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hB _ hh i) (hP.weight_nonneg i)
    · intro i j hij
      refine Set.disjoint_left.2 ?_
      rintro x ⟨h1, _⟩ ⟨h2, _⟩
      exact hij (h1.symm.trans h2)
  have hEc : μ Eᶜ ≤ ENNReal.ofReal (B * ((r : ℝ) - q)) := by
    rw [prob_compl_eq_one_sub hE, tsub_le_iff_right]
    calc (1 : ℝ≥0∞) = ENNReal.ofReal (B * ((r : ℝ) - q) + (1 - B * ((r : ℝ) - q))) := by
          rw [add_sub_cancel, ENNReal.ofReal_one]
      _ ≤ _ := ENNReal.ofReal_add_le.trans (add_le_add le_rfl hEμ)
  calc ∫⁻ x, edist (x q : ℕ) (x r : ℕ) ∂μ
      ≤ ∫⁻ x, Eᶜ.indicator (fun _ => (N : ℝ≥0∞)) x ∂μ := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x q = x r
        · rw [hx, edist_self]
          exact zero_le
        · rw [Set.indicator_of_mem (show x ∈ Eᶜ from hx), edist_dist, Nat.dist_eq]
          refine ENNReal.ofReal_le_of_le_toReal ?_
          rw [ENNReal.toReal_natCast, abs_le]
          have h1 : ((x q : ℕ) : ℝ) ≤ N := by exact_mod_cast (x q).2.le
          have h2 : ((x r : ℕ) : ℝ) ≤ N := by exact_mod_cast (x r).2.le
          have h3 : (0 : ℝ) ≤ ((x q : ℕ) : ℝ) := Nat.cast_nonneg _
          have h4 : (0 : ℝ) ≤ ((x r : ℕ) : ℝ) := Nat.cast_nonneg _
          constructor <;> linarith
    _ = N * μ Eᶜ := by rw [lintegral_indicator_const hE.compl]
    _ ≤ _ := by gcongr

/-- The size of the change between two rational times is measurable. -/
theorem measurable_edist_coord (q r : ℚ) :
    Measurable fun x : ℚ → Fin N => edist (x q : ℕ) (x r : ℕ) := by
  have h : ∀ s : ℚ, Measurable fun x : ℚ → Fin N => (x s : ℕ) := fun s =>
    (measurable_of_countable (Fin.val : Fin N → ℕ)).comp (measurable_pi_apply s)
  exact (h q).edist (h r)

/-- The total size of the changes along a grid is measurable. -/
theorem measurable_variation (T m : ℕ) :
    Measurable fun x : ℚ → Fin N => variation (fun q => (x q : ℕ)) T m := by
  unfold variation
  refine Finset.measurable_sum _ fun k _ => ?_
  exact measurable_edist_coord _ _

/-- The paths whose changes do not become more and more numerous on finer grids. -/
def Good (N : ℕ) : Set (ℚ → Fin N) :=
  {x | ∀ T : ℕ, liminf (fun m => variation (fun q => (x q : ℕ)) T m) atTop < ∞}

/-- The set of good paths is measurable. -/
theorem measurableSet_good : MeasurableSet (Good N) := by
  have h : Good N = ⋂ T : ℕ,
      {x | liminf (fun m => variation (fun q => (x q : ℕ)) T m) atTop < ∞} := by
    ext x; simp [Good]
  rw [h]
  exact MeasurableSet.iInter fun T =>
    measurableSet_lt (Measurable.liminf fun m => measurable_variation T m) measurable_const

/-- Almost every path is good, because the mean of the changes on every grid has the same bound. -/
theorem ae_good {p : Fin N → ℝ} {P : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hP : IsTransition p P) {μ : Measure (ℚ → Fin N)} [IsProbabilityMeasure μ]
    (hμ : ∀ (n : ℕ) (q : ℕ → ℚ) (i : ℕ → Fin N), 0 ≤ q 0 → Monotone q →
        μ {x | ∀ k ≤ n, x (q k) = i k} = ENNReal.ofReal
          (p (i 0) * ∏ k ∈ Finset.range n, P ((q (k + 1) : ℝ) - q k) (i k) (i (k + 1)))) :
    ∀ᵐ x ∂μ, x ∈ Good N := by
  obtain ⟨B, hB0, hB⟩ := hP.bound
  refine ae_all_iff.2 fun T => ?_
  refine ae_lt_top (Measurable.liminf fun m => measurable_variation T m) ?_
  have hm : ∀ m : ℕ, ∫⁻ x, variation (fun q => (x q : ℕ)) T m ∂μ ≤
      T * (N * ENNReal.ofReal B) := by
    intro m
    have hfac : (0 : ℝ) < (m.factorial : ℝ) := by positivity
    unfold variation
    rw [lintegral_finsetSum]
    · calc _ ≤ ∑ k ∈ Finset.range (T * m.factorial),
              (N : ℝ≥0∞) * ENNReal.ofReal (B * (1 / m.factorial)) := by
            refine Finset.sum_le_sum fun k _ => ?_
            refine (lintegral_edist_le hP hB hμ (by positivity) (by gcongr; simp)).trans
              (le_of_eq ?_)
            congr 3
            push_cast
            ring
        _ = _ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul]
            have h1 : ENNReal.ofReal B =
                m.factorial * ENNReal.ofReal (B * (1 / m.factorial)) := by
              rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              field_simp
            rw [h1]
            ring
    · intro k _
      exact measurable_edist_coord _ _
  refine ne_top_of_le_ne_top (b := T * (N * ENNReal.ofReal B)) (by finiteness) ?_
  refine (lintegral_liminf_le fun m => measurable_variation T m).trans ?_
  exact liminf_le_of_le (by isBoundedDefault) fun b hb => by
    obtain ⟨m, h⟩ := hb.exists
    exact h.trans (hm m)

/-- A good path has a value immediately after every time. -/
theorem exists_rightLim_of_good {x : ℚ → Fin N} (hx : x ∈ Good N) {t : ℝ} (ht : 0 ≤ t) :
    ∃ i, RightLim x t i := by
  obtain ⟨l, hl⟩ := exists_rightLim (x := fun q => (x q : ℕ)) (fun T => by
    obtain ⟨M, h1, h2⟩ := exists_between (hx T)
    refine ne_top_of_le_ne_top h2.ne (variation_le ?_)
    exact (frequently_lt_of_liminf_lt (by isBoundedDefault) h1).mono fun m hm => hm.le) ht
  obtain ⟨m, hm⟩ := (hl.approx ht).exists
  exact ⟨x (approx m t), hl.mono fun q hq => Fin.ext (hq.trans hm.symm)⟩

open Classical in
/-- The regular version of a path: at time `t` its value is the value of `x` immediately after
`t`, and paths that are not good are replaced by a constant path. -/
noncomputable def regular (i0 : Fin N) (t : ℝ) (x : ℚ → Fin N) : Fin N :=
  if h : x ∈ Good N ∧ 0 ≤ t then (exists_rightLim_of_good h.1 h.2).choose else i0

/-- On a good path the regular version is the value immediately after `t`. -/
theorem regular_spec (i0 : Fin N) {t : ℝ} (ht : 0 ≤ t) {x : ℚ → Fin N} (hx : x ∈ Good N) :
    RightLim x t (regular i0 t x) := by
  unfold regular
  rw [dite_eq_left ⟨hx, ht⟩]
  exact (exists_rightLim_of_good hx ht).choose_spec

/-- Outside of the good paths the regular version is constant. -/
theorem regular_of_notMem (i0 : Fin N) (t : ℝ) {x : ℚ → Fin N} (hx : x ∉ Good N) :
    regular i0 t x = i0 := by
  unfold regular
  exact dite_eq_right fun h => hx h.1

/-- On a good path the regular version is the limit along the approximating times. -/
theorem regular_eq_iff (i0 : Fin N) {t : ℝ} (ht : 0 ≤ t) {x : ℚ → Fin N} (hx : x ∈ Good N)
    (i : Fin N) : regular i0 t x = i ↔ ∀ᶠ m in atTop, x (approx m t) = i := by
  have h := (regular_spec i0 ht hx).approx ht
  refine ⟨fun hi => hi ▸ h, fun hi => ?_⟩
  obtain ⟨m, h1, h2⟩ := (h.and hi).exists
  exact h1.symm.trans h2

/-- The state of the regular version at each time is measurable. -/
theorem measurableSet_regular (i0 : Fin N) {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    MeasurableSet {x | regular i0 t x = i} := by
  have hset : {x | regular i0 t x = i} =
      (Good N ∩ ⋃ a : ℕ, ⋂ m ∈ Set.Ici a, {x | x (approx m t) = i}) ∪
        ((Good N)ᶜ ∩ {_x | i0 = i}) := by
    ext x
    by_cases hx : x ∈ Good N
    · simp [hx, regular_eq_iff i0 ht hx, eventually_atTop]
    · simp [hx, regular_of_notMem i0 t hx]
  rw [hset]
  refine (measurableSet_good.inter (MeasurableSet.iUnion fun a => ?_)).union
    (measurableSet_good.compl.inter (MeasurableSet.const _))
  exact MeasurableSet.biInter (Set.to_countable _) fun m _ => measurableSet_coord _ i

/-- **A stationary chain in continuous time on a finite set** has a version with right-continuous
paths. -/
theorem exists_regular {p : Fin N → ℝ} {P : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hP : IsTransition p P) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Pr : Measure Ω) (ξ : ℝ → Ω → Fin N),
      (∀ t, 0 ≤ t → ∀ i, MeasurableSet {ω | ξ t ω = i}) ∧
      (∀ ω t, 0 ≤ t → ∀ᶠ r in 𝓝[>] t, ξ r ω = ξ t ω) ∧
      ∀ (n : ℕ) (t : ℕ → ℝ) (i : ℕ → Fin N), 0 ≤ t 0 → Monotone t →
        Pr {ω | ∀ k ≤ n, ξ (t k) ω = i k} = ENNReal.ofReal
          (p (i 0) * ∏ k ∈ Finset.range n, P (t (k + 1) - t k) (i k) (i (k + 1))) := by
  obtain ⟨μ, hprob, hμ⟩ := exists_rat_law hP
  have hN : Nonempty (Fin N) := by
    by_contra hN
    have := not_nonempty_iff.1 hN
    simpa using hP.weight_sum
  let i0 : Fin N := hN.some
  refine ⟨ℚ → Fin N, inferInstance, μ, regular i0, fun t ht i => measurableSet_regular i0 ht i,
    fun x t ht => ?_, fun n t i ht0 ht => ?_⟩
  · by_cases hx : x ∈ Good N
    · filter_upwards [(regular_spec i0 ht hx).right, self_mem_nhdsWithin] with r hr htr
      have hr0 : 0 ≤ r := ht.trans (le_of_lt htr)
      exact (regular_spec i0 hr0 hx).unique hr hr0
    · exact Eventually.of_forall fun r => by
        rw [regular_of_notMem i0 r hx, regular_of_notMem i0 t hx]
  · have htk : ∀ k, 0 ≤ t k := fun k => ht0.trans (ht (Nat.zero_le k))
    have hfin : ∀ (s : ℕ → ℝ) (g : ℝ → (ℚ → Fin N) → Fin N),
        (∀ k, MeasurableSet {x | g (s k) x = i k}) →
        MeasurableSet {x | ∀ k ≤ n, g (s k) x = i k} := by
      intro s g hg
      have hset : {x | ∀ k ≤ n, g (s k) x = i k} = ⋂ k ∈ Set.Iic n, {x | g (s k) x = i k} := by
        ext x; simp
      rw [hset]
      exact MeasurableSet.biInter (Set.to_countable _) fun k _ => hg k
    have h1 : Tendsto (fun m : ℕ => μ {x | ∀ k ≤ n, x (approx m (t k)) = i k}) atTop
        (𝓝 (μ {x | ∀ k ≤ n, regular i0 (t k) x = i k})) := by
      refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
        (hfin t (regular i0) fun k => measurableSet_regular i0 (htk k) (i k))
        (fun m => hfin t (fun r x => x (approx m r)) fun k => measurableSet_coord _ _) ?_
      filter_upwards [ae_good hP hμ] with x hx
      have h2 : ∀ᶠ m in atTop, ∀ k ∈ Finset.range (n + 1),
          x (approx m (t k)) = regular i0 (t k) x :=
        (Filter.eventually_all_finset _).2 fun k _ => (regular_spec i0 (htk k) hx).approx (htk k)
      filter_upwards [h2] with m hm
      refine forall₂_congr fun k hk => ?_
      rw [hm k (Finset.mem_range.2 (Nat.lt_succ_of_le hk))]
    refine tendsto_nhds_unique h1 ?_
    have h3 : ∀ m : ℕ, μ {x | ∀ k ≤ n, x (approx m (t k)) = i k} = ENNReal.ofReal
        (p (i 0) * ∏ k ∈ Finset.range n,
          P ((approx m (t (k + 1)) : ℝ) - approx m (t k)) (i k) (i (k + 1))) := fun m =>
      hμ n (fun k => approx m (t k)) i (approx_nonneg m _) fun a b hab => approx_mono m (ht hab)
    simp only [h3]
    refine ENNReal.tendsto_ofReal (tendsto_const_nhds.mul (tendsto_finsetProd _ fun k _ => ?_))
    have h4 : ∀ k, Tendsto (fun m => (approx m (t k) : ℝ)) atTop (𝓝 (t k)) := fun k =>
      (tendsto_nhdsWithin_iff.1 (tendsto_approx (htk k))).1
    have h5 := (hP.continuous.tendsto (t (k + 1) - t k)).comp ((h4 (k + 1)).sub (h4 k))
    exact ((continuous_id.matrix_elem (i k) (i (k + 1))).tendsto _).comp h5

end Regular

/-! ## The matrices of the chain -/

section Transport

variable {S S' : Type*} [Fintype S] [DecidableEq S] [Fintype S'] [DecidableEq S']

/-- Other names for the states. -/
theorem IsTransition.rename {p : S → ℝ} {P : ℝ → Matrix S S ℝ} (hP : IsTransition p P)
    (e : S' ≃ S) : IsTransition (fun i => p (e i)) fun h => (P h).submatrix e e where
  weight_nonneg := fun i => hP.weight_nonneg _
  weight_sum := (e.sum_comp p).trans hP.weight_sum
  zero := by rw [hP.zero, submatrix_one_equiv]
  add := fun s t hs ht => by rw [hP.add s t hs ht, submatrix_mul_equiv]
  nonneg := fun h hh i j => hP.nonneg h hh _ _
  row := fun h hh i => (e.sum_comp fun j => P h (e i) j).trans (hP.row h hh _)
  stationary := fun h hh => by
    funext j
    exact (e.sum_comp fun i => p i * P h i (e j)).trans (congrFun (hP.stationary h hh) (e j))
  continuous := hP.continuous.matrix_submatrix e e
  bound := hP.bound.imp fun B hB => ⟨hB.1, fun h hh i => hB.2 h hh _⟩

/-- A function with value `1` and a derivative at `0`, nonnegative on `[0, ∞)`, lies above a line
through `1`. -/
theorem exists_line {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' 0) (h0 : f 0 = 1)
    (hnn : ∀ h, 0 ≤ h → 0 ≤ f h) : ∃ B : ℝ, 0 ≤ B ∧ ∀ h, 0 ≤ h → 1 - B * h ≤ f h := by
  obtain ⟨C, hC, hb⟩ := hf.isBigO_sub.exists_pos
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hb.bound
  refine ⟨C + 1 / δ, by positivity, fun h hh => ?_⟩
  rcases lt_or_ge h δ with hlt | hge
  · have h1 := hball (y := h) (by rwa [Real.dist_eq, sub_zero, abs_of_nonneg hh])
    rw [h0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hh] at h1
    have h2 := (abs_le.1 h1).1
    have h3 : 0 ≤ 1 / δ * h := by positivity
    linarith
  · have h1 : 1 ≤ 1 / δ * h := by
      rw [one_div, inv_mul_eq_div, one_le_div hδ]
      exact hge
    have h2 : 0 ≤ C * h := by positivity
    have h3 := hnn h hh
    linarith

open scoped Matrix.Norms.Operator in
/-- The entries of `e^{h A}` have a derivative in `h`. -/
theorem hasDerivAt_exp_entry (A : Matrix S S ℝ) (t : ℝ) (i j : S) :
    HasDerivAt (fun h : ℝ => NormedSpace.exp (h • A) i j) ((NormedSpace.exp (t • A) * A) i j) t :=
  hasDerivAt_pi.1 (hasDerivAt_pi.1 (hasDerivAt_exp_smul_const (𝕂 := ℝ) A t) i) j

end Transport

section Generator

variable {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C]

/-- The matrices `e^{h Q}` and the weights `π` belong to a stationary chain in continuous time. -/
theorem isTransition (X : ReversibleCTMC O C) : IsTransition X.pi X.P := by
  have hzero : X.P 0 = 1 := by rw [ReversibleCTMC.P, zero_smul, NormedSpace.exp_zero]
  have hnn : ∀ h, 0 ≤ h → ∀ i j, 0 ≤ X.P h i j := by
    intro h hh i j
    rcases hh.eq_or_lt with rfl | hh
    · rw [hzero, one_apply]
      split_ifs <;> norm_num
    · exact (X.thm_2_3_1_irreducible_proof h hh i j).le
  have hrow : ∀ h i, ∑ j, X.P h i j = 1 := by
    intro h i
    have h1 := congrFun (exp_fixes (h • X.Q) (fun _ => 1) (by
      funext k
      rw [smul_mulVec, Pi.smul_apply]
      simp [mulVec, dotProduct, X.rowSum_zero])) i
    exact (Finset.sum_congr rfl fun j _ => (mul_one _).symm).trans h1
  have hder : ∀ i j, HasDerivAt (fun h => X.P h i j) ((X.P 0 * X.Q) i j) 0 := fun i j =>
    hasDerivAt_exp_entry X.Q 0 i j
  refine ⟨fun i => (X.pi_pos i).le, X.pi_sum_one, hzero, fun s t _ _ => ?_, hnn,
    fun h _ => hrow h, fun h _ => ?_, ?_, ?_⟩
  · rw [ReversibleCTMC.P, ReversibleCTMC.P, ReversibleCTMC.P, add_smul]
    exact Matrix.exp_add_of_commute _ _
      (((Commute.refl X.Q).smul_left s).smul_right t)
  · funext j
    change ∑ i, X.pi i * X.P h i j = X.pi j
    rw [Finset.sum_congr rfl fun i _ => X.P_balance h i j, ← Finset.mul_sum, hrow, mul_one]
  · exact continuous_matrix fun i j => continuous_iff_continuousAt.2 fun t =>
      (hasDerivAt_exp_entry X.Q t i j).continuousAt
  · choose B hB0 hB using fun i => exists_line (hder i i)
      (by rw [hzero, one_apply_eq]) fun h hh => hnn h hh i i
    refine ⟨∑ i, B i, Finset.sum_nonneg fun i _ => hB0 i, fun h hh i => ?_⟩
    refine le_trans ?_ (hB i h hh)
    have h1 : B i ≤ ∑ k, B k := Finset.single_le_sum (fun k _ => hB0 k) (Finset.mem_univ i)
    have h2 := mul_le_mul_of_nonneg_right h1 hh
    linarith

end Generator

end ChainExists

namespace ReversibleCTMC

variable {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C]
variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Section 2.1**, the model exists: every chain has a stationary version with right-continuous
paths, so the statements about `IsStationaryChain` below are about something. -/
theorem sec_2_1_exists_proof (X : ReversibleCTMC O C) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Pr : Measure Ω) (ξ : ℝ → Ω → O ⊕ C),
      X.IsStationaryChain Pr ξ := by
  let e : Fin (Fintype.card (O ⊕ C)) ≃ O ⊕ C := (Fintype.equivFin (O ⊕ C)).symm
  obtain ⟨Ω, mΩ, Pr, ξ, hmeas, hright, hlaw⟩ :=
    ChainExists.exists_regular ((ChainExists.isTransition X).rename e)
  refine ⟨Ω, mΩ, Pr, fun t ω => e (ξ t ω), fun t ht i => ?_, fun ω t ht => ?_,
    fun n t i ht0 ht => ?_⟩
  · have h1 := hmeas t ht (e.symm i)
    simpa only [Equiv.eq_symm_apply] using h1
  · exact (hright ω t ht).mono fun r hr => congrArg e hr
  · have h1 := hlaw n t (fun k => e.symm (i k)) ht0 ht
    simpa only [Equiv.eq_symm_apply, submatrix_apply, Equiv.apply_symm_apply] using h1

end ReversibleCTMC

end GatingSDP
