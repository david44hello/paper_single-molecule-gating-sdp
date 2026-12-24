-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Proofs.Cylinders
public import GatingSDP.Proofs.GridLimit
public import GatingSDP.Proofs.Flux
public import GatingSDP.Proofs.Dwell
public import GatingSDP.Proofs.Laplace
public import GatingSDP.Proofs.Transition

/-!
# Dwell laws as limits of probabilities of the chain
-/

@[expose] public section

namespace GatingSDP

open Matrix MeasureTheory ProbabilityTheory Asymptotics Filter Topology

universe u

namespace ReversibleCTMC

variable {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C]
variable {Ω : Type*} [MeasurableSpace Ω]

namespace DwellLaw

/-! ### Matrices: blocks, rates and the change to the symmetric form -/

section Matrices

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]

/-- In a Banach algebra the curve `exp (h A)` has the derivative `A` at `h = 0`. -/
private theorem hasDerivAt_exp_curve {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]
    [CompleteSpace E] (A : E) : HasDerivAt (fun h : ℝ => NormedSpace.exp (h • A)) A 0 := by
  simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) A 0

open scoped Matrix.Norms.Operator in
/-- Every entry of `exp (h Q)` has at `h = 0` the derivative given by the entry of `Q`. -/
private theorem hasDerivAt_exp_entry (Q : Matrix m m ℝ) (i j : m) :
    HasDerivAt (fun h : ℝ => NormedSpace.exp (h • Q) i j) (Q i j) 0 := by
  exact (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_exp_curve Q)

/-- Off the diagonal, `exp (h Q)` divided by `h` tends to `Q`. -/
private theorem tendsto_rate (Q : Matrix m m ℝ) {i j : m} (hij : i ≠ j) :
    Tendsto (fun h : ℝ => h⁻¹ * NormedSpace.exp (h • Q) i j) (𝓝[>] 0) (𝓝 (Q i j)) := by
  simpa [hij] using (hasDerivAt_exp_entry Q i j).tendsto_slope_zero_right

open scoped Matrix.Norms.Operator in
/-- A change of the names of the states commutes with the exponential. -/
private theorem exp_reindex [DecidableEq n] (e : m ≃ n) (A : Matrix m m ℝ) :
    NormedSpace.exp (Matrix.reindex e e A) = Matrix.reindex e e (NormedSpace.exp A) := by
  let _ : NormedAlgebra ℚ (Matrix m m ℝ) := NormedAlgebra.restrictScalars ℚ ℝ _
  let _ : NormedAlgebra ℚ (Matrix n n ℝ) := NormedAlgebra.restrictScalars ℚ ℝ _
  exact (NormedSpace.map_exp (Matrix.reindexRingEquiv ℝ e)
    (continuous_id.matrix_reindex e e) A).symm

omit [DecidableEq m] [Fintype n] in
/-- If `B = diag(d) A diag(e)⁻¹`, then a row vector scaled by `d` and multiplied by `A` is the same
row vector multiplied by `B` and scaled by `e`. -/
private theorem scale_vecMul (d : m → ℝ) (e : n → ℝ) (he : ∀ j, e j ≠ 0) (A B : Matrix m n ℝ)
    (hB : ∀ i j, B i j = d i * A i j / e j) (x : m → ℝ) :
    (x * d) ᵥ* A = (x ᵥ* B) * e := by
  ext j
  simp only [vecMul, dotProduct, Pi.mul_apply, Finset.sum_mul, hB]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hj := he j
  field_simp

/-- The change to the symmetric form commutes with the exponential. -/
private theorem scale_exp (d : m → ℝ) (hd : ∀ i, d i ≠ 0) (A B : Matrix m m ℝ)
    (hB : ∀ i j, B i j = d i * A i j / d j) (t : ℝ) (i j : m) :
    NormedSpace.exp (t • B) i j = d i * NormedSpace.exp (t • A) i j / d j := by
  have hi : (diagonal d)⁻¹ = diagonal (fun k => (d k)⁻¹) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [diagonal_mul_diagonal]
    simp only [inv_mul_cancel₀ (hd _), diagonal_one]
  have hu : IsUnit (diagonal d) := (Matrix.isUnit_iff_isUnit_det _).mpr <|
    isUnit_iff_ne_zero.mpr <| by
      rw [det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun i _ => hd i
  have hs : B = diagonal d * A * (diagonal d)⁻¹ := by
    ext a b
    rw [hi, mul_diagonal, diagonal_mul, hB, div_eq_mul_inv]
  rw [hs, ← Matrix.smul_mul, ← Matrix.mul_smul, Matrix.exp_conj _ _ hu, hi, mul_diagonal,
    diagonal_mul, div_eq_mul_inv]

omit [DecidableEq m] [Fintype n] in
/-- The product of a row vector and a matrix is continuous in both. -/
private theorem tendsto_vecMul {ι : Type*} {l : Filter ι} {x : ι → m → ℝ} {x₀ : m → ℝ}
    {A : ι → Matrix m n ℝ} {A₀ : Matrix m n ℝ} (hx : Tendsto x l (𝓝 x₀))
    (hA : Tendsto A l (𝓝 A₀)) : Tendsto (fun i => x i ᵥ* A i) l (𝓝 (x₀ ᵥ* A₀)) :=
  ((continuous_fst.matrix_vecMul continuous_snd).tendsto (x₀, A₀)).comp (hx.prodMk_nhds hA)

omit [DecidableEq m] in
/-- The sum of the entries of a vector is continuous. -/
private theorem tendsto_sum {ι : Type*} {l : Filter ι} {x : ι → m → ℝ} {x₀ : m → ℝ}
    (hx : Tendsto x l (𝓝 x₀)) : Tendsto (fun i => x i ⬝ᵥ 1) l (𝓝 (x₀ ⬝ᵥ 1)) :=
  ((continuous_id.dotProduct continuous_const).tendsto x₀).comp hx

end Matrices

section Law

variable {X : ReversibleCTMC O C} {Pr : Measure Ω} {ξ : ℝ → Ω → O ⊕ C}

omit [DecidableEq O] [DecidableEq C] in
/-- A row vector with two parts times a matrix with four blocks. -/
private theorem elim_vecMul (A : Matrix (O ⊕ C) (O ⊕ C) ℝ) (x : O → ℝ) (y : C → ℝ) :
    Sum.elim x y ᵥ* A = Sum.elim (x ᵥ* A.toBlocks₁₁ + y ᵥ* A.toBlocks₂₁)
      (x ᵥ* A.toBlocks₁₂ + y ᵥ* A.toBlocks₂₂) := by
  conv_lhs => rw [← fromBlocks_toBlocks A]
  rw [vecMul_fromBlocks]
  rfl

/-- Transition probabilities are not negative. -/
private theorem P_nonneg (X : ReversibleCTMC O C) {h : ℝ} (hh : 0 ≤ h) (i j : O ⊕ C) :
    0 ≤ X.P h i j := by
  rcases hh.eq_or_lt with rfl | hh
  · simp only [P, zero_smul, NormedSpace.exp_zero, one_apply]
    split <;> simp
  · exact (X.thm_2_3_1_irreducible_proof h hh i j).le

/-! ### The law of a path up to a time together with the state at this time -/

/-- The event `E` is determined by the path up to time `a`, in the following sense: for all later
times and states, `E` together with these states has the probability `v (i₀) ∏ P(t_{k+1} − t_k)`.
So `v i` is the probability of `E` with the state `i` at time `a`, and from time `a` on the chain
runs independently of `E`, given the state at time `a`. -/
private structure HasLaw (X : ReversibleCTMC O C) (Pr : Measure Ω) (ξ : ℝ → Ω → O ⊕ C) (a : ℝ)
    (E : Set Ω) (v : O ⊕ C → ℝ) : Prop where
  nonneg : 0 ≤ a
  meas : MeasurableSet E
  law : ∀ (n : ℕ) (t : ℕ → ℝ) (i : ℕ → O ⊕ C), t 0 = a → Monotone t →
    Pr.real (E ∩ {ω | ∀ k ≤ n, ξ (t k) ω = i k}) =
      v (i 0) * ∏ k ∈ Finset.range n, X.P (t (k + 1) - t k) (i k) (i (k + 1))

/-- A record of states at finitely many times is an event. -/
private theorem meas_record (hξ : X.IsStationaryChain Pr ξ) (n : ℕ) (t : ℕ → ℝ) (i : ℕ → O ⊕ C)
    (h0 : 0 ≤ t 0) (hm : Monotone t) : MeasurableSet {ω | ∀ k ≤ n, ξ (t k) ω = i k} := by
  have hset : {ω | ∀ k ≤ n, ξ (t k) ω = i k} =
      ⋂ k ∈ Finset.range (n + 1), {ω | ξ (t k) ω = i k} := by
    ext ω
    simp
  rw [hset]
  exact Finset.measurableSet_biInter _ fun k _ => hξ.measurable _ (h0.trans (hm k.zero_le)) _

/-- The condition that the state at one time lies in a given set is an event. -/
private theorem meas_mem (hξ : X.IsStationaryChain Pr ξ) {a : ℝ} (ha : 0 ≤ a) (A : Set (O ⊕ C)) :
    MeasurableSet {ω | ξ a ω ∈ A} := by
  have hset : {ω | ξ a ω ∈ A} = ⋃ i ∈ A, {ω | ξ a ω = i} := by
    ext ω
    simp
  rw [hset]
  exact MeasurableSet.biUnion A.to_countable fun i _ => hξ.measurable a ha i

/-- The law of the process is a probability measure. -/
private theorem isProb (hξ : X.IsStationaryChain Pr ξ) : IsProbabilityMeasure Pr := by
  constructor
  have hU : (Set.univ : Set Ω) = ⋃ i, {ω | ξ 0 ω = i} := by
    ext ω
    simp
  have h1 : ∀ i, Pr {ω | ξ 0 ω = i} = ENNReal.ofReal (X.pi i) := fun i => by
    simpa using hξ.law 0 (fun _ => 0) (fun _ => i) le_rfl monotone_const
  rw [hU, measure_iUnion (f := fun i => {ω | ξ 0 ω = i})
    (fun i j hij => Set.disjoint_left.2 fun ω (h : ξ 0 ω = i) h' => hij (h.symm.trans h'))
    (fun i => hξ.measurable 0 le_rfl i), tsum_fintype]
  simp_rw [h1]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => (X.pi_pos i).le, X.pi_sum_one, ENNReal.ofReal_one]

/-- The start: without any condition the state at time `s` has the stationary law. -/
private theorem hasLaw_univ (hξ : X.IsStationaryChain Pr ξ) {s : ℝ} (hs : 0 ≤ s) :
    HasLaw X Pr ξ s Set.univ
      (Sum.elim (fun o => X.pi (Sum.inl o)) fun c => X.pi (Sum.inr c)) where
  nonneg := hs
  meas := .univ
  law n t i h0 hm := by
    have hp : 0 ≤ X.pi (i 0) *
        ∏ k ∈ Finset.range n, X.P (t (k + 1) - t k) (i k) (i (k + 1)) :=
      mul_nonneg (X.pi_pos _).le
        (Finset.prod_nonneg fun k _ => P_nonneg X (sub_nonneg.2 (hm k.le_succ)) _ _)
    have hv : (Sum.elim (fun o => X.pi (Sum.inl o)) fun c => X.pi (Sum.inr c)) (i 0) =
        X.pi (i 0) := by
      cases i 0 <;> rfl
    rw [Set.univ_inter, measureReal_def, hξ.law n t i (h0 ▸ hs) hm, ENNReal.toReal_ofReal hp, hv]

/-- A condition on the state at the present time cuts the vector. -/
private theorem HasLaw.point (hξ : X.IsStationaryChain Pr ξ) {a : ℝ} {E : Set Ω}
    {v : O ⊕ C → ℝ} (hE : HasLaw X Pr ξ a E v) (A : Set (O ⊕ C)) :
    HasLaw X Pr ξ a (E ∩ {ω | ξ a ω ∈ A}) (A.indicator v) where
  nonneg := hE.nonneg
  meas := hE.meas.inter (meas_mem hξ hE.nonneg A)
  law n t i h0 hm := by
    by_cases hi : i 0 ∈ A
    · rw [Set.indicator_of_mem hi, ← hE.law n t i h0 hm]
      congr 1
      ext ω
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨⟨h1, ?_⟩, h2⟩
        have h3 : ξ (t 0) ω = i 0 := h2 0 n.zero_le
        rw [h0] at h3
        change ξ a ω ∈ A
        rwa [h3]
    · have hset : E ∩ {ω | ξ a ω ∈ A} ∩ {ω | ∀ k ≤ n, ξ (t k) ω = i k} = ∅ := by
        refine Set.eq_empty_of_forall_notMem ?_
        rintro ω ⟨⟨-, h1⟩, h2⟩
        have h3 : ξ (t 0) ω = i 0 := h2 0 n.zero_le
        rw [h0] at h3
        have h4 : ξ a ω ∈ A := h1
        exact hi (h3 ▸ h4)
      rw [Set.indicator_of_notMem hi, zero_mul, hset, measureReal_empty]

/-- Without a condition between the times `a` and `b` the vector is multiplied by `P(b − a)`. -/
private theorem HasLaw.gap (hξ : X.IsStationaryChain Pr ξ) {a b : ℝ} {E : Set Ω}
    {v : O ⊕ C → ℝ} (hE : HasLaw X Pr ξ a E v) (hab : a ≤ b) :
    HasLaw X Pr ξ b E (v ᵥ* X.P (b - a)) where
  nonneg := hE.nonneg.trans hab
  meas := hE.meas
  law n t i h0 hm := by
    have := isProb hξ
    let t' : ℕ → ℝ := fun k => Nat.casesOn k a t
    let i' : O ⊕ C → ℕ → O ⊕ C := fun j k => Nat.casesOn k j i
    have ht' : Monotone t' := monotone_nat_of_le_succ fun k => by
      cases k with
      | zero => exact hab.trans_eq h0.symm
      | succ k => exact hm k.le_succ
    have hset : E ∩ {ω | ∀ k ≤ n, ξ (t k) ω = i k} =
        ⋃ j, E ∩ {ω | ∀ k ≤ n + 1, ξ (t' k) ω = i' j k} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨ξ a ω, h1, fun k hk => ?_⟩
        cases k with
        | zero => rfl
        | succ k => exact h2 k (Nat.le_of_succ_le_succ hk)
      · rintro ⟨j, h1, h2⟩
        exact ⟨h1, fun k hk => h2 (k + 1) (Nat.succ_le_succ hk)⟩
    have hdisj : Pairwise (Function.onFun Disjoint
        fun j => E ∩ {ω | ∀ k ≤ n + 1, ξ (t' k) ω = i' j k}) := by
      intro j j' hj
      refine Set.disjoint_left.2 ?_
      rintro ω ⟨-, h1⟩ ⟨-, h2⟩
      have h3 : ξ a ω = j := h1 0 (Nat.zero_le _)
      have h4 : ξ a ω = j' := h2 0 (Nat.zero_le _)
      exact hj (h3.symm.trans h4)
    rw [hset, measureReal_iUnion_fintype hdisj
      fun j => hE.meas.inter (meas_record hξ _ _ _ hE.nonneg ht')]
    simp only [vecMul, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hE.law (n + 1) t' (i' j) rfl ht', Finset.prod_range_succ']
    change v j * ((∏ k ∈ Finset.range n, X.P (t (k + 1) - t k) (i k) (i (k + 1))) *
      X.P (t 0 - a) j (i 0)) = _
    rw [h0]
    ring

/-- The probability of the event is the sum of the entries of its vector. -/
private theorem HasLaw.total (hξ : X.IsStationaryChain Pr ξ) {a : ℝ} {E : Set Ω}
    {v : O ⊕ C → ℝ} (hE : HasLaw X Pr ξ a E v) : Pr.real E = ∑ i, v i := by
  have := isProb hξ
  have hset : E = ⋃ j, E ∩ {ω | ∀ k ≤ 0, ξ a ω = j} := by
    ext ω
    simp
  have hdisj : Pairwise (Function.onFun Disjoint
      fun j => E ∩ {ω | ∀ k ≤ 0, ξ a ω = j}) := by
    intro j j' hj
    refine Set.disjoint_left.2 ?_
    rintro ω ⟨-, h1⟩ ⟨-, h2⟩
    exact hj ((h1 0 le_rfl).symm.trans (h2 0 le_rfl))
  have hrec : ∀ j, MeasurableSet {ω | ∀ k ≤ 0, ξ a ω = j} := fun j =>
    meas_record hξ 0 (fun _ => a) (fun _ => j) hE.nonneg monotone_const
  conv_lhs => rw [hset]
  rw [measureReal_iUnion_fintype hdisj fun j => hE.meas.inter (hrec j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simpa using hE.law 0 (fun _ => a) (fun _ => j) rfl monotone_const

/-- For events that decrease to their intersection the vectors converge. -/
private theorem HasLaw.iInter (hξ : X.IsStationaryChain Pr ξ) {a : ℝ} {E : ℕ → Set Ω}
    {v : ℕ → O ⊕ C → ℝ} {w : O ⊕ C → ℝ} (hE : ∀ n, HasLaw X Pr ξ a (E n) (v n))
    (hanti : Antitone E) (hv : Tendsto v atTop (𝓝 w)) : HasLaw X Pr ξ a (⋂ n, E n) w where
  nonneg := (hE 0).nonneg
  meas := .iInter fun n => (hE n).meas
  law n t i h0 hm := by
    have := isProb hξ
    have hF := meas_record hξ n t i (h0 ▸ (hE 0).nonneg) hm
    have h1 : Tendsto (fun m => Pr.real (E m ∩ {ω | ∀ k ≤ n, ξ (t k) ω = i k})) atTop
        (𝓝 (Pr.real ((⋂ m, E m) ∩ {ω | ∀ k ≤ n, ξ (t k) ω = i k}))) := by
      rw [Set.iInter_inter]
      exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
        (tendsto_measure_iInter_atTop
          (fun m => ((hE m).meas.inter hF).nullMeasurableSet)
          (fun p q hpq => Set.inter_subset_inter_left _ (hanti hpq)) ⟨0, measure_ne_top _ _⟩)
    have h2 : Tendsto (fun m => Pr.real (E m ∩ {ω | ∀ k ≤ n, ξ (t k) ω = i k})) atTop
        (𝓝 (w (i 0) * ∏ k ∈ Finset.range n, X.P (t (k + 1) - t k) (i k) (i (k + 1)))) := by
      simp_rw [fun m => (hE m).law n t i h0 hm]
      exact (tendsto_pi_nhds.1 hv (i 0)).mul_const _
    exact tendsto_nhds_unique h1 h2

/-! ### Windows on which the state stays in a set -/

/-- The vector after `m` steps with the matrix `M`, if the state is in `A` at the start and after
every step. -/
private noncomputable def stay (A : Set (O ⊕ C)) (M : Matrix (O ⊕ C) (O ⊕ C) ℝ)
    (v : O ⊕ C → ℝ) : ℕ → O ⊕ C → ℝ
  | 0 => A.indicator v
  | m + 1 => A.indicator (stay A M v m ᵥ* M)

/-- The state is in `A` at the times `a, a + d, …, a + m d`. -/
private theorem HasLaw.grid (hξ : X.IsStationaryChain Pr ξ) {a : ℝ} {E : Set Ω}
    {v : O ⊕ C → ℝ} (hE : HasLaw X Pr ξ a E v) (A : Set (O ⊕ C)) {d : ℝ} (hd : 0 ≤ d) (m : ℕ) :
    HasLaw X Pr ξ (a + m * d) (E ∩ {ω | ∀ k : ℕ, k ≤ m → ξ (a + k * d) ω ∈ A})
      (stay A (X.P d) v m) := by
  induction m with
  | zero => simpa [stay] using hE.point hξ A
  | succ m ih =>
    have hle : a + m * d ≤ a + (m + 1 : ℕ) * d := by
      push_cast
      nlinarith
    have h := (ih.gap hξ hle).point hξ A
    rw [show a + (m + 1 : ℕ) * d - (a + m * d) = d by push_cast; ring] at h
    have hset : E ∩ {ω | ∀ k : ℕ, k ≤ m → ξ (a + k * d) ω ∈ A} ∩
        {ω | ξ (a + (m + 1 : ℕ) * d) ω ∈ A} =
        E ∩ {ω | ∀ k : ℕ, k ≤ m + 1 → ξ (a + k * d) ω ∈ A} := by
      ext ω
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, fun k hk => ?_⟩
        rcases Nat.le_succ_iff.1 hk with hk | rfl
        · exact h2 k hk
        · exact h3
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, fun k hk => h2 k (Nat.le_succ_of_le hk)⟩, h2 _ le_rfl⟩
    rwa [hset] at h

/-- Dyadic grids see every state of a path that is continuous from the right: if the state is in `A`
at all points of all dyadic grids of `[a, a + t]`, then it is in `A` on the whole window. -/
private theorem mem_of_grid (hξ : X.IsStationaryChain Pr ξ) {a t : ℝ} (ha : 0 ≤ a)
    (A : Set (O ⊕ C)) (ω : Ω)
    (hA : ∀ n k : ℕ, k ≤ 2 ^ n → ξ (a + k * (t / (2 ^ n : ℕ))) ω ∈ A) :
    ∀ r ∈ Set.Icc a (a + t), ξ r ω ∈ A := by
  rintro r ⟨hr1, hr2⟩
  rcases hr2.eq_or_lt with rfl | hr2
  · simpa using hA 0 1 (by simp)
  have ht : 0 < t := by linarith
  have hd : ∀ n : ℕ, 0 < t / (2 ^ n : ℕ) := fun n => by positivity
  have hd0 : Tendsto (fun n : ℕ => t / (2 ^ n : ℕ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
  let q : ℕ → ℝ := fun n => a + (⌊(r - a) / (t / (2 ^ n : ℕ))⌋₊ + 1 : ℕ) * (t / (2 ^ n : ℕ))
  have h1 : ∀ n, r < q n := fun n => by
    have h := (div_lt_iff₀ (hd n)).1 (Nat.lt_floor_add_one ((r - a) / (t / (2 ^ n : ℕ))))
    simp only [q]
    push_cast at h ⊢
    linarith
  have h2 : ∀ n, q n ≤ r + t / (2 ^ n : ℕ) := fun n => by
    have h := (le_div_iff₀ (hd n)).1
      (Nat.floor_le (div_nonneg (sub_nonneg.2 hr1) (hd n).le))
    simp only [q]
    push_cast at h ⊢
    linarith
  have h3 : ∀ n, ⌊(r - a) / (t / (2 ^ n : ℕ))⌋₊ + 1 ≤ 2 ^ n := fun n => by
    refine Nat.succ_le_of_lt
      ((Nat.floor_lt (div_nonneg (sub_nonneg.2 hr1) (hd n).le)).2 ((div_lt_iff₀ (hd n)).2 ?_))
    rw [mul_div_cancel₀ _ (by positivity)]
    linarith
  have hq : Tendsto q atTop (𝓝[>] r) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall h1⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n => (h1 n).le) h2
    simpa using hd0.const_add r
  obtain ⟨n, hn⟩ := (hq.eventually (hξ.rightContinuous ω r (ha.trans hr1))).exists
  rw [← hn]
  exact hA n _ (h3 n)

/-- **Window lemma.** If the vectors on the fine grids converge to `w`, then `w` is the vector of
the event that the state is in `A` during the whole window `[a, a + t]`. -/
private theorem HasLaw.window (hξ : X.IsStationaryChain Pr ξ) {a : ℝ} {E : Set Ω}
    {v w : O ⊕ C → ℝ} (hE : HasLaw X Pr ξ a E v) (A : Set (O ⊕ C)) {t : ℝ} (ht : 0 ≤ t)
    (hw : Tendsto (fun n : ℕ => stay A (X.P (t / n)) v n) atTop (𝓝 w)) :
    HasLaw X Pr ξ (a + t) (E ∩ {ω | ∀ r ∈ Set.Icc a (a + t), ξ r ω ∈ A}) w := by
  have hgrid : ∀ n : ℕ, HasLaw X Pr ξ (a + t)
      (E ∩ {ω | ∀ k : ℕ, k ≤ 2 ^ n → ξ (a + k * (t / (2 ^ n : ℕ))) ω ∈ A})
      (stay A (X.P (t / (2 ^ n : ℕ))) v (2 ^ n)) := fun n => by
    have h := hE.grid hξ A (d := t / (2 ^ n : ℕ)) (by positivity) (2 ^ n)
    rwa [mul_div_cancel₀ _ (by positivity)] at h
  have hanti : Antitone fun n : ℕ =>
      E ∩ {ω | ∀ k : ℕ, k ≤ 2 ^ n → ξ (a + k * (t / (2 ^ n : ℕ))) ω ∈ A} := by
    refine antitone_nat_of_succ_le fun n => Set.inter_subset_inter_right _ fun ω h k hk => ?_
    have h' := h (2 * k) (by rw [pow_succ]; omega)
    have he : a + (2 * k : ℕ) * (t / (2 ^ (n + 1) : ℕ)) = a + k * (t / (2 ^ n : ℕ)) := by
      push_cast
      rw [pow_succ]
      field_simp
    rwa [he] at h'
  have h := HasLaw.iInter hξ hgrid hanti
    (hw.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
  have hset : (⋂ n : ℕ, E ∩ {ω | ∀ k : ℕ, k ≤ 2 ^ n → ξ (a + k * (t / (2 ^ n : ℕ))) ω ∈ A}) =
      E ∩ {ω | ∀ r ∈ Set.Icc a (a + t), ξ r ω ∈ A} := by
    rw [← Set.inter_iInter]
    congr 1
    ext ω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun h => mem_of_grid hξ hE.nonneg A ω h, fun h n k hk => h _ ⟨?_, ?_⟩⟩
    · exact le_add_of_nonneg_right (by positivity)
    · have hk' : (k : ℝ) ≤ (2 ^ n : ℕ) := by exact_mod_cast hk
      have h1 : (k : ℝ) * (t / (2 ^ n : ℕ)) ≤ (2 ^ n : ℕ) * (t / (2 ^ n : ℕ)) :=
        mul_le_mul_of_nonneg_right hk' (by positivity)
      rw [mul_div_cancel₀ _ (by positivity)] at h1
      linarith
  rwa [hset] at h

/-! ### Open and closed windows, gaps and points -/

/-- The open states. -/
private def openSet : Set (O ⊕ C) := {i | i.isLeft}
/-- The closed states. -/
private def closedSet : Set (O ⊕ C) := {i | i.isRight}

omit [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C] in
/-- Cutting to the open states removes the closed part. -/
private theorem open_indicator (x : O → ℝ) (y : C → ℝ) :
    (openSet : Set (O ⊕ C)).indicator (Sum.elim x y) = Sum.elim x 0 := by
  ext (o | c) <;> simp [openSet, Set.indicator]

omit [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C] in
/-- Cutting to the closed states removes the open part. -/
private theorem closed_indicator (x : O → ℝ) (y : C → ℝ) :
    (closedSet : Set (O ⊕ C)).indicator (Sum.elim x y) = Sum.elim (0 : O → ℝ) y := by
  ext (o | c) <;> simp [closedSet, Set.indicator]

omit [DecidableEq C] in
/-- Staying open for `m` steps: a power of the block `O × O`. -/
private theorem stay_open (M : Matrix (O ⊕ C) (O ⊕ C) ℝ) (x : O → ℝ) (y : C → ℝ) (m : ℕ) :
    stay openSet M (Sum.elim x y) m = Sum.elim (x ᵥ* M.toBlocks₁₁ ^ m) 0 := by
  induction m with
  | zero => rw [stay, open_indicator, pow_zero, vecMul_one]
  | succ m ih =>
    rw [stay, ih, elim_vecMul, open_indicator, zero_vecMul, add_zero, vecMul_vecMul, pow_succ]

omit [DecidableEq O] in
/-- Staying closed for `m` steps: a power of the block `C × C`. -/
private theorem stay_closed (M : Matrix (O ⊕ C) (O ⊕ C) ℝ) (x : O → ℝ) (y : C → ℝ) (m : ℕ) :
    stay closedSet M (Sum.elim x y) m = Sum.elim (0 : O → ℝ) (y ᵥ* M.toBlocks₂₂ ^ m) := by
  induction m with
  | zero => rw [stay, closed_indicator, pow_zero, vecMul_one]
  | succ m ih =>
    rw [stay, ih, elim_vecMul, closed_indicator, zero_vecMul, zero_add, vecMul_vecMul, pow_succ]

/-- The powers of the block `C × C` on a fine grid converge. -/
private theorem tendsto_closed_pow (Q : Matrix (O ⊕ C) (O ⊕ C) ℝ) (t : ℝ) :
    Tendsto (fun n : ℕ => (NormedSpace.exp ((t / n) • Q)).toBlocks₂₂ ^ n) atTop
      (𝓝 (NormedSpace.exp (t • Q.toBlocks₂₂))) := by
  refine tendsto_pow_exp (fun h : ℝ => (NormedSpace.exp (h • Q)).toBlocks₂₂) Q.toBlocks₂₂ ?_
    (fun i j => hasDerivAt_exp_entry Q (Sum.inr i) (Sum.inr j)) t
  ext i j
  simp [Matrix.toBlocks₂₂, Matrix.one_apply]

/-- The channel stays open during `[a, a + t]`. -/
private theorem HasLaw.openOn (hξ : X.IsStationaryChain Pr ξ) {a : ℝ} {E : Set Ω} {x : O → ℝ}
    {y : C → ℝ} (hE : HasLaw X Pr ξ a E (Sum.elim x y)) {t : ℝ} (ht : 0 ≤ t) :
    HasLaw X Pr ξ (a + t) (E ∩ OpenOn ξ a (a + t))
      (Sum.elim (x ᵥ* NormedSpace.exp (t • X.Q.toBlocks₁₁)) 0) := by
  refine hE.window hξ openSet ht ?_
  simp_rw [stay_open]
  have h := tendsto_vecMul (tendsto_const_nhds (x := x)) (tendsto_block_pow_exp X.Q t)
  refine tendsto_pi_nhds.2 ?_
  rintro (o | c)
  · exact tendsto_pi_nhds.1 h o
  · exact tendsto_const_nhds

/-- The channel stays closed during `[a, a + t]`. -/
private theorem HasLaw.closedOn (hξ : X.IsStationaryChain Pr ξ) {a : ℝ} {E : Set Ω} {x : O → ℝ}
    {y : C → ℝ} (hE : HasLaw X Pr ξ a E (Sum.elim x y)) {t : ℝ} (ht : 0 ≤ t) :
    HasLaw X Pr ξ (a + t) (E ∩ ClosedOn ξ a (a + t))
      (Sum.elim 0 (y ᵥ* NormedSpace.exp (t • X.Q.toBlocks₂₂))) := by
  refine hE.window hξ closedSet ht ?_
  simp_rw [stay_closed]
  have h := tendsto_vecMul (tendsto_const_nhds (x := y)) (tendsto_closed_pow X.Q t)
  refine tendsto_pi_nhds.2 ?_
  rintro (o | c)
  · exact tendsto_const_nhds
  · exact tendsto_pi_nhds.1 h c

/-- The channel is open at time `a`. -/
private theorem HasLaw.openAt (hξ : X.IsStationaryChain Pr ξ) {a : ℝ} {E : Set Ω} {x : O → ℝ}
    {y : C → ℝ} (hE : HasLaw X Pr ξ a E (Sum.elim x y)) :
    HasLaw X Pr ξ a (E ∩ OpenAt ξ a) (Sum.elim x 0) := by
  have h := hE.point hξ openSet
  rwa [open_indicator] at h

/-- The channel is closed at time `a`. -/
private theorem HasLaw.closedAt (hξ : X.IsStationaryChain Pr ξ) {a : ℝ} {E : Set Ω} {x : O → ℝ}
    {y : C → ℝ} (hE : HasLaw X Pr ξ a E (Sum.elim x y)) :
    HasLaw X Pr ξ a (E ∩ ClosedAt ξ a) (Sum.elim 0 y) := by
  have h := hE.point hξ closedSet
  rwa [closed_indicator] at h

/-- A gap of length `h` after an open state. -/
private theorem HasLaw.gapO (hξ : X.IsStationaryChain Pr ξ) {a : ℝ} {E : Set Ω} {x : O → ℝ}
    (hE : HasLaw X Pr ξ a E (Sum.elim x 0)) {h : ℝ} (hh : 0 ≤ h) :
    HasLaw X Pr ξ (a + h) E
      (Sum.elim (x ᵥ* (X.P h).toBlocks₁₁) (x ᵥ* (X.P h).toBlocks₁₂)) := by
  have hg := hE.gap hξ (le_add_of_nonneg_right hh)
  rwa [add_sub_cancel_left, elim_vecMul, zero_vecMul, zero_vecMul, add_zero, add_zero] at hg

/-- A gap of length `h` after a closed state. -/
private theorem HasLaw.gapC (hξ : X.IsStationaryChain Pr ξ) {a : ℝ} {E : Set Ω} {y : C → ℝ}
    (hE : HasLaw X Pr ξ a E (Sum.elim 0 y)) {h : ℝ} (hh : 0 ≤ h) :
    HasLaw X Pr ξ (a + h) E
      (Sum.elim (y ᵥ* (X.P h).toBlocks₂₁) (y ᵥ* (X.P h).toBlocks₂₂)) := by
  have hg := hE.gap hξ (le_add_of_nonneg_right hh)
  rwa [add_sub_cancel_left, elim_vecMul, zero_vecMul, zero_vecMul, zero_add, zero_add] at hg

/-- The probability of an event that ends open. -/
private theorem HasLaw.totalO (hξ : X.IsStationaryChain Pr ξ) {a : ℝ} {E : Set Ω} {x : O → ℝ}
    (hE : HasLaw X Pr ξ a E (Sum.elim x 0)) : Pr.real E = x ⬝ᵥ 1 := by
  rw [hE.total hξ, Fintype.sum_sum_type]
  simp [dotProduct]

/-- The probability of an event that ends closed. -/
private theorem HasLaw.totalC (hξ : X.IsStationaryChain Pr ξ) {a : ℝ} {E : Set Ω} {y : C → ℝ}
    (hE : HasLaw X Pr ξ a E (Sum.elim 0 y)) : Pr.real E = y ⬝ᵥ 1 := by
  rw [hE.total hξ, Fintype.sum_sum_type]
  simp [dotProduct]

/-! ### An opening between `s` and `s + h` -/

/-- `flow h = π_Cᵀ P(h)_CO`: closed now and in a given open state a time `h` later. -/
private noncomputable def flow (X : ReversibleCTMC O C) (h : ℝ) : O → ℝ :=
  (fun c => X.pi (Sum.inr c)) ᵥ* (X.P h).toBlocks₂₁

/-- Closed at `s`, with the state at `s + h`. -/
private theorem hasLaw_entry (hξ : X.IsStationaryChain Pr ξ) {s h : ℝ} (hs : 0 ≤ s)
    (hh : 0 ≤ h) : HasLaw X Pr ξ (s + h) (ClosedAt ξ s)
      (Sum.elim (flow X h) ((fun c => X.pi (Sum.inr c)) ᵥ* (X.P h).toBlocks₂₂)) := by
  have h1 := ((hasLaw_univ hξ hs).closedAt hξ).gapC hξ hh
  rwa [Set.univ_inter] at h1

/-- The probability of an opening between `s` and `s + h`. -/
private theorem entry_prob (hξ : X.IsStationaryChain Pr ξ) {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) :
    Pr.real (ClosedAt ξ s ∩ OpenAt ξ (s + h)) = flow X h ⬝ᵥ 1 :=
  ((hasLaw_entry hξ hs hh).openAt hξ).totalO hξ

/-! ### The change to the symmetric form -/

variable (X)

omit [DecidableEq C] in
/-- `e^{t Q_OO}` in the symmetric form. -/
private theorem scale_OO (t : ℝ) (x : O → ℝ) :
    (x * X.aO) ᵥ* NormedSpace.exp (t • X.Q.toBlocks₁₁) =
      (x ᵥ* NormedSpace.exp (t • X.SOO)) * X.aO :=
  scale_vecMul _ _ (fun o => (X.sqrt_pos (Sum.inl o)).ne') _ _
    (scale_exp X.aO (fun o => (X.sqrt_pos (Sum.inl o)).ne') _ _ (fun _ _ => rfl) t) x

omit [DecidableEq O] in
/-- `e^{t Q_CC}` in the symmetric form. -/
private theorem scale_CC (t : ℝ) (y : C → ℝ) :
    (y * X.aC) ᵥ* NormedSpace.exp (t • X.Q.toBlocks₂₂) =
      (y ᵥ* NormedSpace.exp (t • X.SCC)) * X.aC :=
  scale_vecMul _ _ (fun c => (X.sqrt_pos (Sum.inr c)).ne') _ _
    (scale_exp X.aC (fun c => (X.sqrt_pos (Sum.inr c)).ne') _ _ (fun _ _ => rfl) t) y

omit [DecidableEq O] [DecidableEq C] in
/-- `Q_OC` in the symmetric form. -/
private theorem scale_OC (x : O → ℝ) :
    (x * X.aO) ᵥ* X.Q.toBlocks₁₂ = (x ᵥ* X.SOC) * X.aC :=
  scale_vecMul _ _ (fun c => (X.sqrt_pos (Sum.inr c)).ne') _ _ (fun _ _ => rfl) x

omit [DecidableEq O] [DecidableEq C] in
/-- `Q_CO` in the symmetric form. -/
private theorem scale_CO (y : C → ℝ) :
    (y * X.aC) ᵥ* X.Q.toBlocks₂₁ = (y ᵥ* X.SCO) * X.aO :=
  scale_vecMul _ _ (fun o => (X.sqrt_pos (Sum.inl o)).ne') _ _ (fun _ _ => rfl) y

omit [DecidableEq O] [DecidableEq C] in
/-- The sum of the entries of a scaled vector. -/
private theorem scale_sum {n : Type*} [Fintype n] (x d : n → ℝ) : (x * d) ⬝ᵥ 1 = x ⬝ᵥ d := by
  simp [dotProduct]

omit [DecidableEq O] [DecidableEq C] in
/-- `π_C` is `a_C` scaled by `a_C`. -/
private theorem piC_eq : (fun c => X.pi (Sum.inr c)) = X.aC * X.aC := by
  ext c
  rw [Pi.mul_apply, aC, ← sq, X.sqrt_sq]

omit [DecidableEq O] [DecidableEq C] in
/-- `u_O` as a row: `a_Cᵀ S_CO`. -/
private theorem aC_vecMul_SCO : X.aC ᵥ* X.SCO = X.uO := by
  rw [X.SCO_eq, vecMul_transpose, uO]

omit [DecidableEq O] [DecidableEq C] in
/-- `u_C` as a row: `a_Oᵀ S_OC`. -/
private theorem aO_vecMul_SOC : X.aO ᵥ* X.SOC = X.uC := by
  rw [uC, X.SCO_eq, mulVec_transpose]

omit [DecidableEq O] [DecidableEq C] in
/-- The entry flux in the open states: `π_Cᵀ Q_CO = u_O a_O`. -/
private theorem piC_vecMul : (fun c => X.pi (Sum.inr c)) ᵥ* X.Q.toBlocks₂₁ = X.uO * X.aO := by
  rw [piC_eq, scale_CO, aC_vecMul_SCO]

/-- The block `O × C` of `P(h)`, divided by `h`, tends to `Q_OC`. -/
private theorem tendsto_POC :
    Tendsto (fun h : ℝ => h⁻¹ • (X.P h).toBlocks₁₂) (𝓝[>] 0) (𝓝 X.Q.toBlocks₁₂) :=
  tendsto_pi_nhds.2 fun _ => tendsto_pi_nhds.2 fun _ => tendsto_rate X.Q Sum.inl_ne_inr

/-- The block `C × O` of `P(h)`, divided by `h`, tends to `Q_CO`. -/
private theorem tendsto_PCO :
    Tendsto (fun h : ℝ => h⁻¹ • (X.P h).toBlocks₂₁) (𝓝[>] 0) (𝓝 X.Q.toBlocks₂₁) :=
  tendsto_block_rate X.Q

/-- The entry probabilities, divided by `h`, tend to the entry flux. -/
private theorem tendsto_flow :
    Tendsto (fun h : ℝ => h⁻¹ • flow X h) (𝓝[>] 0) (𝓝 (X.uO * X.aO)) := by
  have h := tendsto_vecMul (tendsto_const_nhds (x := fun c => X.pi (Sum.inr c))) (tendsto_PCO X)
  rw [piC_vecMul] at h
  simpa only [flow, vecMul_smul] using h

omit [DecidableEq O] [DecidableEq C] in
/-- The total entry flux is `J`. -/
private theorem flow_total : (X.uO * X.aO) ⬝ᵥ 1 = X.J := by
  rw [scale_sum, dotProduct_comm, X.J_eq]

/-- The probability of an opening, divided by `h`, tends to `J`. -/
private theorem tendsto_flow_total :
    Tendsto (fun h : ℝ => (h⁻¹ • flow X h) ⬝ᵥ 1) (𝓝[>] 0) (𝓝 X.J) := by
  have h := tendsto_sum (tendsto_flow X)
  rwa [flow_total] at h

omit [DecidableEq C] in
/-- The survival function in the symmetric form. -/
private theorem survO_eq [Nonempty O] [Nonempty C] (t : ℝ) :
    X.survO t = (X.uO ᵥ* NormedSpace.exp (t • X.SOO)) ⬝ᵥ X.aO / X.J := by
  have h := probe_integral X.SOO X.open_pd X.uO X.uO t 0 le_rfl
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, zero_smul, zero_sub] at h
  rw [← dotProduct_mulVec, X.inv_open] at h
  simp only [survO, fO, integral_const_mul, h]
  rw [div_eq_inv_mul]

variable {X}

/-! ### The laws for openings -/

/-- The law of an open dwell. -/
private theorem dwell_open [Nonempty O] [Nonempty C] (hξ : X.IsStationaryChain Pr ξ) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Tendsto (fun h => Pr.real (ClosedAt ξ s ∩ OpenOn ξ (s + h) (s + h + t)) /
      Pr.real (ClosedAt ξ s ∩ OpenAt ξ (s + h))) (𝓝[>] 0) (𝓝 (X.survO t)) := by
  have hnum := tendsto_sum (tendsto_vecMul (tendsto_flow X)
    (tendsto_const_nhds (x := NormedSpace.exp (t • X.Q.toBlocks₁₁))))
  have hlim := hnum.div (tendsto_flow_total X) X.J_pos.ne'
  rw [scale_OO, scale_sum, ← survO_eq] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh' : 0 < h := hh
  rw [entry_prob hξ hs hh'.le, (((hasLaw_entry hξ hs hh'.le).openOn hξ ht)).totalO hξ]
  simp only [Pi.div_apply, smul_vecMul, smul_dotProduct, smul_eq_mul]
  rw [mul_div_mul_left _ _ (inv_ne_zero hh'.ne')]

/-- The joint law of an open dwell and the closed dwell after it. -/
private theorem joint_OC [Nonempty O] [Nonempty C] (hξ : X.IsStationaryChain Pr ξ)
    {s t1 t2 : ℝ} (hs : 0 ≤ s) (ht1 : 0 ≤ t1) (ht2 : 0 ≤ t2) :
    Tendsto (fun p : ℝ × ℝ =>
      let a := s + p.1
      let b := a + t1 + p.2
      Pr.real (ClosedAt ξ s ∩ OpenOn ξ a (a + t1) ∩ ClosedOn ξ b (b + t2) ∩
        OpenAt ξ (b + t2 + p.2)) / Pr.real (ClosedAt ξ s ∩ OpenAt ξ a) / p.2 ^ 2)
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (X.fOC t1 t2)) := by
  have hOC := (tendsto_POC X).comp (tendsto_snd (f := 𝓝[>] (0 : ℝ)))
  have hCO := (tendsto_PCO X).comp (tendsto_snd (f := 𝓝[>] (0 : ℝ)))
  have hin := (tendsto_flow X).comp (tendsto_fst (g := 𝓝[>] (0 : ℝ)))
  have hnum := tendsto_sum (tendsto_vecMul (tendsto_vecMul (tendsto_vecMul (tendsto_vecMul hin
    (tendsto_const_nhds (x := NormedSpace.exp (t1 • X.Q.toBlocks₁₁)))) hOC)
    (tendsto_const_nhds (x := NormedSpace.exp (t2 • X.Q.toBlocks₂₂)))) hCO)
  have hlim := hnum.div ((tendsto_flow_total X).comp tendsto_fst) X.J_pos.ne'
  have hval : X.fOC t1 t2 = ((X.uO * X.aO) ᵥ* NormedSpace.exp (t1 • X.Q.toBlocks₁₁) ᵥ*
      X.Q.toBlocks₁₂ ᵥ* NormedSpace.exp (t2 • X.Q.toBlocks₂₂) ᵥ* X.Q.toBlocks₂₁) ⬝ᵥ 1 / X.J := by
    rw [scale_OO, scale_OC, scale_CC, scale_CO, scale_sum, ← dotProduct_mulVec, ← uC, fOC,
      dotProduct_mulVec, div_eq_inv_mul]
    simp only [vecMul_vecMul]
  rw [hval]
  refine hlim.congr' ?_
  have hpos : ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝[>] 0, 0 < p.1 ∧ 0 < p.2 :=
    (eventually_mem_nhdsWithin (a := (0 : ℝ))).prod_mk eventually_mem_nhdsWithin
  filter_upwards [hpos] with p hp
  obtain ⟨h1, h2⟩ := hp
  dsimp only
  rw [entry_prob hξ hs h1.le, ((((((hasLaw_entry hξ hs h1.le).openOn hξ ht1).gapO hξ
    h2.le).closedOn hξ ht2).gapC hξ h2.le).openAt hξ).totalO hξ]
  simp only [Pi.div_apply, Function.comp_apply, smul_vecMul, vecMul_smul, smul_dotProduct,
    smul_eq_mul]
  field_simp

/-- The joint law of three successive dwells: open, closed, open. -/
private theorem joint_OCO [Nonempty O] [Nonempty C] (hξ : X.IsStationaryChain Pr ξ)
    {s t1 tc t2 : ℝ} (hs : 0 ≤ s) (ht1 : 0 ≤ t1) (htc : 0 ≤ tc) (ht2 : 0 ≤ t2) :
    Tendsto (fun p : ℝ × ℝ =>
      let a := s + p.1
      let b := a + t1 + p.2
      let c := b + tc + p.2
      Pr.real (ClosedAt ξ s ∩ OpenOn ξ a (a + t1) ∩ ClosedOn ξ b (b + tc) ∩
          OpenOn ξ c (c + t2) ∩ ClosedAt ξ (c + t2 + p.2)) /
        Pr.real (ClosedAt ξ s ∩ OpenAt ξ a) / p.2 ^ 3)
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (X.fOCO t1 tc t2)) := by
  have hOC := (tendsto_POC X).comp (tendsto_snd (f := 𝓝[>] (0 : ℝ)))
  have hCO := (tendsto_PCO X).comp (tendsto_snd (f := 𝓝[>] (0 : ℝ)))
  have hin := (tendsto_flow X).comp (tendsto_fst (g := 𝓝[>] (0 : ℝ)))
  have hnum := tendsto_sum (tendsto_vecMul (tendsto_vecMul (tendsto_vecMul (tendsto_vecMul
    (tendsto_vecMul (tendsto_vecMul hin
    (tendsto_const_nhds (x := NormedSpace.exp (t1 • X.Q.toBlocks₁₁)))) hOC)
    (tendsto_const_nhds (x := NormedSpace.exp (tc • X.Q.toBlocks₂₂)))) hCO)
    (tendsto_const_nhds (x := NormedSpace.exp (t2 • X.Q.toBlocks₁₁)))) hOC)
  have hlim := hnum.div ((tendsto_flow_total X).comp tendsto_fst) X.J_pos.ne'
  have hval : X.fOCO t1 tc t2 = ((X.uO * X.aO) ᵥ* NormedSpace.exp (t1 • X.Q.toBlocks₁₁) ᵥ*
      X.Q.toBlocks₁₂ ᵥ* NormedSpace.exp (tc • X.Q.toBlocks₂₂) ᵥ* X.Q.toBlocks₂₁ ᵥ*
      NormedSpace.exp (t2 • X.Q.toBlocks₁₁) ᵥ* X.Q.toBlocks₁₂) ⬝ᵥ 1 / X.J := by
    rw [scale_OO, scale_OC, scale_CC, scale_CO, scale_OO, scale_OC, scale_sum,
      ← dotProduct_mulVec, ← uO, fOCO, dotProduct_mulVec, div_eq_inv_mul]
    simp only [vecMul_vecMul]
  rw [hval]
  refine hlim.congr' ?_
  have hpos : ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝[>] 0, 0 < p.1 ∧ 0 < p.2 :=
    (eventually_mem_nhdsWithin (a := (0 : ℝ))).prod_mk eventually_mem_nhdsWithin
  filter_upwards [hpos] with p hp
  obtain ⟨h1, h2⟩ := hp
  dsimp only
  rw [entry_prob hξ hs h1.le, ((((((((hasLaw_entry hξ hs h1.le).openOn hξ ht1).gapO hξ
    h2.le).closedOn hξ htc).gapC hξ h2.le).openOn hξ ht2).gapO hξ h2.le).closedAt hξ).totalC hξ]
  simp only [Pi.div_apply, Function.comp_apply, smul_vecMul, vecMul_smul, smul_dotProduct,
    smul_eq_mul]
  field_simp

/-! ### The same chain with the two classes exchanged -/

/-- The transition matrix of the exchanged chain. -/
private theorem swap_P (h : ℝ) (i j : C ⊕ O) : X.swap.P h i j = X.P h i.swap j.swap := by
  have hQ : h • X.swap.Q = Matrix.reindex (Equiv.sumComm O C) (Equiv.sumComm O C) (h • X.Q) := rfl
  rw [P, hQ, exp_reindex]
  rfl

/-- The exchanged process is a stationary version of the exchanged chain. -/
private theorem swap_chain (hξ : X.IsStationaryChain Pr ξ) :
    X.swap.IsStationaryChain Pr fun t ω => (ξ t ω).swap where
  measurable t ht i := by
    have hset : {ω | (ξ t ω).swap = i} = {ω | ξ t ω = i.swap} := by
      ext ω
      change (ξ t ω).swap = i ↔ ξ t ω = i.swap
      exact ⟨fun h => by rw [← h, Sum.swap_swap], fun h => by rw [h, Sum.swap_swap]⟩
    rw [hset]
    exact hξ.measurable t ht _
  rightContinuous ω t ht := (hξ.rightContinuous ω t ht).mono fun r hr => by rw [hr]
  law n t i h0 hm := by
    have hset : {ω | ∀ k ≤ n, (ξ (t k) ω).swap = i k} =
        {ω | ∀ k ≤ n, ξ (t k) ω = (i k).swap} := by
      ext ω
      refine forall₂_congr fun k _ => ⟨fun h => ?_, fun h => ?_⟩
      · rw [← h, Sum.swap_swap]
      · rw [h, Sum.swap_swap]
    simp_rw [hset, swap_P]
    exact hξ.law n t (fun k => (i k).swap) h0 hm

omit [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C] [MeasurableSpace Ω] in
/-- Open and closed are exchanged. -/
private theorem swap_openAt (t : ℝ) : OpenAt (fun t ω => (ξ t ω).swap) t = ClosedAt ξ t := by
  ext ω
  simp [OpenAt, ClosedAt]

omit [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C] [MeasurableSpace Ω] in
private theorem swap_closedAt (t : ℝ) : ClosedAt (fun t ω => (ξ t ω).swap) t = OpenAt ξ t := by
  ext ω
  simp [OpenAt, ClosedAt]

omit [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C] [MeasurableSpace Ω] in
private theorem swap_openOn (a b : ℝ) :
    OpenOn (fun t ω => (ξ t ω).swap) a b = ClosedOn ξ a b := by
  ext ω
  simp [OpenOn, ClosedOn]

omit [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C] [MeasurableSpace Ω] in
private theorem swap_closedOn (a b : ℝ) :
    ClosedOn (fun t ω => (ξ t ω).swap) a b = OpenOn ξ a b := by
  ext ω
  simp [OpenOn, ClosedOn]

variable (X)

omit [DecidableEq O] [DecidableEq C] in
private theorem swap_uO : X.swap.uO = X.uC := rfl
omit [DecidableEq O] [DecidableEq C] in
private theorem swap_uC : X.swap.uC = X.uO := rfl
omit [DecidableEq O] [DecidableEq C] in
private theorem swap_SOO : X.swap.SOO = X.SCC := rfl
omit [DecidableEq O] [DecidableEq C] in
private theorem swap_SCC : X.swap.SCC = X.SOO := rfl
omit [DecidableEq O] [DecidableEq C] in
private theorem swap_SOC : X.swap.SOC = X.SCO := rfl
omit [DecidableEq O] [DecidableEq C] in
private theorem swap_SCO : X.swap.SCO = X.SOC := rfl

omit [DecidableEq O] [DecidableEq C] in
/-- The flux is the same in both directions. -/
private theorem swap_J : X.swap.J = X.J := by
  rw [X.swap.J_eq, X.J_eq_C]
  rfl

omit [DecidableEq O] in
/-- The survival function of the closed dwells. -/
private theorem swap_survO (t : ℝ) : X.swap.survO t = ∫ r in Set.Ici t, X.fC r := by
  simp only [survO, fO, fC, swap_uO, swap_SOO, swap_J]

private theorem swap_fOC (t1 t2 : ℝ) : X.swap.fOC t1 t2 = X.fCO t1 t2 := by
  simp only [fOC, fCO, swap_uO, swap_uC, swap_SOO, swap_SCC, swap_SOC, swap_J]

private theorem swap_fOCO (t1 t2 t3 : ℝ) : X.swap.fOCO t1 t2 t3 = X.fCOC t1 t2 t3 := by
  simp only [fOCO, fCOC, swap_uO, swap_SOO, swap_SCC, swap_SOC, swap_SCO, swap_J]

end Law

end DwellLaw

/-- **Section 2.1**, the vectors: `p_O^in = J⁻¹ π_Cᵀ Q_CO` is a probability vector,
`r_O^out = Q_OC 𝟙_C`, and `f_O(t) = p_O^inᵀ e^{Q_OO t} r_O^out`. -/
theorem sec_2_1_vectors_proof [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) :
    (∀ o, X.pInO o = X.J⁻¹ * ∑ c, X.pi (Sum.inr c) * X.Q (Sum.inr c) (Sum.inl o)) ∧
    (∀ o, 0 ≤ X.pInO o) ∧ ∑ o, X.pInO o = 1 ∧
    (∀ o, X.rOutO o = ∑ c, X.Q (Sum.inl o) (Sum.inr c)) ∧
    ∀ t : ℝ, X.fO t = X.pInO ⬝ᵥ (NormedSpace.exp (t • X.Q.toBlocks₁₁) *ᵥ X.rOutO) := by
  have hO : ∀ o, X.aO o ≠ 0 := fun o => (X.sqrt_pos (Sum.inl o)).ne'
  have hout : ∀ o, X.rOutO o = ∑ c, X.Q (Sum.inl o) (Sum.inr c) := fun o => by
    simp only [rOutO, uO, mulVec, dotProduct, Finset.sum_div]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hC : X.aC c ≠ 0 := (X.sqrt_pos (Sum.inr c)).ne'
    have hS : X.SOC o c = X.aO o * X.Q (Sum.inl o) (Sum.inr c) / X.aC c := rfl
    rw [hS, div_mul_cancel₀ _ hC, mul_div_cancel_left₀ _ (hO o)]
  have hin : ∀ o, X.pInO o = X.J⁻¹ * ∑ c, X.pi (Sum.inr c) * X.Q (Sum.inr c) (Sum.inl o) :=
    fun o => congrArg (X.J⁻¹ * ·) (congrFun (DwellLaw.piC_vecMul X) o).symm
  refine ⟨hin, fun o => ?_, ?_, hout, fun t => ?_⟩
  · rw [hin]
    exact mul_nonneg (inv_nonneg.2 X.J_pos.le) (Finset.sum_nonneg fun c _ =>
      mul_nonneg (X.pi_pos _).le (X.offDiag_nonneg _ _ Sum.inr_ne_inl))
  · have h := DwellLaw.flow_total X
    simp only [dotProduct, Pi.mul_apply, Pi.one_apply, mul_one] at h
    simp only [pInO, ← Finset.mul_sum, h]
    exact inv_mul_cancel₀ X.J_pos.ne'
  · have hp : X.pInO = X.J⁻¹ • (X.uO * X.aO) := rfl
    rw [hp, dotProduct_mulVec, smul_vecMul, DwellLaw.scale_OO, smul_dotProduct, fO,
      dotProduct_mulVec, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [Pi.mul_apply, rOutO, mul_assoc, mul_div_cancel₀ _ (hO o)]

/-- **Section 2.1**, entry and exit. For the stationary chain at any time `s ≥ 0`, as `h ↓ 0`:
closed at `s` and open at `s + h` has probability `J h + o(h)`; given that, the state at `s + h` has
the law `p_O^in`; and from the open state `o` the channel is closed a time `h` later with
probability `r_O^out(o) h + o(h)`. -/
theorem sec_2_1_entry_exit_proof [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) {Pr : Measure Ω}
    {ξ : ℝ → Ω → O ⊕ C} (hξ : X.IsStationaryChain Pr ξ) (s : ℝ) (hs : 0 ≤ s) :
    Tendsto (fun h => Pr.real (ClosedAt ξ s ∩ OpenAt ξ (s + h)) / h) (𝓝[>] 0) (𝓝 X.J) ∧
    (∀ o, Tendsto (fun h => Pr.real (ClosedAt ξ s ∩ {ω | ξ (s + h) ω = Sum.inl o}) /
      Pr.real (ClosedAt ξ s ∩ OpenAt ξ (s + h))) (𝓝[>] 0) (𝓝 (X.pInO o))) ∧
    ∀ o, Tendsto (fun h => Pr.real ({ω | ξ s ω = Sum.inl o} ∩ ClosedAt ξ (s + h)) /
      Pr.real {ω | ξ s ω = Sum.inl o} / h) (𝓝[>] 0) (𝓝 (X.rOutO o)) := by
  have htot := DwellLaw.tendsto_flow_total X
  refine ⟨?_, fun o => ?_, fun o => ?_⟩
  · refine htot.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    rw [DwellLaw.entry_prob hξ hs (le_of_lt hh), smul_dotProduct, smul_eq_mul, div_eq_inv_mul]
  · have hlim := (tendsto_pi_nhds.1 (DwellLaw.tendsto_flow X) o).div htot X.J_pos.ne'
    have hval : X.pInO o = (X.uO * X.aO) o / X.J := by
      rw [pInO, Pi.mul_apply, div_eq_inv_mul]
    rw [hval]
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh' : 0 < h := hh
    have hnum : Pr.real (ClosedAt ξ s ∩ {ω | ξ (s + h) ω = Sum.inl o}) = DwellLaw.flow X h o := by
      have hp := ((DwellLaw.hasLaw_entry hξ hs hh'.le).point hξ {Sum.inl o}).total hξ
      simpa [Set.indicator_apply] using hp
    rw [DwellLaw.entry_prob hξ hs hh'.le, hnum]
    simp only [Pi.div_apply, Pi.smul_apply, smul_dotProduct, smul_eq_mul]
    rw [mul_div_mul_left _ _ (inv_ne_zero hh'.ne')]
  · have hout : X.rOutO o = ∑ c, X.Q (Sum.inl o) (Sum.inr c) := X.sec_2_1_vectors_proof.2.2.2.1 o
    rw [hout]
    have hlim : Tendsto (fun h : ℝ => ∑ c, h⁻¹ * X.P h (Sum.inl o) (Sum.inr c)) (𝓝[>] 0)
        (𝓝 (∑ c, X.Q (Sum.inl o) (Sum.inr c))) :=
      tendsto_finsetSum _ fun c _ => DwellLaw.tendsto_rate X.Q Sum.inl_ne_inr
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh' : 0 < h := hh
    have hstart := (DwellLaw.hasLaw_univ hξ hs).point hξ {Sum.inl o}
    have hvec : ({Sum.inl o} : Set (O ⊕ C)).indicator
        (Sum.elim (fun o => X.pi (Sum.inl o)) fun c => X.pi (Sum.inr c)) =
        Sum.elim (Pi.single o (X.pi (Sum.inl o))) 0 := by
      ext (o' | c)
      · by_cases ho : o' = o
        · subst ho
          simp
        · simp [ho]
      · simp
    rw [hvec, Set.univ_inter] at hstart
    have hden : Pr.real {ω | ξ s ω = Sum.inl o} = X.pi (Sum.inl o) := by
      have hp := hstart.totalO hξ
      simpa using hp
    have hnum : Pr.real ({ω | ξ s ω = Sum.inl o} ∩ ClosedAt ξ (s + h)) =
        X.pi (Sum.inl o) * ∑ c, X.P h (Sum.inl o) (Sum.inr c) := by
      have hp := ((hstart.gapO hξ hh'.le).closedAt hξ).totalC hξ
      rw [single_vecMul] at hp
      simpa [dotProduct, Finset.mul_sum, Matrix.toBlocks₁₂] using hp
    rw [hnum, hden, mul_div_cancel_left₀ _ (X.pi_pos _).ne', Finset.sum_div]
    exact Finset.sum_congr rfl fun c _ => (div_eq_inv_mul _ _).symm

/-- **Section 2.1 and Theorem 2.2**, the law of a dwell. Given that an opening happens between `s`
and `s + h`, the probability that the channel then stays open for a further time `t` tends to
`∫_t^∞ f_O` as `h ↓ 0`, and the same for closed dwells with `f_C`. So `f_O` and `f_C` are the
stationary dwell densities. -/
theorem sec_2_1_dwell_law_proof [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) {Pr : Measure Ω}
    {ξ : ℝ → Ω → O ⊕ C} (hξ : X.IsStationaryChain Pr ξ) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Tendsto (fun h => Pr.real (ClosedAt ξ s ∩ OpenOn ξ (s + h) (s + h + t)) /
      Pr.real (ClosedAt ξ s ∩ OpenAt ξ (s + h))) (𝓝[>] 0) (𝓝 (X.survO t)) ∧
    Tendsto (fun h => Pr.real (OpenAt ξ s ∩ ClosedOn ξ (s + h) (s + h + t)) /
      Pr.real (OpenAt ξ s ∩ ClosedAt ξ (s + h))) (𝓝[>] 0) (𝓝 (∫ r in Set.Ici t, X.fC r)) := by
  refine ⟨DwellLaw.dwell_open hξ hs ht, ?_⟩
  have h := DwellLaw.dwell_open (DwellLaw.swap_chain hξ) hs ht
  simpa only [DwellLaw.swap_openAt, DwellLaw.swap_closedAt, DwellLaw.swap_openOn,
    DwellLaw.swap_survO] using h

/-- **Section 2.1 and Theorem 2.4(1)**, the joint law of three successive dwells. Given an opening
between `s` and `s + h`, the channel stays open for `t₁`, closes within `δ`, stays closed for `t_c`,
opens within `δ`, stays open for `t₂` and closes within `δ`, with probability
`f_OCO(t₁, t_c, t₂) δ³ + o(δ³)` as `h, δ ↓ 0`. -/
theorem sec_2_1_joint_density_proof [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) {Pr : Measure Ω}
    {ξ : ℝ → Ω → O ⊕ C} (hξ : X.IsStationaryChain Pr ξ) (s t1 tc t2 : ℝ) (hs : 0 ≤ s)
    (ht1 : 0 ≤ t1) (htc : 0 ≤ tc) (ht2 : 0 ≤ t2) :
    Tendsto (fun p : ℝ × ℝ =>
      let a := s + p.1
      let b := a + t1 + p.2
      let c := b + tc + p.2
      Pr.real (ClosedAt ξ s ∩ OpenOn ξ a (a + t1) ∩ ClosedOn ξ b (b + tc) ∩
          OpenOn ξ c (c + t2) ∩ ClosedAt ξ (c + t2 + p.2)) /
        Pr.real (ClosedAt ξ s ∩ OpenAt ξ a) / p.2 ^ 3)
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (X.fOCO t1 tc t2)) := by
  exact DwellLaw.joint_OCO hξ hs ht1 htc ht2

/-- **Section 2.1 and Theorem 2.5(1)**, the joint laws of an open dwell with the closed dwell after
it, of a closed dwell with the open dwell after it, and of closed, open, closed: the same limits,
with `δ²` and `δ³`. -/
theorem sec_2_1_joint_density_closed_proof [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C)
    {Pr : Measure Ω} {ξ : ℝ → Ω → O ⊕ C} (hξ : X.IsStationaryChain Pr ξ) (s t1 t2 t3 : ℝ)
    (hs : 0 ≤ s) (ht1 : 0 ≤ t1) (ht2 : 0 ≤ t2) (ht3 : 0 ≤ t3) :
    Tendsto (fun p : ℝ × ℝ =>
      let a := s + p.1
      let b := a + t1 + p.2
      Pr.real (ClosedAt ξ s ∩ OpenOn ξ a (a + t1) ∩ ClosedOn ξ b (b + t2) ∩
        OpenAt ξ (b + t2 + p.2)) / Pr.real (ClosedAt ξ s ∩ OpenAt ξ a) / p.2 ^ 2)
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (X.fOC t1 t2)) ∧
    Tendsto (fun p : ℝ × ℝ =>
      let a := s + p.1
      let b := a + t1 + p.2
      Pr.real (OpenAt ξ s ∩ ClosedOn ξ a (a + t1) ∩ OpenOn ξ b (b + t2) ∩
        ClosedAt ξ (b + t2 + p.2)) / Pr.real (OpenAt ξ s ∩ ClosedAt ξ a) / p.2 ^ 2)
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (X.fCO t1 t2)) ∧
    Tendsto (fun p : ℝ × ℝ =>
      let a := s + p.1
      let b := a + t1 + p.2
      let c := b + t2 + p.2
      Pr.real (OpenAt ξ s ∩ ClosedOn ξ a (a + t1) ∩ OpenOn ξ b (b + t2) ∩
          ClosedOn ξ c (c + t3) ∩ OpenAt ξ (c + t3 + p.2)) /
        Pr.real (OpenAt ξ s ∩ ClosedAt ξ a) / p.2 ^ 3)
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (X.fCOC t1 t2 t3)) := by
  refine ⟨DwellLaw.joint_OC hξ hs ht1 ht2, ?_, ?_⟩
  · have h := DwellLaw.joint_OC (DwellLaw.swap_chain hξ) hs ht1 ht2
    simpa only [DwellLaw.swap_openAt, DwellLaw.swap_closedAt, DwellLaw.swap_openOn,
      DwellLaw.swap_closedOn, DwellLaw.swap_fOC] using h
  · have h := DwellLaw.joint_OCO (DwellLaw.swap_chain hξ) hs ht1 ht2 ht3
    simpa only [DwellLaw.swap_openAt, DwellLaw.swap_closedAt, DwellLaw.swap_openOn,
      DwellLaw.swap_closedOn, DwellLaw.swap_fOCO] using h

end ReversibleCTMC

end GatingSDP
