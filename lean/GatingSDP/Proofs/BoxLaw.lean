-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Proofs.Cylinders
public import GatingSDP.Proofs.Sampling
public import GatingSDP.Proofs.Discrete
public import GatingSDP.Proofs.Transition

/-!
# Box-truncated selection of runs
-/

@[expose] public section

namespace GatingSDP

open Matrix MeasureTheory ProbabilityTheory Asymptotics Filter Topology

universe u

namespace BoxLaw

/-! ## Integrals over a finite family of record events -/

section Finite

variable {Ω ι : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}

/-- On an event on which `V` takes only the finitely many values in `I`, a function of `V` is
integrable, and its integral is the sum over the values, weighted with their probabilities. -/
private theorem integral_finite [IsFiniteMeasure Pr] (I : Finset ι) (V : Ω → ι) (E : Set Ω)
    (hm : ∀ i ∈ I, MeasurableSet {ω | ω ∈ E ∧ V ω = i}) (F : ι → ℝ) :
    IntegrableOn (fun ω => F (V ω)) {ω | ω ∈ E ∧ V ω ∈ I} Pr ∧
    ∫ ω in {ω | ω ∈ E ∧ V ω ∈ I}, F (V ω) ∂Pr =
      ∑ i ∈ I, F i * Pr.real {ω | ω ∈ E ∧ V ω = i} := by
  have hU : {ω | ω ∈ E ∧ V ω ∈ I} = ⋃ i ∈ I, {ω | ω ∈ E ∧ V ω = i} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    exact ⟨fun hω => ⟨V ω, hω.2, hω.1, rfl⟩, fun ⟨i, hi, he, hv⟩ => ⟨he, hv ▸ hi⟩⟩
  have hv : ∀ i, Set.EqOn (fun ω => F (V ω)) (fun _ => F i) {ω | ω ∈ E ∧ V ω = i} :=
    fun i ω hω => congrArg F hω.2
  have hc : ∀ i ∈ I, IntegrableOn (fun ω => F (V ω)) {ω | ω ∈ E ∧ V ω = i} Pr := fun i hi =>
    (integrableOn_const (measure_ne_top _ _)).congr_fun (hv i).symm (hm i hi)
  rw [hU]
  refine ⟨integrableOn_finset_iUnion.mpr hc, ?_⟩
  rw [integral_biUnion_finset I hm ?_ hc]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [setIntegral_congr_fun (hm i hi) (hv i), setIntegral_const, smul_eq_mul, mul_comm]
  · intro i _ j _ hij
    exact Set.disjoint_left.mpr fun ω h1 h2 => hij (h1.2.symm.trans h2.2)

/-- The integral under a conditional law. -/
private theorem integral_cond (S : Set Ω) (G : Ω → ℝ) :
    ∫ ω, G ω ∂Pr[|S] = (Pr.real S)⁻¹ * ∫ ω in S, G ω ∂Pr := by
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  rfl

/-- The conditional probability as a real number, for an event inside the condition. -/
private theorem cond_real {S B : Set Ω} (hS : MeasurableSet S) (hB : B ⊆ S) :
    (Pr[|S]).real B = (Pr.real S)⁻¹ * Pr.real B := by
  rw [Measure.real, ProbabilityTheory.cond_apply hS, Set.inter_eq_self_of_subset_right hB,
    ENNReal.toReal_mul, ENNReal.toReal_inv]
  rfl

end Finite

/-! ## Vectors and kernels of the box -/

section Algebra

variable {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C]
variable (X : ReversibleCTMC O C)

/-- `∑_{n=1}^{N} f(n) M_OO^{n−1} u_O^DT`. -/
noncomputable def openVec (h : ℝ) (N : ℕ) (f : ℕ → ℝ) : O → ℝ :=
  ∑ n ∈ Finset.Icc 1 N, f n • (X.MOO h ^ (n - 1) *ᵥ X.uODT h)

/-- `∑_{c=1}^{N} g(c) M_CC^{c−1} u_C^DT`. -/
noncomputable def closedVec (h : ℝ) (N : ℕ) (g : ℕ → ℝ) : C → ℝ :=
  ∑ c ∈ Finset.Icc 1 N, g c • (X.MCC h ^ (c - 1) *ᵥ X.uCDT h)

/-- `∑_{c=1}^{N} g(c) M_OC M_CC^{c−1} M_CO`. -/
noncomputable def kernel (h : ℝ) (N : ℕ) (g : ℕ → ℝ) : Matrix O O ℝ :=
  ∑ c ∈ Finset.Icc 1 N, g c • (X.MOC h * X.MCC h ^ (c - 1) * X.MCO h)

private theorem MOO_symm (h : ℝ) : (X.MOO h)ᵀ = X.MOO h := by
  ext i j
  exact congrFun (congrFun (X.M_sym h) (Sum.inl i)) (Sum.inl j)

private theorem MCC_symm (h : ℝ) : (X.MCC h)ᵀ = X.MCC h := by
  ext i j
  exact congrFun (congrFun (X.M_sym h) (Sum.inr i)) (Sum.inr j)

private theorem kernel_symm (h : ℝ) (N : ℕ) (g : ℕ → ℝ) :
    (kernel X h N g)ᵀ = kernel X h N g := by
  rw [kernel, transpose_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [transpose_smul, transpose_mul, transpose_mul, transpose_pow, MCC_symm, X.MCO_eq,
    transpose_transpose, Matrix.mul_assoc]

/-- A matrix moves to the other side of a scalar product by transposition. -/
private theorem dot_mulVec_transpose {n p : Type*} [Fintype n] [Fintype p] (A : Matrix n p ℝ)
    (x : n → ℝ) (y : p → ℝ) : x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (Aᵀ *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

/-- An entry of `V K Vᵀ` is the value of the bilinear form of `K` at two rows of `V`. -/
private theorem sandwich_apply {n p : Type*} [Fintype n] (V : Matrix p n ℝ) (K : Matrix n n ℝ)
    (a b : p) : V a ⬝ᵥ (K *ᵥ V b) = (V * K * Vᵀ) a b := by
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, dotProduct, mulVec, transpose_apply]

/-- The triple sum over the box is a quadratic form in the vectors of the two open runs. -/
private theorem sum_OCO (h : ℝ) (LO LC : ℕ) (f g f' : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 LO, ∑ c ∈ Finset.Icc 1 LC, ∑ n' ∈ Finset.Icc 1 LO,
      f n * g c * f' n' * (X.uODT h ⬝ᵥ ((X.MOO h ^ (n - 1) * X.MOC h * X.MCC h ^ (c - 1) *
        X.MCO h * X.MOO h ^ (n' - 1)) *ᵥ X.uODT h)) =
    openVec X h LO f ⬝ᵥ (kernel X h LC g *ᵥ openVec X h LO f') := by
  rw [openVec, sum_dotProduct]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [kernel, sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [openVec, mulVec_sum, dotProduct_sum]
  refine Finset.sum_congr rfl fun n' _ => ?_
  have he : X.uODT h ⬝ᵥ ((X.MOO h ^ (n - 1) * X.MOC h * X.MCC h ^ (c - 1) *
        X.MCO h * X.MOO h ^ (n' - 1)) *ᵥ X.uODT h) =
      (X.MOO h ^ (n - 1) *ᵥ X.uODT h) ⬝ᵥ ((X.MOC h * X.MCC h ^ (c - 1) * X.MCO h) *ᵥ
        (X.MOO h ^ (n' - 1) *ᵥ X.uODT h)) := by
    rw [dotProduct_comm (X.MOO h ^ (n - 1) *ᵥ X.uODT h), dot_mulVec_transpose (X.MOO h ^ (n - 1)),
      transpose_pow, MOO_symm, mulVec_mulVec, mulVec_mulVec]
    simp only [Matrix.mul_assoc]
  rw [he, smul_dotProduct, smul_mulVec, mulVec_smul, dotProduct_smul, dotProduct_smul]
  simp only [smul_eq_mul]
  ring

/-- The double sum over the box of an open run and the closed run after it. -/
private theorem sum_OC (h : ℝ) (LO LC : ℕ) (f g : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 LO, ∑ c ∈ Finset.Icc 1 LC,
      f n * g c * (X.uODT h ⬝ᵥ ((X.MOO h ^ (n - 1) * X.MOC h * X.MCC h ^ (c - 1)) *ᵥ X.uCDT h)) =
    openVec X h LO f ⬝ᵥ (X.MOC h *ᵥ closedVec X h LC g) := by
  rw [openVec, sum_dotProduct]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [closedVec, mulVec_sum, dotProduct_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have he : X.uODT h ⬝ᵥ ((X.MOO h ^ (n - 1) * X.MOC h * X.MCC h ^ (c - 1)) *ᵥ X.uCDT h) =
      (X.MOO h ^ (n - 1) *ᵥ X.uODT h) ⬝ᵥ (X.MOC h *ᵥ (X.MCC h ^ (c - 1) *ᵥ X.uCDT h)) := by
    rw [dotProduct_comm (X.MOO h ^ (n - 1) *ᵥ X.uODT h), dot_mulVec_transpose (X.MOO h ^ (n - 1)),
      transpose_pow, MOO_symm, mulVec_mulVec, mulVec_mulVec]
  rw [he, smul_dotProduct, mulVec_smul, dotProduct_smul]
  simp only [smul_eq_mul]
  ring

/-- The double sum over the box of a closed run and the open run after it has the same value. -/
private theorem sum_CO (h : ℝ) (LO LC : ℕ) (f g : ℕ → ℝ) :
    ∑ c ∈ Finset.Icc 1 LC, ∑ n ∈ Finset.Icc 1 LO,
      g c * f n * (X.uCDT h ⬝ᵥ ((X.MCC h ^ (c - 1) * X.MCO h * X.MOO h ^ (n - 1)) *ᵥ X.uODT h)) =
    openVec X h LO f ⬝ᵥ (X.MOC h *ᵥ closedVec X h LC g) := by
  rw [← sum_OC, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun c _ => ?_
  rw [dot_mulVec_transpose (X.MCC h ^ (c - 1) * X.MCO h * X.MOO h ^ (n - 1)), transpose_mul,
    transpose_mul, transpose_pow, transpose_pow, MOO_symm, MCC_symm, X.MCO_eq,
    transpose_transpose, Matrix.mul_assoc, mul_comm (g c)]

/-! ### The vectors of the constant function and of the probes -/

private theorem openVec_one (h : ℝ) (LO : ℕ) : openVec X h LO (fun _ => 1) = X.wBox h LO := by
  simp only [openVec, ReversibleCTMC.wBox, one_smul]

private theorem sum_Icc_pred {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∑ c ∈ Finset.Icc 1 N, f (c - 1) = ∑ i ∈ Finset.range N, f i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le N)), ih, Finset.sum_range_succ,
      Nat.add_sub_cancel]

/-- The finite geometric sum over the closed run is the kernel of the box. -/
private theorem kernel_one [Nonempty O] (h : ℝ) (hh : 0 < h) (LC : ℕ) :
    kernel X h LC (fun _ => 1) = X.KBox h LC := by
  have hinv := (Matrix.isUnit_iff_isUnit_det _).mp (X.MCC_strict h hh).2.isUnit
  rw [ReversibleCTMC.KBox, ← geom_sum_mul_neg, Matrix.mul_assoc _ (1 - _) _,
    Matrix.mul_nonsing_inv _ hinv, Matrix.mul_one, ← sum_Icc_pred, Matrix.mul_sum,
    Matrix.sum_mul]
  simp only [kernel, one_smul]

private theorem openVec_probe (h : ℝ) (n0 LO : ℕ) (hn0 : 1 ≤ n0) {m : ℕ} (z : Fin m → ℝ)
    (a : Fin m) : openVec X h LO (probe n0 (z a)) = X.VBox h n0 LO z a := by
  have hV : X.VBox h n0 LO z a =
      X.uODT h ᵥ* ∑ n ∈ Finset.Icc n0 LO, (z a) ^ (n - n0) • (X.MOO h) ^ (n - 1) := rfl
  rw [hV, ← mulVec_transpose, transpose_sum, sum_mulVec, openVec]
  symm
  refine (Finset.sum_congr rfl fun n hn => ?_).trans
    (Finset.sum_subset (Finset.Icc_subset_Icc_left hn0) fun n hn hn' => ?_)
  · rw [transpose_smul, transpose_pow, MOO_symm, smul_mulVec, probe,
      ite_eq_left (Finset.mem_Icc.mp hn).1]
  · have hlt : ¬ n0 ≤ n := fun hle =>
      hn' (Finset.mem_Icc.mpr ⟨hle, (Finset.mem_Icc.mp hn).2⟩)
    rw [probe, ite_eq_right hlt, zero_smul]

/-! ### Positivity -/

private theorem M_pos (h : ℝ) (hh : 0 < h) (i j : O ⊕ C) : 0 < X.M h i j := by
  rw [X.M_eq_P]
  exact div_pos (mul_pos (X.sqrt_pos i) (X.thm_2_3_1_irreducible_proof h hh i j)) (X.sqrt_pos j)

private theorem mulVec_pos {n p : Type*} [Fintype p] [Nonempty p] {A : Matrix n p ℝ} {v : p → ℝ}
    (hA : ∀ i j, 0 < A i j) (hv : ∀ j, 0 < v j) (i : n) : 0 < (A *ᵥ v) i :=
  Finset.sum_pos (fun j _ => mul_pos (hA i j) (hv j)) Finset.univ_nonempty

private theorem dot_pos {n : Type*} [Fintype n] [Nonempty n] {x y : n → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) : 0 < x ⬝ᵥ y :=
  Finset.sum_pos (fun j _ => mul_pos (hx j) (hy j)) Finset.univ_nonempty

private theorem uODT_pos [Nonempty C] (h : ℝ) (hh : 0 < h) (o : O) : 0 < X.uODT h o :=
  mulVec_pos (fun _ _ => M_pos X h hh _ _) (fun _ => X.sqrt_pos _) o

private theorem uCDT_pos [Nonempty O] (h : ℝ) (hh : 0 < h) (c : C) : 0 < X.uCDT h c :=
  mulVec_pos (fun _ _ => M_pos X h hh _ _) (fun _ => X.sqrt_pos _) c

end Algebra

/-! ## Probabilities and averages in the box -/

section Law

variable {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C]
variable {X : ReversibleCTMC O C} {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
variable {ξ : ℝ → Ω → O ⊕ C}

/-- The box events are measurable. -/
private theorem measurable_box (hξ : X.IsStationaryChain Pr ξ) (h : ℝ) (hh : 0 < h)
    (s LO LC : ℕ) :
    MeasurableSet {ω | BoxOCO (frames ξ h ω) s LO LC} ∧
    MeasurableSet {ω | BoxOC (frames ξ h ω) s LO LC} ∧
    MeasurableSet {ω | BoxCO (frames ξ h ω) s LO LC} := by
  obtain ⟨hE, hE', h1, h2, h3, h4, h5⟩ := hξ.measurable_runs h hh.le s
  exact ⟨hE.inter ((h1 measurableSet_Icc).inter ((h2 measurableSet_Icc).inter
      (h3 measurableSet_Icc))), hE.inter ((h1 measurableSet_Icc).inter (h2 measurableSet_Icc)),
    hE'.inter ((h4 measurableSet_Icc).inter (h5 measurableSet_Icc))⟩

/-- The integral over the box of triples of any function of the three runs is a finite sum that does
not depend on the entry. -/
private theorem integral_OCO (hξ : X.IsStationaryChain Pr ξ) (h : ℝ) (hh : 0 < h) (s LO LC : ℕ)
    (F : ℕ → ℕ → ℕ → ℝ) :
    IntegrableOn (fun ω => F (runO (frames ξ h ω) s) (runOC (frames ξ h ω) s)
      (runOCO (frames ξ h ω) s)) {ω | BoxOCO (frames ξ h ω) s LO LC} Pr ∧
    ∫ ω in {ω | BoxOCO (frames ξ h ω) s LO LC}, F (runO (frames ξ h ω) s)
      (runOC (frames ξ h ω) s) (runOCO (frames ξ h ω) s) ∂Pr =
    ∑ n ∈ Finset.Icc 1 LO, ∑ c ∈ Finset.Icc 1 LC, ∑ n' ∈ Finset.Icc 1 LO,
      F n c n' * (X.uODT h ⬝ᵥ ((X.MOO h ^ (n - 1) * X.MOC h * X.MCC h ^ (c - 1) *
        X.MCO h * X.MOO h ^ (n' - 1)) *ᵥ X.uODT h)) := by
  have := hξ.isProbabilityMeasure
  obtain ⟨hE, -, h1, h2, h3, -, -⟩ := hξ.measurable_runs h hh.le s
  have hV := h1.prodMk (h2.prodMk h3)
  have key := integral_finite (Pr := Pr)
    (Finset.Icc 1 LO ×ˢ Finset.Icc 1 LC ×ˢ Finset.Icc 1 LO)
    (fun ω => (runO (frames ξ h ω) s, runOC (frames ξ h ω) s, runOCO (frames ξ h ω) s))
    {ω | OpenEntry (frames ξ h ω) s}
    (fun i _ => hE.inter (hV (measurableSet_singleton i))) (fun p => F p.1 p.2.1 p.2.2)
  have hB : {ω | ω ∈ {ω | OpenEntry (frames ξ h ω) s} ∧
      (runO (frames ξ h ω) s, runOC (frames ξ h ω) s, runOCO (frames ξ h ω) s) ∈
        Finset.Icc 1 LO ×ˢ Finset.Icc 1 LC ×ˢ Finset.Icc 1 LO} =
      {ω | BoxOCO (frames ξ h ω) s LO LC} := by
    ext ω
    simp only [BoxOCO, Set.mem_ofPred_eq, Finset.mem_product, Finset.mem_Icc, Set.mem_Icc]
  rw [hB] at key
  refine ⟨key.1, key.2.trans ?_⟩
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun n' hn' => ?_
  rw [← hξ.run_prob_OCO h hh s n c n' (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hc).1
    (Finset.mem_Icc.mp hn').1]
  simp only [Set.mem_ofPred_eq, Prod.mk.injEq]

/-- The same for the box of an open run and the closed run after it, for a product. -/
private theorem integral_OC (hξ : X.IsStationaryChain Pr ξ) (h : ℝ) (hh : 0 < h) (s LO LC : ℕ)
    (f g : ℕ → ℝ) :
    ∫ ω in {ω | BoxOC (frames ξ h ω) s LO LC}, f (runO (frames ξ h ω) s) *
      g (runOC (frames ξ h ω) s) ∂Pr =
    openVec X h LO f ⬝ᵥ (X.MOC h *ᵥ closedVec X h LC g) := by
  have := hξ.isProbabilityMeasure
  obtain ⟨hE, -, h1, h2, -, -, -⟩ := hξ.measurable_runs h hh.le s
  have hV := h1.prodMk h2
  have key := integral_finite (Pr := Pr) (Finset.Icc 1 LO ×ˢ Finset.Icc 1 LC)
    (fun ω => (runO (frames ξ h ω) s, runOC (frames ξ h ω) s))
    {ω | OpenEntry (frames ξ h ω) s}
    (fun i _ => hE.inter (hV (measurableSet_singleton i))) (fun p => f p.1 * g p.2)
  have hB : {ω | ω ∈ {ω | OpenEntry (frames ξ h ω) s} ∧
      (runO (frames ξ h ω) s, runOC (frames ξ h ω) s) ∈
        Finset.Icc 1 LO ×ˢ Finset.Icc 1 LC} = {ω | BoxOC (frames ξ h ω) s LO LC} := by
    ext ω
    simp only [BoxOC, Set.mem_ofPred_eq, Finset.mem_product, Finset.mem_Icc, Set.mem_Icc]
  rw [hB] at key
  rw [key.2, ← sum_OC, Finset.sum_product]
  refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun c hc => ?_
  rw [← hξ.run_prob_OC h hh s n c (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hc).1]
  simp only [Set.mem_ofPred_eq, Prod.mk.injEq]

/-- The same for the box of a closed run and the open run after it: the value is equal. -/
private theorem integral_CO (hξ : X.IsStationaryChain Pr ξ) (h : ℝ) (hh : 0 < h) (s LO LC : ℕ)
    (f g : ℕ → ℝ) :
    ∫ ω in {ω | BoxCO (frames ξ h ω) s LO LC}, g (runC (frames ξ h ω) s) *
      f (runCO (frames ξ h ω) s) ∂Pr =
    openVec X h LO f ⬝ᵥ (X.MOC h *ᵥ closedVec X h LC g) := by
  have := hξ.isProbabilityMeasure
  obtain ⟨-, hE, -, -, -, h1, h2⟩ := hξ.measurable_runs h hh.le s
  have hV := h1.prodMk h2
  have key := integral_finite (Pr := Pr) (Finset.Icc 1 LC ×ˢ Finset.Icc 1 LO)
    (fun ω => (runC (frames ξ h ω) s, runCO (frames ξ h ω) s))
    {ω | ClosedEntry (frames ξ h ω) s}
    (fun i _ => hE.inter (hV (measurableSet_singleton i))) (fun p => g p.1 * f p.2)
  have hB : {ω | ω ∈ {ω | ClosedEntry (frames ξ h ω) s} ∧
      (runC (frames ξ h ω) s, runCO (frames ξ h ω) s) ∈
        Finset.Icc 1 LC ×ˢ Finset.Icc 1 LO} = {ω | BoxCO (frames ξ h ω) s LO LC} := by
    ext ω
    simp only [BoxCO, Set.mem_ofPred_eq, Finset.mem_product, Finset.mem_Icc, Set.mem_Icc]
  rw [hB] at key
  rw [key.2, ← sum_CO, Finset.sum_product]
  refine Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun n hn => ?_
  rw [← hξ.run_prob_CO h hh s c n (Finset.mem_Icc.mp hc).1 (Finset.mem_Icc.mp hn).1]
  simp only [Set.mem_ofPred_eq, Prod.mk.injEq]

/-- An event has the probability given by the integral of the constant `1`. -/
private theorem real_eq_integral (S : Set Ω) : Pr.real S = ∫ _ in S, (1 : ℝ) ∂Pr := by
  rw [setIntegral_const, smul_eq_mul, mul_one]

/-- The average over the box of triples of a product of functions of the three runs. -/
private theorem box_average (hξ : X.IsStationaryChain Pr ξ) (h : ℝ) (hh : 0 < h) (s LO LC : ℕ)
    (f g f' : ℕ → ℝ) :
    ∫ ω, f (runO (frames ξ h ω) s) * g (runOC (frames ξ h ω) s) * f' (runOCO (frames ξ h ω) s)
      ∂Pr[|{ω | BoxOCO (frames ξ h ω) s LO LC}] =
    (Pr.real {ω | BoxOCO (frames ξ h ω) s LO LC})⁻¹ *
      (openVec X h LO f ⬝ᵥ (kernel X h LC g *ᵥ openVec X h LO f')) := by
  rw [integral_cond, (integral_OCO hξ h hh s LO LC fun n c n' => f n * g c * f' n').2, sum_OCO]

/-- The probability of the box of triples is `J_DT p_box`. -/
private theorem box_prob [Nonempty O] [Nonempty C] (hξ : X.IsStationaryChain Pr ξ) (h : ℝ)
    (hh : 0 < h) (s LO LC : ℕ) :
    Pr.real {ω | BoxOCO (frames ξ h ω) s LO LC} = X.JDT h * X.pBox h LO LC := by
  have hs := sum_OCO X h LO LC (fun _ => 1) (fun _ => 1) (fun _ => 1)
  simp only [mul_one] at hs
  rw [real_eq_integral, (integral_OCO hξ h hh s LO LC fun _ _ _ => 1).2, hs, openVec_one,
    kernel_one X h hh, ReversibleCTMC.pBox, mul_inv_cancel_left₀ (X.JDT_pos h hh).ne']

/-- Three runs of length one have a positive probability, so the box has one. -/
private theorem box_pos [Nonempty O] [Nonempty C] (hξ : X.IsStationaryChain Pr ξ) (h : ℝ)
    (hh : 0 < h) (s LO LC : ℕ) (hLO : 1 ≤ LO) (hLC : 1 ≤ LC) :
    0 < Pr.real {ω | BoxOCO (frames ξ h ω) s LO LC} := by
  have := hξ.isProbabilityMeasure
  have hp := hξ.run_prob_OCO h hh s 1 1 1 le_rfl le_rfl le_rfl
  simp only [Nat.sub_self, pow_zero, Matrix.one_mul, Matrix.mul_one, ← mulVec_mulVec] at hp
  refine lt_of_lt_of_le ?_ (measureReal_mono (μ := Pr) (s₁ := {ω | OpenEntry (frames ξ h ω) s ∧
    runO (frames ξ h ω) s = 1 ∧ runOC (frames ξ h ω) s = 1 ∧ runOCO (frames ξ h ω) s = 1})
    fun ω hω => ⟨hω.1, ?_, ?_, ?_⟩)
  · rw [hp]
    exact dot_pos (uODT_pos X h hh) (mulVec_pos (fun _ _ => M_pos X h hh _ _)
      (mulVec_pos (fun _ _ => M_pos X h hh _ _) (uODT_pos X h hh)))
  · exact ⟨hω.2.1.ge, hω.2.1.le.trans hLO⟩
  · exact ⟨hω.2.2.1.ge, hω.2.2.1.le.trans hLC⟩
  · exact ⟨hω.2.2.2.ge, hω.2.2.2.le.trans hLO⟩

private theorem box_OC_pos [Nonempty O] [Nonempty C] (hξ : X.IsStationaryChain Pr ξ) (h : ℝ)
    (hh : 0 < h) (s LO LC : ℕ) (hLO : 1 ≤ LO) (hLC : 1 ≤ LC) :
    0 < Pr.real {ω | BoxOC (frames ξ h ω) s LO LC} := by
  have := hξ.isProbabilityMeasure
  have hp := hξ.run_prob_OC h hh s 1 1 le_rfl le_rfl
  simp only [Nat.sub_self, pow_zero, Matrix.one_mul, Matrix.mul_one] at hp
  refine lt_of_lt_of_le ?_ (measureReal_mono (μ := Pr) (s₁ := {ω | OpenEntry (frames ξ h ω) s ∧
    runO (frames ξ h ω) s = 1 ∧ runOC (frames ξ h ω) s = 1}) fun ω hω => ⟨hω.1, ?_, ?_⟩)
  · rw [hp]
    exact dot_pos (uODT_pos X h hh) (mulVec_pos (fun _ _ => M_pos X h hh _ _) (uCDT_pos X h hh))
  · exact ⟨hω.2.1.ge, hω.2.1.le.trans hLO⟩
  · exact ⟨hω.2.2.ge, hω.2.2.le.trans hLC⟩

/-- The two paired boxes have the same probability. -/
private theorem box_CO_eq (hξ : X.IsStationaryChain Pr ξ) (h : ℝ) (hh : 0 < h)
    (s s' LO LC : ℕ) : Pr.real {ω | BoxCO (frames ξ h ω) s' LO LC} =
      Pr.real {ω | BoxOC (frames ξ h ω) s LO LC} := by
  have h1 := integral_OC hξ h hh s LO LC (fun _ => 1) (fun _ => 1)
  have h2 := integral_CO hξ h hh s' LO LC (fun _ => 1) (fun _ => 1)
  simp only [mul_one] at h1 h2
  rw [real_eq_integral, real_eq_integral, h1, h2]

/-- A function of an integer variable that is bounded by `N` on the box has a second moment. -/
private theorem memLp_box {S : Set Ω} [IsFiniteMeasure Pr] (hS : MeasurableSet S) (V : Ω → ℕ)
    (hV : Measurable V) (N : ℕ) (hN : ∀ ω ∈ S, V ω ∈ Set.Icc 1 N) (f : ℕ → ℝ) :
    MemLp (fun ω => f (V ω)) 2 Pr[|S] := by
  refine MemLp.of_bound (Measurable.of_discrete.comp hV).aestronglyMeasurable
    (∑ n ∈ Finset.Icc 1 N, ‖f n‖) (ProbabilityTheory.ae_cond_of_forall_mem hS fun ω hω => ?_)
  exact Finset.single_le_sum (f := fun n => ‖f n‖) (fun n _ => norm_nonneg _)
    (Finset.mem_Icc.mpr (hN ω hω))

/-- The averages of the masked probes and of their product in the box of triples. -/
private theorem box_moments [Nonempty O] [Nonempty C] (hξ : X.IsStationaryChain Pr ξ) (h : ℝ)
    (hh : 0 < h) (s n0 LO LC : ℕ) (hn0 : 1 ≤ n0) {m : ℕ} (z : Fin m → ℝ) (a b : Fin m) :
    ∫ ω, probe n0 (z a) (runO (frames ξ h ω) s) ∂Pr[|{ω | BoxOCO (frames ξ h ω) s LO LC}] =
      X.muBox h n0 LO LC z a ∧
    ∫ ω, probe n0 (z b) (runOCO (frames ξ h ω) s) ∂Pr[|{ω | BoxOCO (frames ξ h ω) s LO LC}] =
      X.muBox h n0 LO LC z b ∧
    ∫ ω, probe n0 (z a) (runO (frames ξ h ω) s) * probe n0 (z b) (runOCO (frames ξ h ω) s)
        ∂Pr[|{ω | BoxOCO (frames ξ h ω) s LO LC}] -
      X.muBox h n0 LO LC z a * X.muBox h n0 LO LC z b = X.covBox h n0 LO LC z a b := by
  have hc : ∀ r : ℝ, (X.JDT h * X.pBox h LO LC)⁻¹ * r =
      (X.pBox h LO LC)⁻¹ * ((X.JDT h)⁻¹ * r) := fun r => by rw [mul_inv]; ring
  have h1 := box_average hξ h hh s LO LC (probe n0 (z a)) (fun _ => 1) (fun _ => 1)
  have h2 := box_average hξ h hh s LO LC (fun _ => 1) (fun _ => 1) (probe n0 (z b))
  have h3 := box_average hξ h hh s LO LC (probe n0 (z a)) (fun _ => 1) (probe n0 (z b))
  rw [dot_mulVec_transpose, kernel_symm] at h2
  simp only [mul_one, one_mul] at h1 h2 h3
  rw [box_prob hξ h hh, hc, kernel_one X h hh] at h1 h2 h3
  rw [openVec_one, openVec_probe X h n0 LO hn0] at h1 h2
  rw [openVec_probe X h n0 LO hn0, openVec_probe X h n0 LO hn0] at h3
  refine ⟨h1, h2, ?_⟩
  rw [h3, ReversibleCTMC.covBox, Matrix.sub_apply, vecMulVec_apply, Matrix.smul_apply,
    Matrix.smul_apply]
  exact congrArg (fun r => (X.pBox h LO LC)⁻¹ * ((X.JDT h)⁻¹ * r) -
    X.muBox h n0 LO LC z a * X.muBox h n0 LO LC z b)
    (sandwich_apply (X.VBox h n0 LO z) (X.KBox h LC) a b)

end Law

end BoxLaw

namespace ReversibleCTMC

variable {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C]
variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Theorem 2.4(4)**, one entry. Given an open run that starts at frame `s + 1`, the box event has
the probability `p_box > 0`, and given the box event the masked probes of the two open runs have the
mean `μ^box` and the covariance `C_OO^box`. -/
theorem thm_2_4_4_box_law_proof [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) {Pr : Measure Ω}
    {ξ : ℝ → Ω → O ⊕ C} (hξ : X.IsStationaryChain Pr ξ) (h : ℝ) (hh : 0 < h) (s n0 LO LC : ℕ)
    (hn0 : 1 ≤ n0) (hLO : 1 ≤ LO) (hLC : 1 ≤ LC) {m : ℕ} (z : Fin m → ℝ) (a b : Fin m) :
    0 < X.pBox h LO LC ∧
    (Pr[|{ω | OpenEntry (frames ξ h ω) s}]).real {ω | BoxOCO (frames ξ h ω) s LO LC} =
      X.pBox h LO LC ∧
    ∫ ω, probe n0 (z a) (runO (frames ξ h ω) s) ∂Pr[|{ω | BoxOCO (frames ξ h ω) s LO LC}] =
      X.muBox h n0 LO LC z a ∧
    ∫ ω, probe n0 (z a) (runOCO (frames ξ h ω) s) ∂Pr[|{ω | BoxOCO (frames ξ h ω) s LO LC}] =
      X.muBox h n0 LO LC z a ∧
    cov[fun ω => probe n0 (z a) (runO (frames ξ h ω) s),
        fun ω => probe n0 (z b) (runOCO (frames ξ h ω) s);
        Pr[|{ω | BoxOCO (frames ξ h ω) s LO LC}]] = X.covBox h n0 LO LC z a b := by
  have := hξ.isProbabilityMeasure
  have hB := (BoxLaw.measurable_box hξ h hh s LO LC).1
  have hpos := BoxLaw.box_pos hξ h hh s LO LC hLO hLC
  have hprob := BoxLaw.box_prob hξ h hh s LO LC
  have hJ := X.JDT_pos h hh
  obtain ⟨hE, -, h1, -, h3, -, -⟩ := hξ.measurable_runs h hh.le s
  obtain ⟨m1, m2, m3⟩ := BoxLaw.box_moments hξ h hh s n0 LO LC hn0 z a b
  refine ⟨(mul_pos_iff_of_pos_left hJ).mp (hprob ▸ hpos), ?_, m1,
    (BoxLaw.box_moments hξ h hh s n0 LO LC hn0 z a a).2.1, ?_⟩
  · rw [BoxLaw.cond_real hE fun ω hω => hω.1, (hξ.entry_prob h hh s).1, hprob,
      inv_mul_cancel_left₀ hJ.ne']
  · have := ProbabilityTheory.cond_isProbabilityMeasure (μ := Pr)
      (s := {ω | BoxOCO (frames ξ h ω) s LO LC}) (ENNReal.toReal_pos_iff.mp hpos).1.ne'
    rw [covariance_eq_sub (BoxLaw.memLp_box hB _ h1 LO (fun ω hω => hω.2.1) _)
      (BoxLaw.memLp_box hB _ h3 LO (fun ω hω => hω.2.2.2) _), m1, m2]
    exact m3

/-- **Theorem 2.4(4)**, the pooled sampler. In a recording of `T` frames keep every entry with
`t_start + 2 L_O + L_C < T`. For any function `F` of the two open runs, the expected sum of `F` over
the kept box events, divided by their expected number, is the box average of `F` at one entry. With
`F = ψ_a ψ_b`, `ψ_a`, `ψ_b` this gives the covariance `C_OO^box`. -/
theorem thm_2_4_4_pooled_proof [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) {Pr : Measure Ω}
    {ξ : ℝ → Ω → O ⊕ C} (hξ : X.IsStationaryChain Pr ξ) (h : ℝ) (hh : 0 < h) (T n0 LO LC : ℕ)
    (hn0 : 1 ≤ n0) (hLO : 1 ≤ LO) (hLC : 1 ≤ LC) (hT : 1 + 2 * LO + LC < T) {m : ℕ}
    (z : Fin m → ℝ) (a b : Fin m) :
    let kept := (Finset.range T).filter (fun s => s + 1 + 2 * LO + LC < T)
    let pooled := fun F : ℕ → ℕ → ℝ =>
      (∫ ω, ∑ s ∈ kept, {ω | BoxOCO (frames ξ h ω) s LO LC}.indicator
        (fun ω => F (runO (frames ξ h ω) s) (runOCO (frames ξ h ω) s)) ω ∂Pr) /
      ∫ ω, ∑ s ∈ kept, {ω | BoxOCO (frames ξ h ω) s LO LC}.indicator (fun _ => (1 : ℝ)) ω ∂Pr
    (0 < ∫ ω, ∑ s ∈ kept, {ω | BoxOCO (frames ξ h ω) s LO LC}.indicator (fun _ => (1 : ℝ)) ω ∂Pr) ∧
    (∀ (F : ℕ → ℕ → ℝ) (s : ℕ), pooled F = ∫ ω, F (runO (frames ξ h ω) s)
      (runOCO (frames ξ h ω) s) ∂Pr[|{ω | BoxOCO (frames ξ h ω) s LO LC}]) ∧
    pooled (fun n n' => probe n0 (z a) n * probe n0 (z b) n') -
      pooled (fun n _ => probe n0 (z a) n) * pooled (fun _ n' => probe n0 (z b) n') =
        X.covBox h n0 LO LC z a b := by
  intro kept pooled
  have hcard : 0 < (kept.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩⟩)
  have hsum : ∀ (F : ℕ → ℕ → ℝ) (r : ℕ),
      ∫ ω, ∑ s ∈ kept, {ω | BoxOCO (frames ξ h ω) s LO LC}.indicator
        (fun ω => F (runO (frames ξ h ω) s) (runOCO (frames ξ h ω) s)) ω ∂Pr =
      kept.card * ∫ ω in {ω | BoxOCO (frames ξ h ω) r LO LC},
        F (runO (frames ξ h ω) r) (runOCO (frames ξ h ω) r) ∂Pr := by
    intro F r
    rw [integral_finsetSum _ fun s _ =>
      (BoxLaw.integral_OCO hξ h hh s LO LC fun n _ n' => F n n').1.integrable_indicator
        (BoxLaw.measurable_box hξ h hh s LO LC).1, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [integral_indicator (BoxLaw.measurable_box hξ h hh s LO LC).1,
      (BoxLaw.integral_OCO hξ h hh s LO LC fun n _ n' => F n n').2,
      (BoxLaw.integral_OCO hξ h hh r LO LC fun n _ n' => F n n').2]
  have hone : ∀ r : ℕ, ∫ ω, ∑ s ∈ kept, {ω | BoxOCO (frames ξ h ω) s LO LC}.indicator
      (fun _ => (1 : ℝ)) ω ∂Pr = kept.card * Pr.real {ω | BoxOCO (frames ξ h ω) r LO LC} := by
    intro r
    rw [BoxLaw.real_eq_integral]
    exact hsum (fun _ _ => 1) r
  have hpooled : ∀ (F : ℕ → ℕ → ℝ) (s : ℕ), pooled F = ∫ ω, F (runO (frames ξ h ω) s)
      (runOCO (frames ξ h ω) s) ∂Pr[|{ω | BoxOCO (frames ξ h ω) s LO LC}] := by
    intro F s
    dsimp only [pooled]
    rw [hsum F s, hone s, BoxLaw.integral_cond, mul_div_mul_left _ _ hcard.ne', div_eq_inv_mul]
  refine ⟨?_, hpooled, ?_⟩
  · rw [hone 0]
    exact mul_pos hcard (BoxLaw.box_pos hξ h hh 0 LO LC hLO hLC)
  · obtain ⟨m1, m2, m3⟩ := BoxLaw.box_moments hξ h hh 0 n0 LO LC hn0 z a b
    have p1 := (hpooled (fun n _ => probe n0 (z a) n) 0).trans m1
    have p2 := (hpooled (fun _ n' => probe n0 (z b) n') 0).trans m2
    have p3 := hpooled (fun n n' => probe n0 (z a) n * probe n0 (z b) n') 0
    exact (congrArg₂ (fun x y => x - y) p3 (congrArg₂ (fun x y => x * y) p1 p2)).trans m3

/-- **Theorem 2.4(4)**, box symmetry under time reversal. For all probes `f` of the open run and `g`
of the closed run, the box average over open-closed pairs at an open entry equals the one over
closed-open pairs at a closed entry, so `G_OC^box = (G_CO^box)ᵀ`; and in the box of triples the
pairs `(N_k^O, N_k^C)` and `(N_{k+1}^O, N_k^C)` have the same averages. -/
theorem thm_2_4_4_box_symm_proof [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) {Pr : Measure Ω}
    {ξ : ℝ → Ω → O ⊕ C} (hξ : X.IsStationaryChain Pr ξ) (h : ℝ) (hh : 0 < h) (s s' LO LC : ℕ)
    (hLO : 1 ≤ LO) (hLC : 1 ≤ LC) (f g : ℕ → ℝ) :
    0 < Pr {ω | BoxOC (frames ξ h ω) s LO LC} ∧ 0 < Pr {ω | BoxCO (frames ξ h ω) s' LO LC} ∧
    ∫ ω, f (runO (frames ξ h ω) s) * g (runOC (frames ξ h ω) s)
        ∂Pr[|{ω | BoxOC (frames ξ h ω) s LO LC}] =
      ∫ ω, g (runC (frames ξ h ω) s') * f (runCO (frames ξ h ω) s')
        ∂Pr[|{ω | BoxCO (frames ξ h ω) s' LO LC}] ∧
    ∫ ω, f (runO (frames ξ h ω) s) * g (runOC (frames ξ h ω) s)
        ∂Pr[|{ω | BoxOCO (frames ξ h ω) s LO LC}] =
      ∫ ω, f (runOCO (frames ξ h ω) s) * g (runOC (frames ξ h ω) s)
        ∂Pr[|{ω | BoxOCO (frames ξ h ω) s LO LC}] := by
  have hpos := BoxLaw.box_OC_pos hξ h hh s LO LC hLO hLC
  have heq := BoxLaw.box_CO_eq hξ h hh s s' LO LC
  refine ⟨(ENNReal.toReal_pos_iff.mp hpos).1,
    (ENNReal.toReal_pos_iff.mp (hpos.trans_eq heq.symm)).1, ?_, ?_⟩
  · rw [BoxLaw.integral_cond, BoxLaw.integral_cond, BoxLaw.integral_OC hξ h hh,
      BoxLaw.integral_CO hξ h hh, heq]
  · have h1 := BoxLaw.box_average hξ h hh s LO LC f g (fun _ => 1)
    have h2 := BoxLaw.box_average hξ h hh s LO LC (fun _ => 1) g f
    rw [BoxLaw.dot_mulVec_transpose, BoxLaw.kernel_symm] at h2
    simp only [mul_one, one_mul] at h1 h2
    exact (h1.trans h2.symm).trans (integral_congr_ae (ae_of_all _ fun ω => mul_comm _ _))

end ReversibleCTMC

end GatingSDP
