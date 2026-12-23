-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Proofs.Covariance
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FunProp

/-! # Moment-cone facts and worked examples

Hausdorff necessity and polynomial soundness for finite measures on `[0,1]` (Theorem 2.3(3)–(4)),
the outer example, the symmetric 4-state cycle (Theorem 2.5(1)) and pooling two-state molecules
(Corollary 2.8(2)). -/

open Matrix MeasureTheory Filter Topology
namespace GatingSDP
noncomputable section

namespace Examples

/-! ## Moments of a finite measure carried by `[0,1]` -/

section Moments

variable (μ : Measure ℝ) [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
theorem ae_carried (hμ : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) : ∀ᵐ ρ ∂μ, ρ ∈ Set.Icc (0 : ℝ) 1 :=
  mem_ae_iff.mpr hμ

/-- A continuous function is integrable against a finite measure carried by `[0,1]`. -/
theorem integrable_of_carried (hμ : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f μ := by
  have hres : μ.restrict (Set.Icc (0 : ℝ) 1) = μ :=
    Measure.restrict_eq_self_of_ae_mem (ae_carried μ hμ)
  have h : IntegrableOn f (Set.Icc (0 : ℝ) 1) μ := hf.integrableOn_Icc
  rwa [IntegrableOn, hres] at h

/-- Pointwise expansion of `g ρ (∑ xᵢ ρⁱ)²`. -/
theorem square_expand {n : ℕ} (g : ℝ → ℝ) (x : Fin n → ℝ) (ρ : ℝ) :
    g ρ * (∑ i, x i * ρ ^ (i : ℕ)) ^ 2 =
      ∑ i, ∑ j, x i * x j * (g ρ * (ρ ^ (i : ℕ) * ρ ^ (j : ℕ))) := by
  rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- A weighted moment matrix `[∫ g ρ ρⁱ ρʲ dμ]` with `g ≥ 0` on `[0,1]` is positive semidefinite. -/
theorem weighted_gram_psd (hμ : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) (g : ℝ → ℝ) (hg : Continuous g)
    (hg0 : ∀ ρ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g ρ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, A i j = ∫ ρ, g ρ * (ρ ^ (i : ℕ) * ρ ^ (j : ℕ)) ∂μ) : A.PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨IsHermitian.ext fun i j => ?_, fun x => ?_⟩
  · rw [star_trivial, hA, hA]
    congr 1
    funext ρ
    ring
  have hint : ∀ i j : Fin n,
      Integrable (fun ρ => x i * x j * (g ρ * (ρ ^ (i : ℕ) * ρ ^ (j : ℕ)))) μ :=
    fun i j => integrable_of_carried μ hμ (by fun_prop)
  have hform : x ⬝ᵥ (A *ᵥ x) = ∫ ρ, g ρ * (∑ i, x i * ρ ^ (i : ℕ)) ^ 2 ∂μ := by
    simp_rw [square_expand]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
    simp only [dotProduct, mulVec]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hint i j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, hA]
    ring
  rw [star_trivial, hform]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_carried μ hμ] with ρ hρ
  exact mul_nonneg (hg0 ρ hρ) (sq_nonneg _)

end Moments

/-! ## Rank-one probe matrices -/

/-- If every probe row is a multiple of `w`, the centered covariance vanishes. -/
theorem rank_one_cov {n p : Type*} [Fintype n] [Fintype p] {m k : ℕ}
    (A : Matrix n p ℝ) (w u : n → ℝ) (w' u' : p → ℝ) (J : ℝ) (c : Fin m → ℝ) (c' : Fin k → ℝ)
    (hA : A *ᵥ w' = u) (hJ : w ⬝ᵥ u = J) (hJ' : w' ⬝ᵥ u' = J) (h0 : J ≠ 0) :
    J⁻¹ • (vecMulVec c w * A * (vecMulVec c' w')ᵀ) -
      vecMulVec (J⁻¹ • (vecMulVec c w *ᵥ u)) (J⁻¹ • (vecMulVec c' w' *ᵥ u')) = 0 := by
  rw [transpose_vecMulVec, Matrix.mul_assoc, mul_vecMulVec, hA, vecMulVec_mul_vecMulVec,
    outer_apply, outer_apply, hJ, hJ']
  simp only [inv_smul_smul₀ h0, vecMulVec_smul, sub_self]

/-- The mean of a rank-one probe matrix is its row-scaling vector. -/
theorem rank_one_mean {n : Type*} [Fintype n] {m : ℕ} (w u : n → ℝ) (J : ℝ) (c : Fin m → ℝ)
    (hJ : w ⬝ᵥ u = J) (h0 : J ≠ 0) : J⁻¹ • (vecMulVec c w *ᵥ u) = c := by
  rw [outer_apply, hJ, inv_smul_smul₀ h0]

/-- If `D a = −κ a` and `−D ≻ 0`, then `(κ a)ᵀ (σ I − D)⁻¹ = κ (σ + κ)⁻¹ aᵀ` for `σ ≥ 0`. -/
theorem probe_row {n : Type*} [Fintype n] [DecidableEq n] (D : Matrix n n ℝ) (hD : (-D).PosDef)
    (a : n → ℝ) (κ σ : ℝ) (hκ : 0 < κ) (hσ : 0 ≤ σ) (hDa : D *ᵥ a = -(κ • a)) :
    (κ • a) ᵥ* (σ • (1 : Matrix n n ℝ) - D)⁻¹ = (κ * (σ + κ)⁻¹) • a := by
  have hsym : Dᵀ = D := by
    have h : (-D)ᴴ = -D := hD.isHermitian
    rwa [conjTranspose_eq_transpose_of_trivial, transpose_neg, neg_inj] at h
  have hpd : (σ • (1 : Matrix n n ℝ) - D).PosDef := by
    rw [sub_eq_add_neg]
    exact PosDef.posSemidef_add (PosSemidef.one.smul hσ) hD
  have hunit : IsUnit (σ • (1 : Matrix n n ℝ) - D).det :=
    (isUnit_iff_isUnit_det _).mp hpd.isUnit
  have heig : a ᵥ* (σ • (1 : Matrix n n ℝ) - D) = (σ + κ) • a := by
    rw [vecMul_sub, vecMul_smul, vecMul_one, ← mulVec_transpose, hsym, hDa, sub_neg_eq_add,
      add_smul]
  have hne : σ + κ ≠ 0 := (by linarith : 0 < σ + κ).ne'
  have ha : a = (σ + κ)⁻¹ • (a ᵥ* (σ • (1 : Matrix n n ℝ) - D)) := by
    rw [heig, smul_smul, inv_mul_cancel₀ hne, one_smul]
  conv_lhs => rw [ha]
  rw [smul_vecMul, smul_vecMul, vecMul_vecMul, mul_nonsing_inv _ hunit, vecMul_one, smul_smul]

/-! ## Chains whose boundary flux is proportional to `Π^{1/2} 𝟙` -/

section Chain

variable {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C]

omit [DecidableEq O] [DecidableEq C] in
/-- With uniform `π`, the symmetrized generator is the generator itself. -/
theorem S_eq_Q (X : ReversibleCTMC O C) (p : ℝ) (hp : ∀ i, X.pi i = p) : X.S = X.Q := by
  ext i j
  have h : X.sqrtPi i = X.sqrtPi j := by simp only [ReversibleCTMC.sqrtPi, hp]
  simp only [ReversibleCTMC.S, of_apply]
  rw [h, mul_div_cancel_left₀ _ (X.sqrt_pos j).ne']

omit [DecidableEq C] in
theorem KCC_flux [Nonempty C] (X : ReversibleCTMC O C) : X.KCC *ᵥ X.aC = X.uC := by
  rw [ReversibleCTMC.KCC, ← mulVec_mulVec, ← mulVec_mulVec, ← ReversibleCTMC.uO, X.inv_open]
  rfl

omit [DecidableEq C] in
theorem VO_rank_one [Nonempty C] (X : ReversibleCTMC O C) (κ : ℝ) (hκ : 0 < κ)
    (hu : X.uO = κ • X.aO) {m : ℕ} (s : Fin m → ℝ) (hs : ∀ a, 0 ≤ s a) :
    X.VO s = vecMulVec (fun a => κ * (s a + κ)⁻¹) X.aO := by
  have hDa : X.SOO *ᵥ X.aO = -(κ • X.aO) := by rw [← hu, X.uO_eq, neg_neg]
  ext a o
  simp only [ReversibleCTMC.VO, of_apply]
  rw [hu, probe_row X.SOO X.open_pd X.aO κ (s a) hκ (hs a) hDa]
  simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul]

omit [DecidableEq O] in
theorem VC_rank_one [Nonempty O] (X : ReversibleCTMC O C) (κ : ℝ) (hκ : 0 < κ)
    (hu : X.uC = κ • X.aC) {m : ℕ} (s : Fin m → ℝ) (hs : ∀ a, 0 ≤ s a) :
    X.VC s = vecMulVec (fun a => κ * (s a + κ)⁻¹) X.aC := by
  have hDa : X.SCC *ᵥ X.aC = -(κ • X.aC) := by rw [← hu, X.uC_eq, neg_neg]
  ext a o
  simp only [ReversibleCTMC.VC, of_apply]
  rw [hu, probe_row X.SCC X.closed_pd X.aC κ (s a) hκ (hs a) hDa]
  simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul]

/-- `u_O ∝ Π_O^{1/2} 𝟙_O` forces zero open-open covariance; the mean is `κ / (s_a + κ)`. -/
theorem covOO_zero [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) (κ : ℝ) (hκ : 0 < κ)
    (hu : X.uO = κ • X.aO) {m : ℕ} (s : Fin m → ℝ) (hs : ∀ a, 0 ≤ s a) :
    X.covOO (X.VO s) = 0 ∧ X.muO (X.VO s) = fun a => κ * (s a + κ)⁻¹ := by
  rw [VO_rank_one X κ hκ hu s hs]
  exact ⟨rank_one_cov X.KOO X.aO X.uO X.aO X.uO X.J _ _ X.KOO_flux X.J_eq.symm X.J_eq.symm
      X.J_pos.ne', rank_one_mean X.aO X.uO X.J _ X.J_eq.symm X.J_pos.ne'⟩

omit [DecidableEq O] in
/-- Zero covariance means the Gram matrix is the outer square of the mean. -/
theorem gram_of_cov_zero (X : ReversibleCTMC O C) {m : ℕ} (V : Matrix (Fin m) O ℝ)
    (h : X.covOO V = 0) : X.GOO V = vecMulVec (X.muO V) (X.muO V) := by
  rw [← sub_eq_zero]
  exact h

end Chain

/-! ## The symmetric 4-state cycle -/

theorem cycle4Q_symm (i j : Fin 2 ⊕ Fin 2) : cycle4Q i j = cycle4Q j i := by
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;> simp [cycle4Q]

theorem cycle4Q_irred (i j : Fin 2 ⊕ Fin 2) :
    Relation.ReflTransGen (fun a b => 0 < cycle4Q a b) i j := by
  have e : ∀ a b, 0 < cycle4Q a b → Relation.ReflTransGen (fun a b => 0 < cycle4Q a b) a b :=
    fun a b h => .single h
  -- every state reaches `O₀` and is reached from it; the far closed state goes through `C₀`
  have hub : ∀ v, Relation.ReflTransGen (fun a b => 0 < cycle4Q a b) v (.inl 0) ∧
      Relation.ReflTransGen (fun a b => 0 < cycle4Q a b) (.inl 0) v := by
    intro v
    rcases v with v | v <;> fin_cases v
    · exact ⟨.refl, .refl⟩
    · exact ⟨e _ _ (by simp [cycle4Q]), e _ _ (by simp [cycle4Q])⟩
    · exact ⟨e _ _ (by simp [cycle4Q]), e _ _ (by simp [cycle4Q])⟩
    · exact ⟨(e _ (.inr 0) (by simp [cycle4Q])).trans (e _ _ (by simp [cycle4Q])),
        (e _ (.inr 0) (by simp [cycle4Q])).trans (e _ _ (by simp [cycle4Q]))⟩
  exact (hub i).1.trans (hub j).2

/-- The cycle as a reversible chain with uniform `π = 1/4`. -/
def cycleChain : ReversibleCTMC (Fin 2) (Fin 2) where
  Q := cycle4Q
  pi := fun _ => 1 / 4
  offDiag_nonneg := by
    intro i j hij
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp_all [cycle4Q]
  rowSum_zero := by
    intro i
    rcases i with i | i <;> fin_cases i <;>
      norm_num [cycle4Q, Fintype.sum_sum_type, Fin.sum_univ_two]
  pi_pos := fun _ => by norm_num
  pi_sum_one := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  detailedBalance := fun i j => by rw [cycle4Q_symm i j]
  irreducible := cycle4Q_irred

theorem cycle_S : cycleChain.S = cycle4Q := S_eq_Q cycleChain (1 / 4) fun _ => rfl

theorem cycle_QOC : cycleChain.QOC = 1 := toBlocks_fromBlocks₁₂ _ _ _ _

theorem cycle_rank : cycleChain.gatewayRank = 2 := by
  rw [ReversibleCTMC.gatewayRank, cycle_QOC, rank_one, Fintype.card_fin]

theorem cycle_uO : cycleChain.uO = (1 : ℝ) • cycleChain.aO := by
  have hSOC : cycleChain.SOC = 1 := by
    rw [ReversibleCTMC.SOC, cycle_S]
    exact toBlocks_fromBlocks₁₂ _ _ _ _
  rw [one_smul, ReversibleCTMC.uO, hSOC, one_mulVec]
  rfl

theorem cycle_uC : cycleChain.uC = (1 : ℝ) • cycleChain.aC := by
  have hSCO : cycleChain.SCO = 1 := by
    rw [ReversibleCTMC.SCO, cycle_S]
    exact toBlocks_fromBlocks₂₁ _ _ _ _
  rw [one_smul, ReversibleCTMC.uC, hSCO, one_mulVec]
  rfl

/-! ## Two-state molecules -/

/-- The two-state chain `O ⇄ C` with both rates `r` and `π = (1/2, 1/2)`. -/
def twoState (r : ℝ) (hr : 0 < r) : ReversibleCTMC (Fin 1) (Fin 1) where
  Q := Matrix.of fun i j => if i = j then -r else r
  pi := fun _ => 1 / 2
  offDiag_nonneg := fun i j h => by simp [h, hr.le]
  rowSum_zero := fun i => by
    rcases i with i | i <;> obtain rfl : i = 0 := Subsingleton.elim i 0 <;>
      simp [Fintype.sum_sum_type]
  pi_pos := fun _ => by norm_num
  pi_sum_one := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  detailedBalance := fun i j => by
    by_cases h : i = j
    · subst h
      rfl
    · simp [h, Ne.symm h]
  irreducible := fun i j => by
    by_cases h : i = j
    · subst h
      exact .refl
    · exact .single (by simp [h, hr])

theorem twoState_rank (r : ℝ) (hr : 0 < r) : (twoState r hr).gatewayRank = 1 := by
  have hle : (twoState r hr).gatewayRank ≤ 1 :=
    (twoState r hr).QOC.rank_le_card_width.trans (by simp)
  have hne : (twoState r hr).gatewayRank ≠ 0 := by
    intro h0
    have h := congrFun (congrFun (matrix_zero_of_rank_zero (twoState r hr).QOC h0) 0) 0
    have hr0 : r = 0 := by
      simpa [ReversibleCTMC.QOC, twoState, toBlocks₁₂] using h
    exact hr.ne' hr0
  omega

theorem twoState_uO (r : ℝ) (hr : 0 < r) : (twoState r hr).uO = r • (twoState r hr).aO := by
  have hSOC : (twoState r hr).SOC = of fun _ _ => r := by
    rw [ReversibleCTMC.SOC, S_eq_Q (twoState r hr) (1 / 2) fun _ => rfl]
    ext o c
    simp [toBlocks₁₂, twoState]
  rw [ReversibleCTMC.uO, hSOC]
  funext o
  simp [mulVec, dotProduct, ReversibleCTMC.aC, ReversibleCTMC.aO, ReversibleCTMC.sqrtPi, twoState]

end Examples

/-! ## Targets -/

public theorem thm_2_3_3_necessity_proof (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (d : ℕ) : HausdorffLMI (fun k => ∫ ρ, ρ ^ k ∂μ) d := by
  have hpow : ∀ k : ℕ, Integrable (fun ρ : ℝ => ρ ^ k) μ :=
    fun k => Examples.integrable_of_carried μ hμ (continuous_pow k)
  have hdiff : ∀ k : ℕ, (∫ ρ, ρ ^ k ∂μ) - ∫ ρ, ρ ^ (k + 1) ∂μ = ∫ ρ, (ρ ^ k - ρ ^ (k + 1)) ∂μ :=
    fun k => (integral_sub (hpow k) (hpow (k + 1))).symm
  refine ⟨fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩
  · refine Examples.weighted_gram_psd μ hμ (fun _ => 1) continuous_const
      (fun _ _ => zero_le_one) _ fun i j => ?_
    simp only [hankel0, of_apply]
    congr 1
    funext ρ
    ring
  · refine Examples.weighted_gram_psd μ hμ (fun ρ => ρ * (1 - ρ)) (by fun_prop)
      (fun ρ hρ => mul_nonneg hρ.1 (sub_nonneg.mpr hρ.2)) _ fun i j => ?_
    simp only [hankelL, of_apply]
    rw [show (i : ℕ) + j + 2 = (i : ℕ) + j + 1 + 1 by ring, hdiff]
    congr 1
    funext ρ
    ring
  · refine Examples.weighted_gram_psd μ hμ (fun ρ => ρ) continuous_id
      (fun ρ hρ => hρ.1) _ fun i j => ?_
    simp only [hankel1, of_apply]
    congr 1
    funext ρ
    ring
  · refine Examples.weighted_gram_psd μ hμ (fun ρ => 1 - ρ) (by fun_prop)
      (fun ρ hρ => sub_nonneg.mpr hρ.2) _ fun i j => ?_
    simp only [hankelD, of_apply]
    rw [hdiff]
    congr 1
    funext ρ
    ring

public theorem thm_2_3_4_sound_proof (d : ℕ) (y : ℕ → ℝ)
    (hy : ∀ ρ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ∑ k ∈ Finset.range (d + 1), y k * ρ ^ k)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    0 ≤ ∑ k ∈ Finset.range (d + 1), y k * ∫ ρ, ρ ^ k ∂μ := by
  have hint : ∀ k ∈ Finset.range (d + 1), Integrable (fun ρ : ℝ => y k * ρ ^ k) μ :=
    fun k _ => Examples.integrable_of_carried μ hμ (by fun_prop)
  have he : ∑ k ∈ Finset.range (d + 1), y k * ∫ ρ, ρ ^ k ∂μ =
      ∫ ρ, ∑ k ∈ Finset.range (d + 1), y k * ρ ^ k ∂μ := by
    rw [integral_finsetSum _ hint]
    exact Finset.sum_congr rfl fun k _ => (integral_const_mul _ _).symm
  rw [he]
  refine integral_nonneg_of_ae ?_
  filter_upwards [Examples.ae_carried μ hμ] with ρ hρ
  exact hy ρ hρ

public theorem thm_2_3_3_outer_example_proof :
    (∀ d : ℕ, HausdorffLMI (fun _ => 1 / 10) d) ∧
    (∀ d : ℕ, d ≤ 9 → ∑ k ∈ Finset.range (d + 1), (1 / 10 : ℝ) ≤ 1) ∧
    ∀ (n : ℕ) (ρ w : Fin n → ℝ), (∀ a, 0 < ρ a ∧ ρ a < 1) → (∀ a, 0 ≤ w a) →
      ¬ ∀ k : ℕ, k ≤ 1 → (1 / 10 : ℝ) = ∑ a, w a * ρ a ^ k := by
  refine ⟨fun d => ?_, fun d hd => ?_, fun n ρ w hρ hw hall => ?_⟩
  · have hm : (fun k : ℕ => ∫ ρ, ρ ^ k ∂((1 / 10 : NNReal) • Measure.dirac (1 : ℝ))) =
        fun _ => (1 / 10 : ℝ) := by
      funext k
      rw [integral_smul_nnreal_measure, integral_dirac]
      simp [NNReal.smul_def]
    have hμ : ((1 / 10 : NNReal) • Measure.dirac (1 : ℝ)) (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
      simp
    rw [← hm]
    exact thm_2_3_3_necessity_proof _ hμ d
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h9 : (d : ℝ) ≤ 9 := by exact_mod_cast hd
    push_cast
    linarith
  · -- The entries `k = 0, 1` give `∑ w = ∑ w ρ = 1/10`, so `∑ w (1 - ρ) = 0` with nonnegative
    -- terms and `1 - ρ > 0`: every weight vanishes, contradicting `∑ w = 1/10`.
    have h0 : (1 / 10 : ℝ) = ∑ a, w a * ρ a ^ 0 := hall 0 (by norm_num)
    have h1 : (1 / 10 : ℝ) = ∑ a, w a * ρ a ^ 1 := hall 1 le_rfl
    simp only [pow_zero, mul_one, pow_one] at h0 h1
    have hsum : ∑ a, w a * (1 - ρ a) = 0 := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
      linarith
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      mul_nonneg (hw a) (sub_nonneg.mpr (hρ a).2.le)).mp hsum
    have hw0 : ∀ a, w a = 0 := fun a => by
      rcases mul_eq_zero.mp (hterm a (Finset.mem_univ a)) with h | h
      · exact h
      · exfalso
        linarith [(hρ a).2]
    have hz : ∑ a, w a = 0 := Finset.sum_eq_zero fun a _ => hw0 a
    linarith

public theorem cor_2_8_2_proof :
    ∃ (X1 X2 : ReversibleCTMC (Fin 1) (Fin 1)) (s : Fin 1 → ℝ), (∀ a, 0 ≤ s a) ∧
      X1.gatewayRank = 1 ∧ X2.gatewayRank = 1 ∧
      X1.covOO (X1.VO s) = 0 ∧ X2.covOO (X2.VO s) = 0 ∧
      (let G := (1 / 2 : ℝ) • X1.GOO (X1.VO s) + (1 / 2 : ℝ) • X2.GOO (X2.VO s)
       let μ := (1 / 2 : ℝ) • X1.muO (X1.VO s) + (1 / 2 : ℝ) • X2.muO (X2.VO s)
       G - vecMulVec μ μ ≠ 0) := by
  have hs : ∀ a : Fin 1, (0 : ℝ) ≤ (fun _ => 1) a := fun _ => zero_le_one
  obtain ⟨hc1, hm1⟩ := Examples.covOO_zero (Examples.twoState 1 one_pos) 1 one_pos
    (Examples.twoState_uO 1 one_pos) (fun _ => 1) hs
  obtain ⟨hc2, hm2⟩ := Examples.covOO_zero (Examples.twoState 2 two_pos) 2 two_pos
    (Examples.twoState_uO 2 two_pos) (fun _ => 1) hs
  refine ⟨Examples.twoState 1 one_pos, Examples.twoState 2 two_pos, fun _ => 1, hs,
    Examples.twoState_rank 1 one_pos, Examples.twoState_rank 2 two_pos, hc1, hc2, ?_⟩
  have hG1 := Examples.gram_of_cov_zero _ _ hc1
  have hG2 := Examples.gram_of_cov_zero _ _ hc2
  dsimp only
  rw [hG1, hG2, hm1, hm2]
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.zero_apply] at h00
  norm_num at h00

namespace ReversibleCTMC

public theorem thm_2_5_1_cycle_proof :
    ∃ X : ReversibleCTMC (Fin 2) (Fin 2), X.Q = cycle4Q ∧ X.gatewayRank = 2 ∧
      ∀ (m k : ℕ) (s : Fin m → ℝ) (s' : Fin k → ℝ), (∀ a, 0 ≤ s a) → (∀ b, 0 ≤ s' b) →
        X.covOO (X.VO s) = 0 ∧ X.covCC (X.VC s') = 0 ∧ X.covOC (X.VO s) (X.VC s') = 0 := by
  refine ⟨Examples.cycleChain, rfl, Examples.cycle_rank, fun m k s s' hs hs' => ?_⟩
  have hV := Examples.VO_rank_one Examples.cycleChain 1 one_pos Examples.cycle_uO s hs
  have hW := Examples.VC_rank_one Examples.cycleChain 1 one_pos Examples.cycle_uC s' hs'
  have hJ := Examples.cycleChain.J_pos.ne'
  refine ⟨(Examples.covOO_zero Examples.cycleChain 1 one_pos Examples.cycle_uO s hs).1, ?_, ?_⟩
  · rw [hW]
    exact Examples.rank_one_cov _ _ _ _ _ _ _ _ (Examples.KCC_flux _) (J_eq_C _).symm
      (J_eq_C _).symm hJ
  · rw [hV, hW]
    exact Examples.rank_one_cov _ _ _ _ _ _ _ _ rfl (J_eq _).symm (J_eq_C _).symm hJ

end ReversibleCTMC

end
end GatingSDP
