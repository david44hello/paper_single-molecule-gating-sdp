-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Defs.Formulas
public import GatingSDP.Proofs.Blocker
import all GatingSDP.Proofs.Blocker
public import GatingSDP.Proofs.Dwell
public import GatingSDP.Proofs.Mean
public import GatingSDP.Proofs.Covariance
public import GatingSDP.Proofs.Conditioning
public import Mathlib.Topology.Instances.Matrix

/-!
# Decay rate of the open dwell, and when the covariance stays zero
-/

@[expose] public section

namespace GatingSDP

open Matrix MeasureTheory ProbabilityTheory Asymptotics Filter Topology

universe u

namespace BlockerTail

/-! ## Quadratic forms in an eigenbasis -/

section Eigenbasis

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The change to an orthonormal eigenbasis keeps the inner product. -/
private theorem basis_dot (S : Matrix n n ℝ) (hs : (-S).PosDef) (x y : n → ℝ) :
    let U := hs.1.eigenvectorUnitary.val
    (Uᵀ *ᵥ x) ⬝ᵥ (Uᵀ *ᵥ y) = x ⬝ᵥ y := by
  intro U
  have hU : U * Uᵀ = 1 := by
    apply mul_eq_one_comm.mp
    simpa only [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hs.1.eigenvectorUnitary
  rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hU, one_mulVec]

/-- The quadratic form of `-S` is the sum of the eigenvalues times the squared coordinates. -/
private theorem quad_basis (S : Matrix n n ℝ) (hs : (-S).PosDef) (x : n → ℝ) :
    let U := hs.1.eigenvectorUnitary.val
    x ⬝ᵥ ((-S) *ᵥ x) = ∑ i, hs.1.eigenvalues i * (Uᵀ *ᵥ x) i ^ 2 := by
  intro U
  rw [← basis_dot S hs x ((-S) *ᵥ x), dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := eigen_action S hs x i
  dsimp only at h
  rw [h]
  ring

/-- If the entries of `S` off the diagonal are nonnegative, then the entrywise absolute value of an
eigenvector for the least eigenvalue of `-S` lies in the eigenspace of this eigenvalue. A positive
vector is not orthogonal to it, so it has a nonzero coordinate in this eigenspace. -/
private theorem ground_overlap (S : Matrix n n ℝ) (hs : (-S).PosDef)
    (hoff : ∀ i j, i ≠ j → 0 ≤ S i j) (a : n → ℝ) (ha : ∀ i, 0 < a i) (k : n)
    (hk : ∀ i, hs.1.eigenvalues k ≤ hs.1.eigenvalues i) :
    ∃ i, hs.1.eigenvalues i = hs.1.eigenvalues k ∧
      (hs.1.eigenvectorUnitary.valᵀ *ᵥ a) i ≠ 0 := by
  by_contra! hcon
  let U := hs.1.eigenvectorUnitary.val
  let v : n → ℝ := U *ᵥ Pi.single k 1
  let w : n → ℝ := fun i => |v i|
  have hU : Uᵀ * U = 1 := by
    simpa only [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hs.1.eigenvectorUnitary
  have hv : Uᵀ *ᵥ v = Pi.single k 1 := by
    dsimp only [v]
    rw [mulVec_mulVec, hU, one_mulVec]
  have hvv : v ⬝ᵥ v = 1 := by
    rw [← basis_dot S hs v v]
    change (Uᵀ *ᵥ v) ⬝ᵥ (Uᵀ *ᵥ v) = 1
    rw [hv]
    simp
  have hvS : v ⬝ᵥ ((-S) *ᵥ v) = hs.1.eigenvalues k := by
    rw [quad_basis S hs v]
    change ∑ i, hs.1.eigenvalues i * (Uᵀ *ᵥ v) i ^ 2 = _
    rw [hv, Finset.sum_eq_single k]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi]
    · simp
  have hww : w ⬝ᵥ w = 1 := by
    rw [← hvv]
    exact Finset.sum_congr rfl fun i _ => abs_mul_abs_self (v i)
  have hwS : w ⬝ᵥ ((-S) *ᵥ w) ≤ hs.1.eigenvalues k := by
    rw [← hvS]
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      have h := abs_mul_abs_self (v i)
      dsimp only [w]
      linear_combination (-S) i i * h
    · have h1 : v i * v j ≤ |v i| * |v j| := by
        rw [← abs_mul]
        exact le_abs_self _
      have h2 := mul_le_mul_of_nonneg_left h1 (hoff i j hij)
      dsimp only [w]
      rw [Matrix.neg_apply]
      linarith
  have hsum : ∑ i, (hs.1.eigenvalues i - hs.1.eigenvalues k) * (Uᵀ *ᵥ w) i ^ 2 ≤ 0 := by
    have h1 : ∑ i, (Uᵀ *ᵥ w) i ^ 2 = 1 := by
      rw [← hww, ← basis_dot S hs w w]
      exact Finset.sum_congr rfl fun i _ => sq _
    have h2 := quad_basis S hs w
    dsimp only at h2
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change ∑ i, hs.1.eigenvalues i * (Uᵀ *ᵥ w) i ^ 2 - _ ≤ 0
    rw [h1, mul_one, ← h2]
    linarith
  have hnn : ∀ i ∈ Finset.univ,
      0 ≤ (hs.1.eigenvalues i - hs.1.eigenvalues k) * (Uᵀ *ᵥ w) i ^ 2 :=
    fun i _ => mul_nonneg (sub_nonneg.mpr (hk i)) (sq_nonneg _)
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp
    (le_antisymm hsum (Finset.sum_nonneg hnn))
  have haw : a ⬝ᵥ w = 0 := by
    rw [← basis_dot S hs a w]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : hs.1.eigenvalues i = hs.1.eigenvalues k
    · rw [hcon i hi, zero_mul]
    · have h := (mul_eq_zero.mp (hzero i (Finset.mem_univ i))).resolve_left (sub_ne_zero.mpr hi)
      have h' : (Uᵀ *ᵥ w) i = 0 := sq_eq_zero_iff.mp h
      exact mul_eq_zero_of_right _ h'
  have hw0 : ∀ i, w i = 0 := by
    intro i
    have h := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (ha i).le (abs_nonneg (v i)))).mp haw i (Finset.mem_univ i)
    exact (mul_eq_zero.mp h).resolve_left (ha i).ne'
  rw [funext hw0] at hww
  simp [dotProduct] at hww

end Eigenbasis

/-! ## The decay rate of the open dwell of one chain -/

/-- A positive function between two multiples of `e^{-l t}` has the decay rate `l`. -/
private theorem log_rate (f : ℝ → ℝ) (l K : ℝ) (hK : 0 < K)
    (hlo : ∀ t, K * Real.exp (-l * t) ≤ f t)
    (hhi : ∀ t, 0 ≤ t → f t ≤ Real.exp (-l * t)) :
    Tendsto (fun t => -Real.log (f t) / t) atTop (𝓝 l) := by
  have hup : Tendsto (fun t : ℝ => l + -Real.log K / t) atTop (𝓝 l) := by
    simpa using (tendsto_const_nhds (x := l)).add
      (tendsto_const_nhds.div_atTop (tendsto_id (α := ℝ)) : Tendsto (fun t : ℝ =>
        -Real.log K / t) atTop (𝓝 0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with t ht
    have hpos : 0 < f t := (mul_pos hK (Real.exp_pos _)).trans_le (hlo t)
    have h := Real.log_le_log hpos (hhi t ht.le)
    rw [Real.log_exp] at h
    rw [le_div_iff₀ ht]
    linarith
  · filter_upwards [eventually_gt_atTop 0] with t ht
    have h := Real.log_le_log (mul_pos hK (Real.exp_pos _)) (hlo t)
    rw [Real.log_mul hK.ne' (Real.exp_pos _).ne', Real.log_exp] at h
    rw [div_le_iff₀ ht, add_mul, div_mul_cancel₀ _ ht.ne']
    linarith

variable {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C]

omit [DecidableEq C] in
/-- The survival function of the open dwell in the eigenbasis of `-S_OO`. -/
private theorem surv_basis [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) (t : ℝ) :
    X.survO t = ∑ i, X.J⁻¹ * (X.open_pd.1.eigenvalues i *
      (X.open_pd.1.eigenvectorUnitary.valᵀ *ᵥ X.aO) i ^ 2) *
        Real.exp (-X.open_pd.1.eigenvalues i * t) := by
  have hret : X.retO t ⬝ᵥ X.uO = X.aO ⬝ᵥ (NormedSpace.exp (t • X.SOO) *ᵥ X.uO) := by
    rw [ReversibleCTMC.retO, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose,
      transpose_nonsing_inv, real_symm X.open_pd.posSemidef, X.inv_open]
  rw [X.survival_ret, hret, exp_bilinear X.SOO X.open_pd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := eigen_action X.SOO X.open_pd X.aO i
  dsimp only at h
  rw [X.uO_flux] at h
  rw [h]
  ring

omit [DecidableEq C] in
/-- For every chain the least negated eigenvalue of `S_OO` is positive, and it is the decay rate of
the open dwell. -/
private theorem decay [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) :
    ∃ l : ℝ, 0 < l ∧ IsLeast {l : ℝ | -l ∈ spectrum ℝ X.SOO} l ∧
      Tendsto (fun t => -Real.log (X.survO t) / t) atTop (𝓝 l) := by
  obtain ⟨k, hk⟩ := Finite.exists_min X.open_pd.1.eigenvalues
  have hspec : ∀ l : ℝ, -l ∈ spectrum ℝ X.SOO ↔ ∃ i, X.open_pd.1.eigenvalues i = l := by
    intro l
    rw [← Set.mem_range, ← X.open_pd.1.spectrum_real_eq_range_eigenvalues, ← spectrum.neg_eq,
      Set.mem_neg]
  have hoff : ∀ i j, i ≠ j → 0 ≤ X.SOO i j := fun i j hij =>
    div_nonneg (mul_nonneg (X.sqrt_pos _).le
      (X.offDiag_nonneg _ _ fun h => hij (Sum.inl.inj h))) (X.sqrt_pos _).le
  obtain ⟨p, hp, hpa⟩ := ground_overlap X.SOO X.open_pd hoff X.aO
    (fun i => X.sqrt_pos (Sum.inl i)) k hk
  have hJ := inv_pos.mpr X.J_pos
  have hr := X.open_pd.eigenvalues_pos
  have hw : ∀ i, 0 ≤ X.J⁻¹ * (X.open_pd.1.eigenvalues i *
      (X.open_pd.1.eigenvectorUnitary.valᵀ *ᵥ X.aO) i ^ 2) := fun i =>
    mul_nonneg hJ.le (mul_nonneg (hr i).le (sq_nonneg _))
  have hone : ∑ i, X.J⁻¹ * (X.open_pd.1.eigenvalues i *
      (X.open_pd.1.eigenvectorUnitary.valᵀ *ᵥ X.aO) i ^ 2) = 1 := by
    have h := quad_basis X.SOO X.open_pd X.aO
    dsimp only at h
    rw [← Finset.mul_sum, ← h, X.uO_flux, ← X.J_eq, inv_mul_cancel₀ X.J_pos.ne']
  refine ⟨X.open_pd.1.eigenvalues k, hr k, ⟨(hspec _).mpr ⟨k, rfl⟩, ?_⟩,
    log_rate _ _ (X.J⁻¹ * (X.open_pd.1.eigenvalues p *
      (X.open_pd.1.eigenvectorUnitary.valᵀ *ᵥ X.aO) p ^ 2))
      (mul_pos hJ (mul_pos (hr p) (pow_pos (abs_pos.mpr hpa) 2 |>.trans_eq (sq_abs _)))) ?_ ?_⟩
  · intro l hl
    obtain ⟨i, rfl⟩ := (hspec l).mp hl
    exact hk i
  · intro t
    rw [surv_basis X t, ← hp]
    exact Finset.single_le_sum (f := fun i => X.J⁻¹ * (X.open_pd.1.eigenvalues i *
      (X.open_pd.1.eigenvectorUnitary.valᵀ *ᵥ X.aO) i ^ 2) *
        Real.exp (-X.open_pd.1.eigenvalues i * t))
      (fun i _ => mul_nonneg (hw i) (Real.exp_pos _).le) (Finset.mem_univ p)
  · intro t ht
    rw [surv_basis X t, ← one_mul (Real.exp _), ← hone, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hw i)
    have := mul_le_mul_of_nonneg_right (hk i) ht
    linarith

/-! ## A vanishing covariance -/

/-- If the covariance vanishes for all probes, then the centered kernel sends the boundary flux
vector to zero: `u_O` is the limit of the scaled probe rows `s u_Oᵀ (s - S_OO)⁻¹` as `s → ∞`. -/
private theorem centered_flux [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C)
    (h0 : ∀ (m : ℕ) (s : Fin m → ℝ), (∀ a, 0 ≤ s a) → X.covOO (X.VO s) = 0) :
    X.KOO *ᵥ X.uO = (X.J⁻¹ * (X.uO ⬝ᵥ X.uO)) • X.uO := by
  let N := X.KOO - X.J⁻¹ • vecMulVec (X.KOO *ᵥ X.aO) (X.KOO *ᵥ X.aO)
  have hN : N.PosSemidef := centered_psd X.KOO X.aO X.J X.KOO_psd X.J_pos
    (by rw [X.KOO_flux, ← X.J_eq])
  have hrow : ∀ s : ℝ, 0 ≤ s → N *ᵥ (X.uO ᵥ* (s • (1 : Matrix O O ℝ) - X.SOO)⁻¹) = 0 := by
    intro s hs
    have h := h0 1 (fun _ => s) fun _ => hs
    rw [(X.covariance_bounds _).1] at h
    have h1 := (smul_eq_zero.mp h).resolve_left (inv_pos.mpr X.J_pos).ne'
    have h2 := congrFun (congrFun h1 0) 0
    rw [← hN.dotProduct_mulVec_zero_iff, star_trivial, dotProduct_mulVec]
    exact h2
  let f : ℝ → O → ℝ := fun e =>
    N *ᵥ (X.uO ᵥ* ((1 : Matrix O O ℝ) - e • X.SOO).adjugate)
  have hf : Continuous f := by
    dsimp only [f]
    fun_prop
  have hpos : ∀ e : ℝ, 0 < e → f e = 0 := by
    intro e he
    have hu := probe_invertible X.SOO X.open_pd e⁻¹ (inv_pos.mpr he).le
    have hB : (1 : Matrix O O ℝ) - e • X.SOO = e • (e⁻¹ • (1 : Matrix O O ℝ) - X.SOO) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ he.ne', one_smul]
    have hadj : ((1 : Matrix O O ℝ) - e • X.SOO).adjugate =
        (e ^ (Fintype.card O - 1) * (e⁻¹ • (1 : Matrix O O ℝ) - X.SOO).det) •
          (e⁻¹ • (1 : Matrix O O ℝ) - X.SOO)⁻¹ := by
      rw [hB, adjugate_smul, inv_def, smul_smul, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]
    dsimp only [f]
    rw [hadj, vecMul_smul, mulVec_smul, hrow _ (inv_pos.mpr he).le, smul_zero]
  have hzero : f 0 = 0 := by
    have hcl : IsClosed {e | f e = 0} := isClosed_eq hf continuous_const
    have hsub : closure (Set.Ioi (0 : ℝ)) ⊆ {e | f e = 0} :=
      closure_minimal (fun e he => hpos e he) hcl
    rw [closure_Ioi] at hsub
    exact hsub (Set.mem_Ici.mpr le_rfl)
  have hz : N *ᵥ X.uO = 0 := by
    simpa only [f, zero_smul, sub_zero, adjugate_one, vecMul_one] using hzero
  have he : N *ᵥ X.uO = X.KOO *ᵥ X.uO - (X.J⁻¹ * (X.uO ⬝ᵥ X.uO)) • X.uO := by
    dsimp only [N]
    rw [sub_mulVec, smul_mulVec, X.KOO_flux, vecMulVec_mulVec, op_smul_eq_smul, smul_smul]
  exact sub_eq_zero.mp (he.symm.trans hz)

/-- The algebraic core. Let `K` be positive semidefinite with `K a = u`, `k > 0`, and let the kernel
`K + (k/|a|²) a aᵀ`, centered at `u + k a`, send `u + k a` to zero. Then `u` is a multiple of `a`:
otherwise the form of `K` is negative on a combination of `a` and `u`. -/
private theorem parallel_of_kernel {n : Type*} [Fintype n] (K : Matrix n n ℝ) (hK : K.PosSemidef)
    (a u : n → ℝ) (k : ℝ) (hk : 0 < k) (ha : 0 < a ⬝ᵥ a) (hau : 0 < a ⬝ᵥ u) (hKa : K *ᵥ a = u)
    (hKu : K *ᵥ (u + k • a) + (k / (a ⬝ᵥ a) * (a ⬝ᵥ (u + k • a))) • a =
      ((a ⬝ᵥ (u + k • a))⁻¹ * ((u + k • a) ⬝ᵥ (u + k • a))) • (u + k • a)) :
    ∃ κ : ℝ, u = κ • a := by
  obtain ⟨A, hA⟩ : ∃ A, A = a ⬝ᵥ a := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = a ⬝ᵥ u := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = u ⬝ᵥ u := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = u ⬝ᵥ (K *ᵥ u) := ⟨_, rfl⟩
  have hua : u ⬝ᵥ a = J := by rw [dotProduct_comm, hJ]
  have haKu : a ⬝ᵥ (K *ᵥ u) = B := by
    rw [dotProduct_mulVec, ← mulVec_transpose, real_symm hK, hKa, hB]
  rw [← hA] at ha
  rw [← hJ] at hau
  have hD : 0 < J + k * A := add_pos hau (mul_pos hk ha)
  -- the inner product of the relation with `u`
  have hrel := congrArg (fun y => u ⬝ᵥ y) hKu
  simp only [mulVec_add, mulVec_smul, hKa, dotProduct_add, dotProduct_smul, add_dotProduct,
    smul_dotProduct, smul_eq_mul, hua, ← hJ, ← hA, ← hB, ← hG] at hrel
  -- the form of `K` at `J u - B a`
  have hform := hK.dotProduct_mulVec_nonneg (J • u - B • a)
  rw [star_trivial] at hform
  simp only [mulVec_sub, mulVec_smul, hKa, dotProduct_sub, dotProduct_smul, sub_dotProduct,
    smul_dotProduct, smul_eq_mul, haKu, ← hJ, ← hB, ← hG] at hform
  have hG' : A * (J + k * A) * (J * G - B ^ 2) = -(k * (B * A - J ^ 2) ^ 2) := by
    field_simp at hrel
    linear_combination J * hrel
  have hge : 0 ≤ J * G - B ^ 2 := by
    have : 0 ≤ J * (J * G - B ^ 2) := by linarith
    exact nonneg_of_mul_nonneg_right this hau
  have hsq : (B * A - J ^ 2) ^ 2 = 0 := by
    have h1 := mul_nonneg (mul_pos ha hD).le hge
    rw [hG'] at h1
    have h2 : k * (B * A - J ^ 2) ^ 2 = 0 :=
      le_antisymm (by linarith) (mul_nonneg hk.le (sq_nonneg _))
    exact (mul_eq_zero.mp h2).resolve_left hk.ne'
  have hBA : B * A - J ^ 2 = 0 := sq_eq_zero_iff.mp hsq
  refine ⟨J / A, sub_eq_zero.mp (dotProduct_self_eq_zero.mp ?_)⟩
  simp only [dotProduct_sub, dotProduct_smul, sub_dotProduct, smul_dotProduct, smul_eq_mul, hua,
    ← hJ, ← hA, ← hB]
  field_simp
  linear_combination hBA

/-! ## The kernel of the blocked chain -/

/-- The blocked state adds the rank-one term `(k_on/|a_O|²) a_O a_Oᵀ` to the kernel
`S_OC (−S_CC)⁻¹ S_CO`. -/
private theorem kernel_blocker [Nonempty O] (X0 : ReversibleCTMC O C) (kon c : ℝ)
    (hkon : 0 < kon) (hc : 0 < c) (XL : ReversibleCTMC O (C ⊕ Unit))
    (hQ : XL.Q = blockerQ X0.Q kon (fun o => c * X0.pi (Sum.inl o))) (ρ : ℝ) (hρ : 0 < ρ)
    (hpi : ∀ i, XL.pi i = ρ * Blocker.bvec X0 kon c i) :
    XL.KOO = X0.KOO + (kon / (X0.aO ⬝ᵥ X0.aO)) • vecMulVec X0.aO X0.aO := by
  have hr : 0 < Real.sqrt ρ := Real.sqrt_pos.2 hρ
  have hb : 0 < Real.sqrt (kon / c) := Real.sqrt_pos.2 (div_pos hkon hc)
  have hpa : ∑ o, X0.pi (Sum.inl o) = X0.aO ⬝ᵥ X0.aO :=
    Finset.sum_congr rfl fun o _ => (X0.sqrt_sq (Sum.inl o)).symm.trans (sq _)
  have hA : 0 < X0.aO ⬝ᵥ X0.aO := by
    rw [← hpa]
    exact Finset.sum_pos (fun o _ => X0.pi_pos _) Finset.univ_nonempty
  have hOC : XL.SOC = Matrix.fromCols X0.SOC
      (Matrix.of fun o (_ : Unit) => kon / Real.sqrt (kon / c) * X0.aO o) := by
    ext o j
    have ha := (X0.sqrt_pos (Sum.inl o)).ne'
    rcases j with c' | u
    · simp only [ReversibleCTMC.SOC, ReversibleCTMC.S, ReversibleCTMC.sqrtPi, toBlocks₁₂, of_apply,
        fromCols_apply_inl, hQ, hpi, Blocker.bvec, blockerQ, Real.sqrt_mul hρ.le]
      rw [mul_assoc, mul_div_mul_left _ _ hr.ne']
    · simp only [ReversibleCTMC.SOC, ReversibleCTMC.S, ReversibleCTMC.sqrtPi, toBlocks₁₂, of_apply,
        fromCols_apply_inr, hQ, hpi, Blocker.bvec, blockerQ, Real.sqrt_mul hρ.le,
        ReversibleCTMC.aO]
      rw [mul_assoc, mul_div_mul_left _ _ hr.ne']
      ring
  have hCC : -XL.SCC = Matrix.fromBlocks (-X0.SCC) 0 0
      (Matrix.of fun (_ _ : Unit) => c * (X0.aO ⬝ᵥ X0.aO)) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp only [ReversibleCTMC.SCC, ReversibleCTMC.S, ReversibleCTMC.sqrtPi, toBlocks₂₂, of_apply,
        fromBlocks_apply₁₁, Matrix.neg_apply, hQ, hpi, Blocker.bvec, blockerQ, Real.sqrt_mul hρ.le]
      rw [mul_assoc, mul_div_mul_left _ _ hr.ne']
    · simp [ReversibleCTMC.SCC, ReversibleCTMC.S, toBlocks₂₂, hQ, blockerQ]
    · simp [ReversibleCTMC.SCC, ReversibleCTMC.S, toBlocks₂₂, hQ, blockerQ]
    · have hs := (XL.sqrt_pos (Sum.inr (Sum.inr i))).ne'
      simp only [ReversibleCTMC.SCC, ReversibleCTMC.S, toBlocks₂₂, of_apply,
        fromBlocks_apply₂₂, Matrix.neg_apply, hQ, blockerQ]
      rw [mul_div_assoc, mul_comm, div_mul_cancel₀ _ hs, neg_neg, ← Finset.mul_sum, hpa]
  have hinv : (-XL.SCC)⁻¹ = Matrix.fromBlocks (-X0.SCC)⁻¹ 0 0
      (Matrix.of fun (_ _ : Unit) => (c * (X0.aO ⬝ᵥ X0.aO))⁻¹) := by
    apply inv_eq_right_inv
    have h1 : -X0.SCC * (-X0.SCC)⁻¹ = 1 := Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp X0.closed_pd.isUnit)
    have h2 : (Matrix.of fun (_ _ : Unit) => c * (X0.aO ⬝ᵥ X0.aO)) *
        (Matrix.of fun (_ _ : Unit) => (c * (X0.aO ⬝ᵥ X0.aO))⁻¹) = 1 := by
      ext i j
      simp only [mul_apply, of_apply, Finset.univ_unique, Finset.sum_singleton]
      rw [mul_inv_cancel₀ (mul_pos hc hA).ne', Subsingleton.elim i j, one_apply_eq]
    rw [hCC, fromBlocks_multiply, h1, h2]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, fromBlocks_one]
  have hsq : Real.sqrt (kon / c) ^ 2 = kon / c := Real.sq_sqrt (div_pos hkon hc).le
  rw [ReversibleCTMC.KOO, ReversibleCTMC.KOO, XL.SCO_eq, X0.SCO_eq, hinv, hOC,
    transpose_fromCols, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp only [Matrix.mul_zero, add_zero, zero_add]
  congr 1
  ext o o'
  simp only [mul_apply, of_apply, transpose_apply, Finset.univ_unique, Finset.sum_singleton,
    Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  have hA' := hA.ne'
  have hb' := hb.ne'
  have hsq' : Real.sqrt (kon / c) ^ 2 * c = kon := by rw [hsq, div_mul_cancel₀ _ hc.ne']
  field_simp
  linear_combination (-(X0.aO o * X0.aO o')) * hsq'

/-- One direction of the equivalence: if the covariance of the blocked chain vanishes for all
probes, then `u_O` is a multiple of `a_O` in the apo chain. -/
private theorem parallel_of_cov_zero [Nonempty O] [Nonempty C] (X0 : ReversibleCTMC O C)
    (kon c : ℝ) (hkon : 0 < kon) (hc : 0 < c) (XL : ReversibleCTMC O (C ⊕ Unit))
    (hQ : XL.Q = blockerQ X0.Q kon (fun o => c * X0.pi (Sum.inl o)))
    (h0 : ∀ (m : ℕ) (s : Fin m → ℝ), (∀ a, 0 ≤ s a) → XL.covOO (XL.VO s) = 0) :
    ∃ κ : ℝ, X0.uO = κ • X0.aO := by
  obtain ⟨ρ, hρ, -, hpi⟩ := Blocker.blocker_pi X0 kon c hc XL hQ
  have hSOO := Blocker.SOO_shift X0 kon c XL hQ ρ hρ hpi
  have haO := Blocker.aO_blocker X0 kon c XL ρ hρ hpi
  have hK := kernel_blocker X0 kon c hkon hc XL hQ ρ hρ hpi
  have hq : 0 < Real.sqrt ρ := Real.sqrt_pos.2 hρ
  have huO : XL.uO = Real.sqrt ρ • (X0.uO + kon • X0.aO) := by
    rw [XL.uO_eq, hSOO, haO, sub_mulVec, smul_mulVec, one_mulVec, mulVec_smul, X0.uO_eq]
    ext o
    simp only [Pi.neg_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hA : 0 < X0.aO ⬝ᵥ X0.aO :=
    Finset.sum_pos (fun o _ => mul_self_pos.mpr (X0.sqrt_pos (Sum.inl o)).ne')
      Finset.univ_nonempty
  refine parallel_of_kernel X0.KOO X0.KOO_psd X0.aO X0.uO kon hkon hA (X0.J_eq ▸ X0.J_pos)
    X0.KOO_flux ?_
  have h := centered_flux XL h0
  rw [XL.J_eq, hK, huO, haO, mulVec_smul, add_mulVec, smul_mulVec, vecMulVec_mulVec,
    op_smul_eq_smul, smul_smul] at h
  have h' := smul_right_injective _ hq.ne' (h.trans (smul_comm _ _ _))
  rw [h']
  congr 1
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
  have hq' := hq.ne'
  rw [← mul_assoc, mul_inv, ← mul_assoc]
  field_simp

end BlockerTail

namespace ReversibleCTMC

variable {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C]
variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Theorem 2.9(2)**, the tail. The smallest rate `λ_min` (the least negated eigenvalue of `S_OO`)
is the decay rate of the open dwell: `−log ℙ(T^O ≥ t) / t → λ_min`. Under the reversible blocker it
is exactly `k_on` larger. -/
theorem thm_2_9_2_decay_proof [Nonempty O] [Nonempty C] (X0 : ReversibleCTMC O C) (kon c : ℝ)
    (hkon : 0 < kon) (hc : 0 < c) (XL : ReversibleCTMC O (C ⊕ Unit))
    (hQ : XL.Q = blockerQ X0.Q kon (fun o => c * X0.pi (Sum.inl o))) :
    ∃ lmin : ℝ, 0 < lmin ∧ IsLeast {l : ℝ | -l ∈ spectrum ℝ X0.SOO} lmin ∧
      IsLeast {l : ℝ | -l ∈ spectrum ℝ XL.SOO} (lmin + kon) ∧
      Tendsto (fun t => -Real.log (X0.survO t) / t) atTop (𝓝 lmin) ∧
      Tendsto (fun t => -Real.log (XL.survO t) / t) atTop (𝓝 (lmin + kon)) := by
  obtain ⟨ρ, hρ, -, hpi⟩ := Blocker.blocker_pi X0 kon c hc XL hQ
  have hspec := Blocker.spectrum_shift X0.SOO XL.SOO kon
    (Blocker.SOO_shift X0 kon c XL hQ ρ hρ hpi)
  obtain ⟨l, hl, hleast, hlim⟩ := BlockerTail.decay X0
  obtain ⟨l', -, hleast', hlim'⟩ := BlockerTail.decay XL
  have hL : IsLeast {l : ℝ | -l ∈ spectrum ℝ XL.SOO} (l + kon) := by
    refine ⟨(hspec _).mpr ?_, fun x hx => ?_⟩
    · rw [neg_add, neg_add_cancel_right]
      exact hleast.1
    · have h : -(x - kon) ∈ spectrum ℝ X0.SOO := by
        rw [neg_sub, sub_eq_neg_add]
        exact (hspec _).mp hx
      exact le_sub_iff_add_le.mp (hleast.2 h)
  rw [hleast'.unique hL] at hlim'
  exact ⟨l, hl, hleast, hL, hlim, hlim'⟩

/-- **Theorem 2.9(3)**, when the covariance stays zero: under the reversible blocker `C_OO([L]) = 0`
for all probe grids if and only if `u_O(0)` is a multiple of `Π_O^{1/2} 𝟙_O`, that is, if all open
states have the same apo exit rate. For `N_O = 1` this always holds. -/
theorem thm_2_9_3_iff_proof [Nonempty O] [Nonempty C] (X0 : ReversibleCTMC O C) (kon c : ℝ)
    (hkon : 0 < kon) (hc : 0 < c) (XL : ReversibleCTMC O (C ⊕ Unit))
    (hQ : XL.Q = blockerQ X0.Q kon (fun o => c * X0.pi (Sum.inl o))) :
    ((∀ (m : ℕ) (s : Fin m → ℝ), (∀ a, 0 ≤ s a) → XL.covOO (XL.VO s) = 0) ↔
      ∃ κ : ℝ, X0.uO = κ • X0.aO) ∧
    ((∃ κ : ℝ, X0.uO = κ • X0.aO) ↔ ∃ κ : ℝ, ∀ o, X0.rOutO o = κ) ∧
    (Fintype.card O = 1 → ∃ κ : ℝ, X0.uO = κ • X0.aO) := by
  have ha : ∀ o, X0.aO o ≠ 0 := fun o => (X0.sqrt_pos (Sum.inl o)).ne'
  refine ⟨⟨BlockerTail.parallel_of_cov_zero X0 kon c hkon hc XL hQ, fun h =>
    (X0.thm_2_9_3_proof kon c hkon hc XL hQ).2.2 (Or.inr h)⟩, ⟨?_, ?_⟩, fun h1 => ?_⟩
  · rintro ⟨κ, hκ⟩
    refine ⟨κ, fun o => ?_⟩
    rw [rOutO, hκ, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ (ha o)]
  · rintro ⟨κ, hκ⟩
    refine ⟨κ, funext fun o => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, ← hκ o, rOutO, div_mul_cancel₀ _ (ha o)]
  · obtain ⟨o0, ho0⟩ := Fintype.card_eq_one_iff.mp h1
    refine ⟨X0.uO o0 / X0.aO o0, funext fun o => ?_⟩
    rw [ho0 o, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ (ha o0)]

end ReversibleCTMC

end GatingSDP
