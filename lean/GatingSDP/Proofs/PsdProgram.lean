-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Proofs.Ellipsoid
public import GatingSDP.Proofs.Certificates

/-!
# The program over the positive semidefinite cone
-/

@[expose] public section

namespace GatingSDP

open Matrix MeasureTheory ProbabilityTheory Asymptotics Filter Topology

universe u

namespace PsdProgram

variable {m : ℕ}

/-- `svec` respects sums. -/
theorem svec_add (A B : Matrix (Fin m) (Fin m) ℝ) : svec (A + B) = svec A + svec B := by
  ext p
  simp only [svec, Matrix.add_apply, Pi.add_apply]
  split_ifs <;> ring

/-- `svec` respects differences. -/
theorem svec_sub (A B : Matrix (Fin m) (Fin m) ℝ) : svec (A - B) = svec A - svec B := by
  ext p
  simp only [svec, Matrix.sub_apply, Pi.sub_apply]
  split_ifs <;> ring

/-- `svec` respects multiples. -/
theorem svec_smul (c : ℝ) (A : Matrix (Fin m) (Fin m) ℝ) : svec (c • A) = c • svec A := by
  ext p
  simp only [svec, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- The symmetric matrix with a given `svec`: the inverse of `svec`. -/
noncomputable def smat (x : SymIdx m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => if i = j then x ⟨(min i j, max i j), min_le_max⟩ else
    x ⟨(min i j, max i j), min_le_max⟩ / √2

theorem smat_isSymm (x : SymIdx m → ℝ) : (smat x).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  simp only [smat, Matrix.of_apply, min_comm j i, max_comm j i, eq_comm (a := j) (b := i)]

/-- `svec` is onto: `smat x` is a symmetric matrix with `svec` equal to `x`. -/
theorem svec_smat (x : SymIdx m → ℝ) : svec (smat x) = x := by
  ext ⟨⟨i, j⟩, hij⟩
  have hij' : i ≤ j := hij
  have h2 : √(2 : ℝ) ≠ 0 := by positivity
  simp only [svec, smat, Matrix.of_apply, min_eq_left hij', max_eq_right hij']
  split_ifs
  · rfl
  · field_simp

/-- A symmetric matrix is determined by its entries on and above the diagonal. -/
theorem svec_injective (A B : Matrix (Fin m) (Fin m) ℝ) (hA : A.IsSymm) (hB : B.IsSymm)
    (h : svec A = svec B) : A = B := by
  have h2 : √(2 : ℝ) ≠ 0 := by positivity
  have key : ∀ i j : Fin m, i ≤ j → A i j = B i j := by
    intro i j hij
    have h1 := congrFun h ⟨(i, j), hij⟩
    simp only [svec] at h1
    split_ifs at h1
    · exact h1
    · exact mul_left_cancel₀ h2 h1
  ext i j
  rcases le_total i j with hij | hij
  · exact key i j hij
  · rw [← hA.apply i j, ← hB.apply i j]
    exact key j i hij

/-- `smat` undoes `svec` on symmetric matrices. -/
theorem smat_svec (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.IsSymm) : smat (svec A) = A :=
  svec_injective _ _ (smat_isSymm _) hA (svec_smat _)

theorem smat_add (x y : SymIdx m → ℝ) : smat (x + y) = smat x + smat y := by
  ext i j
  simp only [smat, Matrix.of_apply, Matrix.add_apply, Pi.add_apply]
  split_ifs <;> ring

theorem smat_smul (c : ℝ) (x : SymIdx m → ℝ) : smat (c • x) = c • smat x := by
  ext i j
  simp only [smat, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem continuous_smat : Continuous (smat : (SymIdx m → ℝ) → Matrix (Fin m) (Fin m) ℝ) := by
  refine continuous_matrix fun i j => ?_
  simp only [smat, Matrix.of_apply]
  split_ifs <;> fun_prop

/-- The scalar product of two `svec` vectors is the trace product of the matrices. The term with
`i < j` in the scalar product counts the entries `(i, j)` and `(j, i)` of the trace. -/
theorem svec_dotProduct (A B : Matrix (Fin m) (Fin m) ℝ) (hA : A.IsSymm) (hB : B.IsSymm) :
    svec A ⬝ᵥ svec B = (A * B).trace := by
  let F : Fin m → Fin m → ℝ := fun i j =>
    if i ≤ j then (if i = j then A i j * B i j else 2 * (A i j * B i j)) else 0
  have h2 : √(2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hF : svec A ⬝ᵥ svec B = ∑ i, ∑ j, F i j := by
    rw [← Fintype.sum_prod_type' F, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun p : Fin m × Fin m => p.1 ≤ p.2) (fun p => F p.1 p.2),
      Finset.sum_eq_zero (s := Finset.univ.filter fun p : Fin m × Fin m => ¬ p.1 ≤ p.2)
        (fun p hp => by simp only [F, (Finset.mem_filter.1 hp).2, ite_false]), add_zero,
      Finset.sum_subtype (p := fun p : Fin m × Fin m => p.1 ≤ p.2) _ (fun p => by simp)]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [svec, F, p.2, ite_true]
    split_ifs
    · rfl
    · linear_combination (A p.1.1 p.1.2 * B p.1.1 p.1.2) * h2
  have hsymm : ∀ i j, F i j + F j i = A i j * B i j + A j i * B j i := by
    intro i j
    have ha := hA.apply i j
    have hb := hB.apply i j
    rcases lt_trichotomy i j with hij | hij | hij
    · simp only [F, hij.le, hij.ne, hij.not_ge, ite_true, ite_false, ha, hb]
      ring
    · subst hij
      simp only [F, le_refl, ite_true]
    · simp only [F, hij.le, hij.ne, hij.not_ge, ite_true, ite_false, ha, hb]
      ring
  have hT : (A * B).trace = ∑ i, ∑ j, A i j * B i j := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hB.apply i j]
  have hsum : ∑ i, ∑ j, F i j + ∑ i, ∑ j, F j i =
      ∑ i, ∑ j, A i j * B i j + ∑ i, ∑ j, A j i * B j i := by
    simp only [← Finset.sum_add_distrib, hsymm]
  rw [Finset.sum_comm (f := fun i j => F j i),
    Finset.sum_comm (f := fun i j => A j i * B j i)] at hsum
  rw [hF, hT]
  linarith

theorem isSymm_of_posSemidef {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosSemidef) : A.IsSymm := by
  have h1 := hA.1
  rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at h1

/-- The `svec` image of the positive semidefinite cone. -/
def psdCone (m : ℕ) : Set (SymIdx m → ℝ) := {x | (smat x).PosSemidef}

/-- The `svec` of a positive semidefinite matrix lies in the cone. -/
theorem svec_mem_psdCone {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosSemidef) :
    svec A ∈ psdCone m := by
  rw [psdCone, Set.mem_ofPred_eq, smat_svec A (isSymm_of_posSemidef hA)]
  exact hA

/-- The cone is closed: it is the preimage of the closed set of positive semidefinite matrices
under the continuous map `smat`. -/
theorem isClosed_psdCone : IsClosed (psdCone m) :=
  Matrix.posSemidef_is_closed.preimage continuous_smat

theorem zero_mem_psdCone : (0 : SymIdx m → ℝ) ∈ psdCone m := by
  have h1 := smat_smul (0 : ℝ) (0 : SymIdx m → ℝ)
  rw [zero_smul, zero_smul] at h1
  rw [psdCone, Set.mem_ofPred_eq, h1]
  exact Matrix.PosSemidef.zero

theorem smul_mem_psdCone (c : ℝ) (hc : 0 ≤ c) (x : SymIdx m → ℝ) (hx : x ∈ psdCone m) :
    c • x ∈ psdCone m := by
  rw [psdCone, Set.mem_ofPred_eq, smat_smul]
  exact Matrix.PosSemidef.smul hx hc

/-- The cone is convex, because `smat` is linear. -/
theorem convex_psdCone : Convex ℝ (psdCone m) := by
  intro x hx y hy a b ha hb _
  rw [psdCone, Set.mem_ofPred_eq, smat_add]
  exact Matrix.PosSemidef.add (smul_mem_psdCone a ha x hx) (smul_mem_psdCone b hb y hy)

/-- The optimal value as a distance to the cone in `ℝ^{m(m+1)/2}`. -/
theorem zPSD_eq (Sig : Matrix (SymIdx m) (SymIdx m) ℝ) (Chat : Matrix (Fin m) (Fin m) ℝ) :
    zPSD Sig Chat = ⨅ x : psdCone m, mahal Sig (x.1 - svec Chat) := by
  refine Function.Surjective.iInf_congr
    (fun Cm : {Cm : Matrix (Fin m) (Fin m) ℝ // Cm.PosSemidef} =>
      (⟨svec Cm.1, svec_mem_psdCone Cm.2⟩ : psdCone m)) ?_ ?_
  · rintro ⟨x, hx⟩
    exact ⟨⟨smat x, hx⟩, Subtype.ext (svec_smat x)⟩
  · intro Cm
    rw [svec_sub]

/-- The positive semidefinite cone is its own dual cone, in the form with `svec`. -/
theorem posSemidef_iff_dual (Y : Matrix (Fin m) (Fin m) ℝ) (hY : Y.IsSymm) :
    Y.PosSemidef ↔ ∀ x ∈ psdCone m, 0 ≤ svec Y ⬝ᵥ x := by
  constructor
  · intro hp x hx
    rw [← svec_smat x, svec_dotProduct Y _ hY (smat_isSymm x)]
    exact positive_trace_product Y _ hp hx
  · intro h
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
      exact hY
    · have hv : (vecMulVec v v).PosSemidef := by
        simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star v
      have h1 := h _ (svec_mem_psdCone hv)
      rw [svec_dotProduct Y _ hY (isSymm_of_posSemidef hv), Matrix.mul_vecMulVec,
        Matrix.trace_vecMulVec, dotProduct_comm] at h1
      rwa [star_trivial]

end PsdProgram

open PsdProgram

/-- `svec` is an isometry from the symmetric `m × m` matrices with the trace product onto
`ℝ^{m(m+1)/2}`. -/
theorem svec_isometry_proof (m : ℕ) :
    Fintype.card (SymIdx m) = m * (m + 1) / 2 ∧
    (∀ A B : Matrix (Fin m) (Fin m) ℝ, A.IsSymm → B.IsSymm → svec A ⬝ᵥ svec B = (A * B).trace) ∧
    (∀ A B : Matrix (Fin m) (Fin m) ℝ, A.IsSymm → B.IsSymm → svec A = svec B → A = B) ∧
    ∀ x : SymIdx m → ℝ, ∃ A : Matrix (Fin m) (Fin m) ℝ, A.IsSymm ∧ svec A = x := by
  refine ⟨?_, svec_dotProduct, svec_injective, fun x => ⟨smat x, smat_isSymm x, svec_smat x⟩⟩
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin m)), Sym2.card, Fintype.card_fin,
    Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]

/-- **Theorem 2.5(2)**, the program: it is convex, the minimum `z_PSD` is attained, and it is the
largest value of `−⟨Y, Ĉ⟩` over `Y ⪰ 0` with `‖Σ_C^{1/2} svec Y‖₂ ≤ 1`, which is attained too. -/
theorem thm_2_5_2_program_proof {m : ℕ} (Sig : Matrix (SymIdx m) (SymIdx m) ℝ) (hSig : Sig.PosDef)
    (Chat : Matrix (Fin m) (Fin m) ℝ) (hC : Chat.IsSymm) :
    ConvexOn ℝ {Cm : Matrix (Fin m) (Fin m) ℝ | Cm.PosSemidef}
      (fun Cm => mahal Sig (svec (Cm - Chat))) ∧
    (∃ Cm : Matrix (Fin m) (Fin m) ℝ, Cm.PosSemidef ∧
      mahal Sig (svec (Cm - Chat)) = zPSD Sig Chat ∧
      ∀ Cm' : Matrix (Fin m) (Fin m) ℝ, Cm'.PosSemidef →
        mahal Sig (svec (Cm - Chat)) ≤ mahal Sig (svec (Cm' - Chat))) ∧
    IsGreatest {r : ℝ | ∃ Y : Matrix (Fin m) (Fin m) ℝ, Y.PosSemidef ∧
      dualNorm Sig (svec Y) ≤ 1 ∧ r = -(Y * Chat).trace} (zPSD Sig Chat) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro A hA B hB a b ha hb _
    exact Matrix.PosSemidef.add (Matrix.PosSemidef.smul hA ha) (Matrix.PosSemidef.smul hB hb)
  · intro A _ B _ a b ha hb hab
    have h1 := (convexOn_mahal Sig hSig (svec Chat)).2 (Set.mem_univ (svec A))
      (Set.mem_univ (svec B)) ha hb hab
    simpa only [svec_sub, svec_add, svec_smul] using h1
  · obtain ⟨x, hx, hmin⟩ := cone_attained Sig hSig (psdCone m) isClosed_psdCone
      ⟨0, zero_mem_psdCone⟩ (svec Chat)
    have h1 : mahal Sig (svec (smat x - Chat)) = zPSD Sig Chat := by
      rw [svec_sub, svec_smat, hmin, zPSD_eq]
    refine ⟨smat x, hx, h1, fun Cm' hCm' => ?_⟩
    rw [h1]
    exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => Real.sqrt_nonneg _⟩
      (⟨Cm', hCm'⟩ : {Cm : Matrix (Fin m) (Fin m) ℝ // Cm.PosSemidef})
  · obtain ⟨⟨y, hy, hd, hr⟩, hub⟩ := cone_duality Sig hSig (psdCone m) convex_psdCone
      zero_mem_psdCone smul_mem_psdCone (svec Chat)
    rw [zPSD_eq]
    constructor
    · refine ⟨smat y, ?_, ?_, ?_⟩
      · rw [posSemidef_iff_dual _ (smat_isSymm y), svec_smat]
        exact hy
      · rwa [svec_smat]
      · rw [hr, ← svec_dotProduct _ _ (smat_isSymm y) hC, svec_smat]
    · rintro r ⟨Y, hY, hYd, rfl⟩
      have hs := isSymm_of_posSemidef hY
      exact hub ⟨svec Y, (posSemidef_iff_dual Y hs).1 hY, hYd, by rw [svec_dotProduct Y _ hs hC]⟩

/-- **Theorem 2.5(2)**, the witness. If `z_PSD > z ≥ 0`, then there is `Y ⪰ 0` with
`⟨Y, Ĉ⟩ < −z ‖Σ_C^{1/2} svec Y‖₂`. It has `⟨Y, C_OO⟩ ≥ 0` for every reversible chain, in continuous
time and at every step `h > 0`, and `⟨Y, C⟩ < 0` on the whole ellipsoid of radius `z`, so no
reversible chain has its covariance in that ellipsoid. -/
theorem thm_2_5_2_witness_proof {m : ℕ} (Sig : Matrix (SymIdx m) (SymIdx m) ℝ) (hSig : Sig.PosDef)
    (Chat : Matrix (Fin m) (Fin m) ℝ) (hC : Chat.IsSymm) (z : ℝ) (hz : 0 ≤ z)
    (hzz : z < zPSD Sig Chat) :
    ∃ Y : Matrix (Fin m) (Fin m) ℝ, Y.PosSemidef ∧
      (Y * Chat).trace < -(z * dualNorm Sig (svec Y)) ∧
      (∀ Cm ∈ ellipsoidC Sig Chat z, (Y * Cm).trace < 0) ∧
      ∀ (O C : Type u) [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C] [Nonempty O]
        [Nonempty C] (X : ReversibleCTMC O C) (V : Matrix (Fin m) O ℝ) (h : ℝ), 0 < h →
          0 ≤ (Y * X.covOO V).trace ∧ 0 ≤ (Y * X.covOODT h V).trace ∧
          X.covOO V ∉ ellipsoidC Sig Chat z ∧ X.covOODT h V ∉ ellipsoidC Sig Chat z := by
  obtain ⟨Y, hY, hd, hr⟩ := (thm_2_5_2_program_proof Sig hSig Chat hC).2.2.1
  have hs := isSymm_of_posSemidef hY
  have hlt : (Y * Chat).trace < -(z * dualNorm Sig (svec Y)) := by
    have h1 : z * dualNorm Sig (svec Y) ≤ z := mul_le_of_le_one_right hz hd
    linarith
  have hneg : ∀ Cm ∈ ellipsoidC Sig Chat z, (Y * Cm).trace < 0 := by
    rintro Cm ⟨hCs, hCz⟩
    have h1 := (le_abs_self _).trans
      (dotProduct_le_dualNorm_mul_mahal Sig hSig (svec Y) (svec (Cm - Chat)))
    have h0 : 0 ≤ dualNorm Sig (svec Y) := Real.sqrt_nonneg _
    have h2 := mul_le_mul_of_nonneg_left hCz h0
    rw [svec_dotProduct Y _ hs (hCs.sub hC), Matrix.mul_sub, Matrix.trace_sub] at h1
    linarith
  refine ⟨Y, hY, hlt, hneg, ?_⟩
  intro O C _ _ _ _ _ _ X V h hh
  obtain ⟨h1, h2⟩ := X.thm_2_5_2_proof Y hY V h hh
  exact ⟨h1, h2, fun hm => (hneg _ hm).not_ge h1, fun hm => (hneg _ hm).not_ge h2⟩

end GatingSDP
