-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Defs.Formulas
public import GatingSDP.Proofs.Pooling
public import GatingSDP.Proofs.Stroboscopic
public import GatingSDP.Proofs.Schur

/-!
# Pooling of the sampled covariances
-/

@[expose] public section

namespace GatingSDP

open Matrix MeasureTheory ProbabilityTheory Asymptotics Filter Topology

universe u

/-- A sum of positive semidefinite matrices with nonnegative weights is positive semidefinite. -/
private theorem weighted_psd {ι p : Type*} [Fintype ι] (A : ι → Matrix p p ℝ)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hA : ∀ i, (A i).PosSemidef) :
    (∑ i, w i • A i).PosSemidef :=
  posSemidef_sum _ fun i _ => (hA i).smul (hw i)

/-- The law of total covariance for a finite mixture: the covariance of the mixture is the mean of
the covariances plus the covariance of the means, and it is positive semidefinite if every single
covariance is. -/
private theorem total_covariance {ι p : Type*} [Fintype ι] [Fintype p]
    (A : ι → Matrix p p ℝ) (v : ι → p → ℝ) (α : ι → ℝ) (hα : ∀ i, 0 ≤ α i)
    (hsum : ∑ i, α i = 1) (hp : ∀ i, (A i - vecMulVec (v i) (v i)).PosSemidef) :
    let G := ∑ i, α i • A i
    let μ := ∑ i, α i • v i
    G - vecMulVec μ μ = ∑ i, α i • (A i - vecMulVec (v i) (v i)) +
        ∑ i, α i • vecMulVec (v i - μ) (v i - μ) ∧
    (G - vecMulVec μ μ).PosSemidef := by
  intro G μ
  have hm (a : p) : ∑ i, α i * v i a = μ a := by
    simp only [μ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have he : G - vecMulVec μ μ = ∑ i, α i • (A i - vecMulVec (v i) (v i)) +
        ∑ i, α i • vecMulVec (v i - μ) (v i - μ) := by
    ext a b
    simp only [G, Matrix.sum_apply, Matrix.smul_apply, Pi.sub_apply, smul_eq_mul, Matrix.sub_apply,
      Matrix.add_apply, vecMulVec_apply, ← Finset.sum_add_distrib]
    have h (i : ι) : α i * (A i a b - v i a * v i b) +
        α i * ((v i a - μ a) * (v i b - μ b)) =
        α i * A i a b - α i * v i a * μ b - α i * v i b * μ a + α i * (μ a * μ b) := by ring
    simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, hm]
    ring
  refine ⟨he, ?_⟩
  rw [he]
  refine (weighted_psd _ α hα hp).add (weighted_psd _ α hα fun i => ?_)
  simpa only [star_trivial] using posSemidef_vecMulVec_self_star (v i - μ)

/-- **Corollary 2.8(1)** at step `h`: for a finite family of reversible molecules with common weights
the pooled covariance of the sampled runs is
`∑ α_m C_OO^{DT,(m)} + Cov_m(μ^{DT,(m)}) ⪰ 0`, and the pooled cross Gram matrices stay transposes of
each other. -/
theorem cor_2_8_1_frames_proof {ι : Type*} [Fintype ι] {O C : ι → Type*} [∀ i, Fintype (O i)]
    [∀ i, Fintype (C i)] [∀ i, DecidableEq (O i)] [∀ i, DecidableEq (C i)]
    [∀ i, Nonempty (O i)] [∀ i, Nonempty (C i)]
    (X : ∀ i, ReversibleCTMC (O i) (C i)) (α : ι → ℝ) (hα : ∀ i, 0 ≤ α i) (hsum : ∑ i, α i = 1)
    {m k : ℕ} (z : Fin m → ℝ) (hz : ∀ a, 0 < z a ∧ z a ≤ 1) (w : Fin k → ℝ)
    (hw : ∀ b, 0 < w b ∧ w b ≤ 1) (h : ℝ) (hh : 0 < h) (n0 : ℕ) (hn0 : 1 ≤ n0) :
    (let V := fun i => (X i).VODT h n0 z
     let G := ∑ i, α i • (X i).GOODT h (V i)
     let μ := ∑ i, α i • (X i).muODT h (V i)
     G - vecMulVec μ μ = ∑ i, α i • (X i).covOODT h (V i) +
        ∑ i, α i • vecMulVec ((X i).muODT h (V i) - μ) ((X i).muODT h (V i) - μ) ∧
     (G - vecMulVec μ μ).PosSemidef) ∧
    (∑ i, α i • (X i).GOCDT h ((X i).VODT h n0 z) ((X i).VCDT h w)) =
      (∑ i, α i • (X i).GCODT h ((X i).VCDT h w) ((X i).VODT h n0 z))ᵀ := by
  -- the range of `w` plays no role: the transposition holds for every `w`
  have _ := hw
  refine ⟨total_covariance (fun i => (X i).GOODT h ((X i).VODT h n0 z))
    (fun i => (X i).muODT h ((X i).VODT h n0 z)) α hα hsum
    (fun i => ((X i).thm_2_4_3_proof h hh n0 hn0 z hz).2.2.1), ?_⟩
  rw [Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [transpose_smul,
    ((X i).thm_2_5_1_symm_proof ((X i).VODT h n0 z) ((X i).VCDT h w) h).2.2.1]

end GatingSDP
