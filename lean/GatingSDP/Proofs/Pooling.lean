-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Proofs.Certificates
public import GatingSDP.Proofs.Runs

/-! # Common-weight mixtures: total covariance and the three cones -/

open Matrix
namespace GatingSDP
noncomputable section

variable {ι : Type*} [Fintype ι]

private theorem weighted_psd {p : Type*} (A : ι → Matrix p p ℝ)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hA : ∀ i, (A i).PosSemidef) :
    (∑ i, w i • A i).PosSemidef :=
  posSemidef_sum _ fun i _ => (hA i).smul (hw i)

private theorem mix_hankel (p : ι → ℕ → ℝ) (α : ι → ℝ) (hα : ∀ i, 0 ≤ α i) (d : ℕ)
    (hp : ∀ i, HausdorffLMI (p i) d) :
    HausdorffLMI (fun k => ∑ i, α i * p i k) d := by
  constructor
  · intro he
    constructor
    · convert weighted_psd _ α hα (fun i => ((hp i).1 he).1) using 1
      ext i j
      simp [hankel0, Matrix.sum_apply]
    · convert weighted_psd _ α hα (fun i => ((hp i).1 he).2) using 1
      ext i j
      simp [hankelL, Matrix.sum_apply, mul_sub, Finset.sum_sub_distrib]
  · intro ho
    constructor
    · convert weighted_psd _ α hα (fun i => ((hp i).2 ho).1) using 1
      ext i j
      simp [hankel1, Matrix.sum_apply]
    · convert weighted_psd _ α hα (fun i => ((hp i).2 ho).2) using 1
      ext i j
      simp [hankelD, Matrix.sum_apply, mul_sub, Finset.sum_sub_distrib]

private theorem total_covariance {p : Type*} [Fintype p]
    (A : ι → Matrix p p ℝ) (u : ι → p → ℝ) (α : ι → ℝ) (hα : ∀ i, 0 ≤ α i)
    (hsum : ∑ i, α i = 1) (hp : ∀ i, (A i - vecMulVec (u i) (u i)).PosSemidef) :
    let G := ∑ i, α i • A i
    let μ := ∑ i, α i • u i
    G - vecMulVec μ μ = ∑ i, α i • (A i - vecMulVec (u i) (u i)) +
        ∑ i, α i • vecMulVec (u i - μ) (u i - μ) ∧
    (G - vecMulVec μ μ).PosSemidef := by
  intro G μ
  have hm (a : p) : ∑ i, α i * u i a = μ a := by
    simp only [μ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have he : G - vecMulVec μ μ = ∑ i, α i • (A i - vecMulVec (u i) (u i)) +
        ∑ i, α i • vecMulVec (u i - μ) (u i - μ) := by
    ext a b
    simp only [G, Matrix.sum_apply, Matrix.smul_apply, Pi.sub_apply, smul_eq_mul, Matrix.sub_apply,
      Matrix.add_apply, vecMulVec_apply, ← Finset.sum_add_distrib]
    have h (i : ι) : α i * (A i a b - u i a * u i b) +
        α i * ((u i a - μ a) * (u i b - μ b)) =
        α i * A i a b - α i * u i a * μ b - α i * u i b * μ a + α i * (μ a * μ b) := by ring
    simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, hm]
    ring
  refine ⟨he, ?_⟩
  rw [he]
  refine (weighted_psd _ α hα hp).add (weighted_psd _ α hα ?_)
  intro i
  simpa only [star_trivial] using posSemidef_vecMulVec_self_star (u i - μ)

public theorem cor_2_8_1_proof {ι : Type*} [Fintype ι] {O C : ι → Type*} [∀ i, Fintype (O i)]
    [∀ i, Fintype (C i)] [∀ i, DecidableEq (O i)] [∀ i, DecidableEq (C i)]
    [∀ i, Nonempty (O i)] [∀ i, Nonempty (C i)]
    (X : ∀ i, ReversibleCTMC (O i) (C i)) (α : ι → ℝ) (hα : ∀ i, 0 ≤ α i) (hsum : ∑ i, α i = 1)
    {m k : ℕ} (s : Fin m → ℝ) (_hs : ∀ a, 0 ≤ s a) (s' : Fin k → ℝ) (h : ℝ) (hh : 0 < h)
    (n0 : ℕ) (hn0 : 1 ≤ n0) :
    (let G := ∑ i, α i • (X i).GOO ((X i).VO s)
     let μ := ∑ i, α i • (X i).muO ((X i).VO s)
     G - vecMulVec μ μ = ∑ i, α i • (X i).covOO ((X i).VO s) +
        ∑ i, α i • vecMulVec ((X i).muO ((X i).VO s) - μ) ((X i).muO ((X i).VO s) - μ) ∧
     (G - vecMulVec μ μ).PosSemidef) ∧
    (∑ i, α i • (X i).GOC ((X i).VO s) ((X i).VC s')) =
      (∑ i, α i • (X i).GCO ((X i).VC s') ((X i).VO s))ᵀ ∧
    ∀ d : ℕ, HausdorffLMI (fun j => ∑ i, α i * (X i).mO h n0 j) d := by
  refine ⟨total_covariance (fun i => (X i).GOO ((X i).VO s))
    (fun i => (X i).muO ((X i).VO s)) α hα hsum
    (fun i => ((X i).covariance_bounds ((X i).VO s)).2.1), ?_, ?_⟩
  · rw [Matrix.transpose_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [transpose_smul, ((X i).thm_2_5_1_symm_proof ((X i).VO s) ((X i).VC s') h).1]
  · intro d
    exact mix_hankel (fun i => (X i).mO h n0) α hα d fun i =>
      (X i).thm_2_3_3_chain_proof h hh n0 hn0 d

end
end GatingSDP
