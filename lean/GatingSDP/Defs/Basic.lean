-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Logic.Relation
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Definitions for "Stroboscopic Semidefinite Cones for Single-Molecule Gating" (Section 2)

A finite irreducible reversible continuous-time Markov chain on `𝒮 = 𝒪 ⊔ 𝒞` (here `O ⊕ C`), its
symmetrized generator, the stroboscopic chain at step `h`, and the dwell-time objects of Section 2.

The dwell-time densities, consecutive-dwell densities and discrete run probabilities are defined by
the closed-form matrix formulas printed in the paper (the standard aggregated-Markov dwell formulas
of Colquhoun and Hawkes). Lean's library has no theory of continuous-time Markov chain trajectories,
so the identification of these formulas with trajectory probabilities is not formalized here.
Selected conclusions that the paper derives from the formulas are formalized; the claim map lists
which.
-/

@[expose] public section

namespace GatingSDP

open Matrix

/-- **Section 2.1 setup and Definition 2.1**. A finite irreducible
continuous-time Markov chain on `O ⊕ C` with generator `Q` and strictly positive stationary
distribution `pi`, satisfying detailed balance `π_i Q_ij = π_j Q_ji`. Irreducibility: every state
reaches every state along transitions of positive rate. -/
structure ReversibleCTMC (O C : Type*) [Fintype O] [Fintype C] where
  /-- The infinitesimal generator `Q`. -/
  Q : Matrix (O ⊕ C) (O ⊕ C) ℝ
  /-- The stationary distribution `π`. -/
  pi : O ⊕ C → ℝ
  offDiag_nonneg : ∀ i j, i ≠ j → 0 ≤ Q i j
  rowSum_zero : ∀ i, ∑ j, Q i j = 0
  pi_pos : ∀ i, 0 < pi i
  pi_sum_one : ∑ i, pi i = 1
  detailedBalance : ∀ i j, pi i * Q i j = pi j * Q j i
  irreducible : ∀ i j, Relation.ReflTransGen (fun a b => 0 < Q a b) i j

namespace ReversibleCTMC

variable {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C]
variable (X : ReversibleCTMC O C)

/-! ## The symmetrized generator and the boundary flux (Definition 2.1) -/

/-- `Π^{1/2} 𝟙 = (√π_i)_i`. -/
noncomputable def sqrtPi : O ⊕ C → ℝ := fun i => Real.sqrt (X.pi i)

/-- The symmetrized generator `S := Π^{1/2} Q Π^{-1/2}`, entrywise `√π_i Q_ij / √π_j`. -/
noncomputable def S : Matrix (O ⊕ C) (O ⊕ C) ℝ :=
  Matrix.of fun i j => X.sqrtPi i * X.Q i j / X.sqrtPi j

/-- Block `S_OO`. -/
noncomputable def SOO : Matrix O O ℝ := X.S.toBlocks₁₁
/-- Block `S_OC`. -/
noncomputable def SOC : Matrix O C ℝ := X.S.toBlocks₁₂
/-- Block `S_CO`. -/
noncomputable def SCO : Matrix C O ℝ := X.S.toBlocks₂₁
/-- Block `S_CC`. -/
noncomputable def SCC : Matrix C C ℝ := X.S.toBlocks₂₂

/-- Block `Q_OC`. -/
def QOC : Matrix O C ℝ := X.Q.toBlocks₁₂
/-- Block `Q_CO`. -/
def QCO : Matrix C O ℝ := X.Q.toBlocks₂₁

/-- `Π_O^{1/2} 𝟙_O`. -/
noncomputable def aO : O → ℝ := fun o => X.sqrtPi (Sum.inl o)
/-- `Π_C^{1/2} 𝟙_C`. -/
noncomputable def aC : C → ℝ := fun c => X.sqrtPi (Sum.inr c)

/-- Symmetrized boundary-flux vector `u_O := S_OC Π_C^{1/2} 𝟙_C`. -/
noncomputable def uO : O → ℝ := X.SOC *ᵥ X.aC
/-- Symmetrized boundary-flux vector `u_C := S_CO Π_O^{1/2} 𝟙_O`. -/
noncomputable def uC : C → ℝ := X.SCO *ᵥ X.aO

/-- Stationary one-way open-to-closed flux `J := π_Oᵀ Q_OC 𝟙_C`. -/
def J : ℝ := ∑ o, ∑ c, X.pi (Sum.inl o) * X.Q (Sum.inl o) (Sum.inr c)

/-- Structural gateway rank `r_gw := rank Q_OC` (Definition 2.1). -/
noncomputable def gatewayRank : ℕ := X.QOC.rank

/-- Total open occupancy `π_O^tot := ∑_{i ∈ 𝒪} π_i`. -/
def piOtot : ℝ := ∑ o, X.pi (Sum.inl o)

/-! ## Pillar I in continuous time (Theorem 2.2) -/

/-- Stationary open-dwell density `f_O(t) := J⁻¹ u_Oᵀ e^{S_OO t} u_O`. -/
noncomputable def fO (t : ℝ) : ℝ :=
  X.J⁻¹ * (X.uO ⬝ᵥ (NormedSpace.exp (t • X.SOO) *ᵥ X.uO))

/-- Stationary closed-dwell density `f_C(t) := J⁻¹ u_Cᵀ e^{S_CC t} u_C`. -/
noncomputable def fC (t : ℝ) : ℝ :=
  X.J⁻¹ * (X.uC ⬝ᵥ (NormedSpace.exp (t • X.SCC) *ᵥ X.uC))

/-- Survival `ℙ(T^O ≥ t₀) := ∫_{t₀}^∞ f_O`. -/
noncomputable def survO (t0 : ℝ) : ℝ := ∫ t in Set.Ici t0, X.fO t

/-- Conditional bin probability `ℙ(lo ≤ T^O < hi ∣ T^O ≥ t₀)`. -/
noncomputable def binO (t0 lo hi : ℝ) : ℝ := (∫ t in Set.Ico lo hi, X.fO t) / X.survO t0

/-- Conditional tail-bin probability `ℙ(T^O ≥ lo ∣ T^O ≥ t₀)` (the bin `[lo, ∞)`). -/
noncomputable def tailBinO (t0 lo : ℝ) : ℝ := X.survO lo / X.survO t0

/-- Mean open dwell `𝔼[T^O] := ∫_0^∞ t f_O(t) dt`. -/
noncomputable def meanO : ℝ := ∫ t in Set.Ioi 0, t * X.fO t

/-! ## Pillar II in continuous time (Theorems 2.4, 2.5) -/

/-- Laplace probe matrix `V_{a,:} := u_Oᵀ (s_a I − S_OO)⁻¹`. -/
noncomputable def VO {m : ℕ} (s : Fin m → ℝ) : Matrix (Fin m) O ℝ :=
  Matrix.of fun a => X.uO ᵥ* (s a • (1 : Matrix O O ℝ) - X.SOO)⁻¹

/-- Left-truncated probe matrix `Ṽ_{a,:} := u_Oᵀ e^{S_OO t₀} (s_a I − S_OO)⁻¹`. -/
noncomputable def VOt {m : ℕ} (t0 : ℝ) (s : Fin m → ℝ) : Matrix (Fin m) O ℝ :=
  Matrix.of fun a => (X.uO ᵥ* NormedSpace.exp (t0 • X.SOO)) ᵥ* (s a • (1 : Matrix O O ℝ) - X.SOO)⁻¹

/-- Closed-side probe matrix `W_{b,:} := u_Cᵀ (s_b I − S_CC)⁻¹` (Theorem 2.5). -/
noncomputable def VC {m : ℕ} (s : Fin m → ℝ) : Matrix (Fin m) C ℝ :=
  Matrix.of fun b => X.uC ᵥ* (s b • (1 : Matrix C C ℝ) - X.SCC)⁻¹

/-- Consecutive open-dwell kernel `S_OC (−S_CC)⁻¹ S_CO`. -/
noncomputable def KOO : Matrix O O ℝ := X.SOC * (-X.SCC)⁻¹ * X.SCO

/-- Consecutive closed-dwell kernel `S_CO (−S_OO)⁻¹ S_OC`. -/
noncomputable def KCC : Matrix C C ℝ := X.SCO * (-X.SOO)⁻¹ * X.SOC

/-- Joint density of an open dwell, the following closed dwell and the next open dwell,
`J⁻¹ u_Oᵀ e^{S_OO t₁} S_OC e^{S_CC t_c} S_CO e^{S_OO t₂} u_O`. -/
noncomputable def fOCO (t1 tc t2 : ℝ) : ℝ :=
  X.J⁻¹ * (X.uO ⬝ᵥ ((NormedSpace.exp (t1 • X.SOO) * X.SOC * NormedSpace.exp (tc • X.SCC) *
    X.SCO * NormedSpace.exp (t2 • X.SOO)) *ᵥ X.uO))

/-- Raw consecutive-dwell Gram matrix `G_OO := J⁻¹ V S_OC (−S_CC)⁻¹ S_CO Vᵀ` for a probe matrix
`V`. -/
noncomputable def GOO {m : ℕ} (V : Matrix (Fin m) O ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  X.J⁻¹ • (V * X.KOO * Vᵀ)

/-- Marginal probe mean `μ_O := J⁻¹ V u_O`. -/
noncomputable def muO {m : ℕ} (V : Matrix (Fin m) O ℝ) : Fin m → ℝ := X.J⁻¹ • (V *ᵥ X.uO)

/-- Centered consecutive-dwell covariance `C_OO := G_OO − μ_O μ_Oᵀ`. -/
noncomputable def covOO {m : ℕ} (V : Matrix (Fin m) O ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  X.GOO V - vecMulVec (X.muO V) (X.muO V)

/-- Closed-side Gram, mean and covariance `G_CC`, `μ_C`, `C_CC`. -/
noncomputable def GCC {m : ℕ} (W : Matrix (Fin m) C ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  X.J⁻¹ • (W * X.KCC * Wᵀ)
/-- `μ_C := J⁻¹ W u_C`. -/
noncomputable def muC {m : ℕ} (W : Matrix (Fin m) C ℝ) : Fin m → ℝ := X.J⁻¹ • (W *ᵥ X.uC)
/-- `C_CC := G_CC − μ_C μ_Cᵀ`. -/
noncomputable def covCC {m : ℕ} (W : Matrix (Fin m) C ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  X.GCC W - vecMulVec (X.muC W) (X.muC W)

/-- Open-then-closed cross Gram `G_OC := J⁻¹ V S_OC Wᵀ` (Theorem 2.5). -/
noncomputable def GOC {m k : ℕ} (V : Matrix (Fin m) O ℝ) (W : Matrix (Fin k) C ℝ) :
    Matrix (Fin m) (Fin k) ℝ :=
  X.J⁻¹ • (V * X.SOC * Wᵀ)
/-- Closed-then-open cross Gram `G_CO := J⁻¹ W S_CO Vᵀ`. -/
noncomputable def GCO {m k : ℕ} (W : Matrix (Fin k) C ℝ) (V : Matrix (Fin m) O ℝ) :
    Matrix (Fin k) (Fin m) ℝ :=
  X.J⁻¹ • (W * X.SCO * Vᵀ)
/-- `C_OC := G_OC − μ_O μ_Cᵀ`. -/
noncomputable def covOC {m k : ℕ} (V : Matrix (Fin m) O ℝ) (W : Matrix (Fin k) C ℝ) :
    Matrix (Fin m) (Fin k) ℝ :=
  X.GOC V W - vecMulVec (X.muO V) (X.muC W)
/-- `C_CO := G_CO − μ_C μ_Oᵀ`. -/
noncomputable def covCO {m k : ℕ} (W : Matrix (Fin k) C ℝ) (V : Matrix (Fin m) O ℝ) :
    Matrix (Fin k) (Fin m) ℝ :=
  X.GCO W V - vecMulVec (X.muC W) (X.muO V)

/-- Retention direction `(−S_OO)⁻¹ e^{S_OO t₀} u_O` (the zero-rate row before the
factor `B / √J`). -/
noncomputable def retO (t0 : ℝ) : O → ℝ :=
  (-X.SOO)⁻¹ *ᵥ (NormedSpace.exp (t0 • X.SOO) *ᵥ X.uO)

/-- Joint retention `p := ℙ(T_k^O ≥ t₀, T_{k+1}^O ≥ t₀) = J⁻¹ rᵀ S_OC (−S_CC)⁻¹ S_CO r`
(`p = ‖b‖²`). -/
noncomputable def pJoint (t0 : ℝ) : ℝ := X.J⁻¹ * (X.retO t0 ⬝ᵥ (X.KOO *ᵥ X.retO t0))

/-- Jointly conditioned mean `p⁻¹ J⁻¹ V S_OC (−S_CC)⁻¹ S_CO r`. -/
noncomputable def muOcond {m : ℕ} (t0 : ℝ) (V : Matrix (Fin m) O ℝ) : Fin m → ℝ :=
  (X.pJoint t0)⁻¹ • (X.J⁻¹ • (V *ᵥ (X.KOO *ᵥ X.retO t0)))

/-- Jointly conditioned covariance `C_OO^cond(t₀) := p⁻¹ G_OO − μ^cond μ^condᵀ`. -/
noncomputable def covOOcond {m : ℕ} (t0 : ℝ) (V : Matrix (Fin m) O ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  (X.pJoint t0)⁻¹ • X.GOO V - vecMulVec (X.muOcond t0 V) (X.muOcond t0 V)

/-! ## Stroboscopic sampling at step `h` (Theorems 2.3, 2.4(3)–(4), 2.6) -/

/-- Stroboscopic transition matrix `P := e^{Q h}`. -/
noncomputable def P (h : ℝ) : Matrix (O ⊕ C) (O ⊕ C) ℝ := NormedSpace.exp (h • X.Q)

/-- `M := Π^{1/2} P Π^{-1/2} = e^{S h}`. -/
noncomputable def M (h : ℝ) : Matrix (O ⊕ C) (O ⊕ C) ℝ := NormedSpace.exp (h • X.S)

/-- Block `M_OO`. -/
noncomputable def MOO (h : ℝ) : Matrix O O ℝ := (X.M h).toBlocks₁₁
/-- Block `M_OC`. -/
noncomputable def MOC (h : ℝ) : Matrix O C ℝ := (X.M h).toBlocks₁₂
/-- Block `M_CO`. -/
noncomputable def MCO (h : ℝ) : Matrix C O ℝ := (X.M h).toBlocks₂₁
/-- Block `M_CC`. -/
noncomputable def MCC (h : ℝ) : Matrix C C ℝ := (X.M h).toBlocks₂₂

/-- Block `P_OC`. -/
noncomputable def POC (h : ℝ) : Matrix O C ℝ := (X.P h).toBlocks₁₂

/-- `u_O^DT := M_OC Π_C^{1/2} 𝟙_C`. -/
noncomputable def uODT (h : ℝ) : O → ℝ := X.MOC h *ᵥ X.aC

/-- `u_C^DT := M_CO Π_O^{1/2} 𝟙_O`. -/
noncomputable def uCDT (h : ℝ) : C → ℝ := X.MCO h *ᵥ X.aO

/-- `J_DT := π_Cᵀ P_CO 𝟙_O`. -/
noncomputable def JDT (h : ℝ) : ℝ :=
  ∑ c, ∑ o, X.pi (Sum.inr c) * X.P h (Sum.inr c) (Sum.inl o)

/-- Discrete open-run probability `p_O(n) := J_DT⁻¹ (u_O^DT)ᵀ M_OO^{n−1} u_O^DT`. -/
noncomputable def pO (h : ℝ) (n : ℕ) : ℝ :=
  (X.JDT h)⁻¹ * (X.uODT h ⬝ᵥ ((X.MOO h) ^ (n - 1) *ᵥ X.uODT h))

/-- Tail `ℙ(N^O ≥ n₀) := ∑_{k ≥ 0} p_O(n₀ + k)`. -/
noncomputable def tailO (h : ℝ) (n0 : ℕ) : ℝ := ∑' k : ℕ, X.pO h (n0 + k)

/-- Shifted conditional sequence `m_k := ℙ(N^O = n₀ + k ∣ N^O ≥ n₀)`. -/
noncomputable def mO (h : ℝ) (n0 k : ℕ) : ℝ := X.pO h (n0 + k) / X.tailO h n0

/-- Discrete gateway rank `r_gw^DT := rank M_OC`. -/
noncomputable def gatewayRankDT (h : ℝ) : ℕ := (X.MOC h).rank

/-- Discrete consecutive-dwell kernel `M_OC (I − M_CC)⁻¹ M_CO`. -/
noncomputable def KDT (h : ℝ) : Matrix O O ℝ := X.MOC h * (1 - X.MCC h)⁻¹ * X.MCO h

/-- Discrete masked probe matrix `(V_DT)_{a,:} := (u_O^DT)ᵀ M_OO^{n₀−1} (I − z_a M_OO)⁻¹`. -/
noncomputable def VODT {m : ℕ} (h : ℝ) (n0 : ℕ) (z : Fin m → ℝ) : Matrix (Fin m) O ℝ :=
  Matrix.of fun a => (X.uODT h ᵥ* (X.MOO h) ^ (n0 - 1)) ᵥ* (1 - z a • X.MOO h)⁻¹

/-- Discrete closed-side probe matrix `(W_DT)_{b,:} := (u_C^DT)ᵀ (I − z_b M_CC)⁻¹`. -/
noncomputable def VCDT {m : ℕ} (h : ℝ) (z : Fin m → ℝ) : Matrix (Fin m) C ℝ :=
  Matrix.of fun b => X.uCDT h ᵥ* (1 - z b • X.MCC h)⁻¹

/-- Discrete Gram `G_OO^DT := J_DT⁻¹ V M_OC (I − M_CC)⁻¹ M_CO Vᵀ`. -/
noncomputable def GOODT {m : ℕ} (h : ℝ) (V : Matrix (Fin m) O ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  (X.JDT h)⁻¹ • (V * X.KDT h * Vᵀ)
/-- Discrete mean `μ_O^DT := J_DT⁻¹ V u_O^DT`. -/
noncomputable def muODT {m : ℕ} (h : ℝ) (V : Matrix (Fin m) O ℝ) : Fin m → ℝ :=
  (X.JDT h)⁻¹ • (V *ᵥ X.uODT h)
/-- Discrete covariance `C_OO^DT := G_OO^DT − μ_O^DT μ_O^DTᵀ`. -/
noncomputable def covOODT {m : ℕ} (h : ℝ) (V : Matrix (Fin m) O ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  X.GOODT h V - vecMulVec (X.muODT h V) (X.muODT h V)

/-- Discrete cross Gram `G_OC^DT := J_DT⁻¹ V M_OC Wᵀ`. -/
noncomputable def GOCDT {m k : ℕ} (h : ℝ) (V : Matrix (Fin m) O ℝ) (W : Matrix (Fin k) C ℝ) :
    Matrix (Fin m) (Fin k) ℝ :=
  (X.JDT h)⁻¹ • (V * X.MOC h * Wᵀ)
/-- Discrete cross Gram `G_CO^DT := J_DT⁻¹ W M_CO Vᵀ`. -/
noncomputable def GCODT {m k : ℕ} (h : ℝ) (W : Matrix (Fin k) C ℝ) (V : Matrix (Fin m) O ℝ) :
    Matrix (Fin k) (Fin m) ℝ :=
  (X.JDT h)⁻¹ • (W * X.MCO h * Vᵀ)
/-- Discrete closed mean `μ_C^DT := J_DT⁻¹ W u_C^DT`. -/
noncomputable def muCDT {m : ℕ} (h : ℝ) (W : Matrix (Fin m) C ℝ) : Fin m → ℝ :=
  (X.JDT h)⁻¹ • (W *ᵥ X.uCDT h)
/-- `C_OC^DT := G_OC^DT − μ_O^DT μ_C^DTᵀ`. -/
noncomputable def covOCDT {m k : ℕ} (h : ℝ) (V : Matrix (Fin m) O ℝ) (W : Matrix (Fin k) C ℝ) :
    Matrix (Fin m) (Fin k) ℝ :=
  X.GOCDT h V W - vecMulVec (X.muODT h V) (X.muCDT h W)
/-- `C_CO^DT := G_CO^DT − μ_C^DT μ_O^DTᵀ`. -/
noncomputable def covCODT {m k : ℕ} (h : ℝ) (W : Matrix (Fin k) C ℝ) (V : Matrix (Fin m) O ℝ) :
    Matrix (Fin k) (Fin m) ℝ :=
  X.GCODT h W V - vecMulVec (X.muCDT h W) (X.muODT h V)

/-! ### Box-truncated selection (Theorem 2.4(4)) -/

/-- `K_{L_C} := M_OC (I − M_CC^{L_C}) (I − M_CC)⁻¹ M_CO`. -/
noncomputable def KBox (h : ℝ) (LC : ℕ) : Matrix O O ℝ :=
  X.MOC h * ((1 - X.MCC h ^ LC) * (1 - X.MCC h)⁻¹) * X.MCO h

/-- `(V^{(L_O)})_{a,:} := (u_O^DT)ᵀ ∑_{n=n₀}^{L_O} z_a^{n−n₀} M_OO^{n−1}`. -/
noncomputable def VBox {m : ℕ} (h : ℝ) (n0 LO : ℕ) (z : Fin m → ℝ) : Matrix (Fin m) O ℝ :=
  Matrix.of fun a => X.uODT h ᵥ* ∑ n ∈ Finset.Icc n0 LO, (z a) ^ (n - n0) • (X.MOO h) ^ (n - 1)

/-- `w := ∑_{n=1}^{L_O} M_OO^{n−1} u_O^DT`. -/
noncomputable def wBox (h : ℝ) (LO : ℕ) : O → ℝ :=
  ∑ n ∈ Finset.Icc 1 LO, (X.MOO h) ^ (n - 1) *ᵥ X.uODT h

/-- `p_box := J_DT⁻¹ wᵀ K_{L_C} w`. -/
noncomputable def pBox (h : ℝ) (LO LC : ℕ) : ℝ :=
  (X.JDT h)⁻¹ * (X.wBox h LO ⬝ᵥ (X.KBox h LC *ᵥ X.wBox h LO))

/-- Box-conditioned mean `p_box⁻¹ J_DT⁻¹ V^{(L_O)} K_{L_C} w`. -/
noncomputable def muBox {m : ℕ} (h : ℝ) (n0 LO LC : ℕ) (z : Fin m → ℝ) : Fin m → ℝ :=
  (X.pBox h LO LC)⁻¹ • ((X.JDT h)⁻¹ • (X.VBox h n0 LO z *ᵥ (X.KBox h LC *ᵥ X.wBox h LO)))

/-- Box-conditioned covariance
`C_OO^box := p_box⁻¹ J_DT⁻¹ V^{(L_O)} K_{L_C} V^{(L_O)ᵀ} − μ^box μ^boxᵀ`. -/
noncomputable def covBox {m : ℕ} (h : ℝ) (n0 LO LC : ℕ) (z : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  (X.pBox h LO LC)⁻¹ • ((X.JDT h)⁻¹ •
      (X.VBox h n0 LO z * X.KBox h LC * (X.VBox h n0 LO z)ᵀ)) -
    vecMulVec (X.muBox h n0 LO LC z) (X.muBox h n0 LO LC z)

end ReversibleCTMC

/-! ## Truncated Hausdorff moment matrices (Theorem 2.3(3)) -/

/-- `H₀(m) := [m_{i+j}]_{i,j=0}^K`. -/
def hankel0 (m : ℕ → ℝ) (K : ℕ) : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ :=
  Matrix.of fun i j => m (i.val + j.val)

/-- `L_{ρ(1−ρ)}(m) := [m_{i+j+1} − m_{i+j+2}]_{i,j=0}^{K−1}`. -/
def hankelL (m : ℕ → ℝ) (K : ℕ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j => m (i.val + j.val + 1) - m (i.val + j.val + 2)

/-- `H₁(m) := [m_{i+j+1}]_{i,j=0}^K`. -/
def hankel1 (m : ℕ → ℝ) (K : ℕ) : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ :=
  Matrix.of fun i j => m (i.val + j.val + 1)

/-- `H₀^{(K)}(m) − H₁(m) := [m_{i+j} − m_{i+j+1}]_{i,j=0}^K`. -/
def hankelD (m : ℕ → ℝ) (K : ℕ) : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ :=
  Matrix.of fun i j => m (i.val + j.val) - m (i.val + j.val + 1)

/-- The order-`d` truncated Hausdorff linear matrix inequalities on `[0,1]`: for `d = 2K`,
`H₀ ⪰ 0` and `L_{ρ(1−ρ)} ⪰ 0`; for `d = 2K+1`, `H₁ ⪰ 0` and `H₀^{(K)} − H₁ ⪰ 0`. -/
def HausdorffLMI (m : ℕ → ℝ) (d : ℕ) : Prop :=
  (Even d → (hankel0 m (d / 2)).PosSemidef ∧ (hankelL m (d / 2)).PosSemidef) ∧
  (Odd d → (hankel1 m (d / 2)).PosSemidef ∧ (hankelD m (d / 2)).PosSemidef)

/-! ## Explicit gateway-blindness twins (Theorem 2.7) -/

/-- `A := [[−2, 1], [1, −1]]`. -/
def twinA : Matrix (Fin 2) (Fin 2) ℝ := !![-2, 1; 1, -1]
/-- `E₁ := diag(1, 0)`. -/
def twinE1 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
/-- `R := (1/13) [[12, −5], [5, 12]]`. -/
noncomputable def twinR : Matrix (Fin 2) (Fin 2) ℝ := !![12 / 13, -5 / 13; 5 / 13, 12 / 13]
/-- `A' := R A Rᵀ`. -/
noncomputable def twinA' : Matrix (Fin 2) (Fin 2) ℝ := twinR * twinA * twinRᵀ
/-- `E₂ := diag(12/7, 5/17)`. -/
noncomputable def twinE2 : Matrix (Fin 2) (Fin 2) ℝ := !![12 / 7, 0; 0, 5 / 17]
/-- `a := (1/2)(1, 1)`. -/
noncomputable def twinVecA : Fin 2 → ℝ := ![1 / 2, 1 / 2]
/-- `S⁽¹⁾ := [[A, E₁], [E₁, A]]`. -/
def twinS1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := fromBlocks twinA twinE1 twinE1 twinA
/-- `S⁽²⁾ := [[A', E₂], [E₂, A']]`. -/
noncomputable def twinS2 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  fromBlocks twinA' twinE2 twinE2 twinA'
/-- `√π₁ := (a, a)`. -/
noncomputable def twinSqrtPi1 : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim twinVecA twinVecA
/-- `√π₂ := (a', a')` with `a' := R a`. -/
noncomputable def twinSqrtPi2 : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim (twinR *ᵥ twinVecA) (twinR *ᵥ twinVecA)
/-- Undo the stationary similarity: `Q = Π^{-1/2} S Π^{1/2}`, entrywise `S_ij √π_j / √π_i`. -/
noncomputable def unsymmetrize {n : Type*} (S : Matrix n n ℝ) (r : n → ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j => S i j * r j / r i

/-! ## The symmetric 4-state cycle (Theorem 2.5(1)) -/

/-- Unit intra-macrostate edges and `Q_OC = Q_CO = I₂`. -/
def cycle4Q : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  fromBlocks !![-2, 1; 1, -2] 1 1 !![-2, 1; 1, -2]

/-! ## Open-channel pore blocker (Theorem 2.9) -/

/-- Augment an apo generator `Q₀` on `O ⊕ C` with one blocked state `B` (the new closed state
`Sum.inr (Sum.inr ())`), linked to every open state: `O_i → B` at rate `k_on[L]`, `B → O_i` at
rate `koff_i`, all apo rates unchanged. -/
def blockerQ {O C : Type*} [Fintype O] [DecidableEq O] (Q0 : Matrix (O ⊕ C) (O ⊕ C) ℝ)
    (kon : ℝ) (koff : O → ℝ) : Matrix (O ⊕ (C ⊕ Unit)) (O ⊕ (C ⊕ Unit)) ℝ :=
  Matrix.of fun i j =>
    match i, j with
    | Sum.inl o, Sum.inl o' => Q0 (Sum.inl o) (Sum.inl o') - if o = o' then kon else 0
    | Sum.inl o, Sum.inr (Sum.inl c) => Q0 (Sum.inl o) (Sum.inr c)
    | Sum.inl _, Sum.inr (Sum.inr _) => kon
    | Sum.inr (Sum.inl c), Sum.inl o => Q0 (Sum.inr c) (Sum.inl o)
    | Sum.inr (Sum.inl c), Sum.inr (Sum.inl c') => Q0 (Sum.inr c) (Sum.inr c')
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => 0
    | Sum.inr (Sum.inr _), Sum.inl o => koff o
    | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr _), Sum.inr (Sum.inr _) => -∑ o, koff o

end GatingSDP
