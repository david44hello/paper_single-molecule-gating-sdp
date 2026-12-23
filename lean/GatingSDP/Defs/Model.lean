-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Logic.Relation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The model: chain, dwells, runs, cones and programs (Section 2)

The definitions that the numbered results of the paper need. The matrix formulas of the paper stand in
`Defs/Formulas.lean`.
-/

@[expose] public section

namespace GatingSDP

open Matrix MeasureTheory ProbabilityTheory Filter Topology

/-- **Section 2.1 setup and Definition 2.1**. A finite irreducible continuous-time Markov chain on
`O ⊕ C` with generator `Q` and strictly positive stationary distribution `pi`, satisfying detailed
balance `π_i Q_ij = π_j Q_ji`. Irreducibility: every state reaches every state along transitions of
positive rate. -/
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
/-- `Π^{1/2} 𝟙 = (√π_i)_i`. -/ noncomputable def sqrtPi : O ⊕ C → ℝ := fun i => Real.sqrt (X.pi i)
/-- The symmetrized generator `S := Π^{1/2} Q Π^{-1/2}`, entrywise `√π_i Q_ij / √π_j`. -/
noncomputable def S : Matrix (O ⊕ C) (O ⊕ C) ℝ :=
  Matrix.of fun i j => X.sqrtPi i * X.Q i j / X.sqrtPi j
/-- Block `S_OO`. -/ noncomputable def SOO : Matrix O O ℝ := X.S.toBlocks₁₁
/-- Block `S_OC`. -/ noncomputable def SOC : Matrix O C ℝ := X.S.toBlocks₁₂
/-- Block `S_CO`. -/ noncomputable def SCO : Matrix C O ℝ := X.S.toBlocks₂₁
/-- Block `S_CC`. -/ noncomputable def SCC : Matrix C C ℝ := X.S.toBlocks₂₂
/-- Block `Q_OC`. -/ def QOC : Matrix O C ℝ := X.Q.toBlocks₁₂
/-- `Π_O^{1/2} 𝟙_O`. -/ noncomputable def aO : O → ℝ := fun o => X.sqrtPi (Sum.inl o)
/-- `Π_C^{1/2} 𝟙_C`. -/ noncomputable def aC : C → ℝ := fun c => X.sqrtPi (Sum.inr c)
/-- Symmetrized boundary-flux vector `u_O := S_OC Π_C^{1/2} 𝟙_C`. -/
noncomputable def uO : O → ℝ := X.SOC *ᵥ X.aC
/-- Symmetrized boundary-flux vector `u_C := S_CO Π_O^{1/2} 𝟙_O`. -/
noncomputable def uC : C → ℝ := X.SCO *ᵥ X.aO
/-- Stationary one-way open-to-closed flux `J := π_Oᵀ Q_OC 𝟙_C`. -/
def J : ℝ := ∑ o, ∑ c, X.pi (Sum.inl o) * X.Q (Sum.inl o) (Sum.inr c)
/-- Structural gateway rank `r_gw := rank Q_OC` (Definition 2.1). -/
noncomputable def gatewayRank : ℕ := X.QOC.rank
/-- Total open occupancy `π_O^tot := ∑_{i ∈ 𝒪} π_i`. -/ def piOtot : ℝ := ∑ o, X.pi (Sum.inl o)

/-! ## Pillar I in continuous time (Theorem 2.2) -/
/-- Stationary open-dwell density `f_O(t) := J⁻¹ u_Oᵀ e^{S_OO t} u_O`, for `t ≥ 0`. -/
noncomputable def fO (t : ℝ) : ℝ :=
  X.J⁻¹ * (X.uO ⬝ᵥ (NormedSpace.exp (t • X.SOO) *ᵥ X.uO))
/-- Stationary closed-dwell density `f_C(t) := J⁻¹ u_Cᵀ e^{S_CC t} u_C`, for `t ≥ 0`. -/
noncomputable def fC (t : ℝ) : ℝ :=
  X.J⁻¹ * (X.uC ⬝ᵥ (NormedSpace.exp (t • X.SCC) *ᵥ X.uC))

/-! ## Pillar II in continuous time (Theorems 2.4, 2.5) -/
/-- Joint density of an open dwell, the following closed dwell and the next open dwell,
`J⁻¹ u_Oᵀ e^{S_OO t₁} S_OC e^{S_CC t_c} S_CO e^{S_OO t₂} u_O`, for times `≥ 0`. -/
noncomputable def fOCO (t1 tc t2 : ℝ) : ℝ :=
  X.J⁻¹ * (X.uO ⬝ᵥ ((NormedSpace.exp (t1 • X.SOO) * X.SOC * NormedSpace.exp (tc • X.SCC) *
    X.SCO * NormedSpace.exp (t2 • X.SOO)) *ᵥ X.uO))

/-! ## Stroboscopic sampling at step `h` (Theorems 2.3, 2.4(3)–(4), 2.6) -/
/-- Stroboscopic transition matrix `P := e^{Q h}`, for `h ≥ 0`. -/
noncomputable def P (h : ℝ) : Matrix (O ⊕ C) (O ⊕ C) ℝ := NormedSpace.exp (h • X.Q)
/-- `M := Π^{1/2} P Π^{-1/2} = e^{S h}`. -/
noncomputable def M (h : ℝ) : Matrix (O ⊕ C) (O ⊕ C) ℝ := NormedSpace.exp (h • X.S)
/-- Block `M_OO`. -/ noncomputable def MOO (h : ℝ) : Matrix O O ℝ := (X.M h).toBlocks₁₁
/-- Block `M_OC`. -/ noncomputable def MOC (h : ℝ) : Matrix O C ℝ := (X.M h).toBlocks₁₂
/-- Block `M_CO`. -/ noncomputable def MCO (h : ℝ) : Matrix C O ℝ := (X.M h).toBlocks₂₁
/-- Block `M_CC`. -/ noncomputable def MCC (h : ℝ) : Matrix C C ℝ := (X.M h).toBlocks₂₂
/-- Block `P_OC`. -/ noncomputable def POC (h : ℝ) : Matrix O C ℝ := (X.P h).toBlocks₁₂
/-- `u_O^DT := M_OC Π_C^{1/2} 𝟙_C`. -/ noncomputable def uODT (h : ℝ) : O → ℝ := X.MOC h *ᵥ X.aC
/-- `J_DT := π_Cᵀ P_CO 𝟙_O`. -/
noncomputable def JDT (h : ℝ) : ℝ :=
  ∑ c, ∑ o, X.pi (Sum.inr c) * X.P h (Sum.inr c) (Sum.inl o)
/-- `K_{L_C} := M_OC (I − M_CC^{L_C}) (I − M_CC)⁻¹ M_CO`. -/
noncomputable def KBox (h : ℝ) (LC : ℕ) : Matrix O O ℝ :=
  X.MOC h * ((1 - X.MCC h ^ LC) * (1 - X.MCC h)⁻¹) * X.MCO h
/-- `(V^{(L_O)})_{a,:} := (u_O^DT)ᵀ ∑_{n=n₀}^{L_O} z_a^{n−n₀} M_OO^{n−1}`, for `n₀ ≥ 1`. -/
noncomputable def VBox {m : ℕ} (h : ℝ) (n0 LO : ℕ) (z : Fin m → ℝ) : Matrix (Fin m) O ℝ :=
  Matrix.of fun a => X.uODT h ᵥ* ∑ n ∈ Finset.Icc n0 LO, (z a) ^ (n - n0) • (X.MOO h) ^ (n - 1)
/-- `w := ∑_{n=1}^{L_O} M_OO^{n−1} u_O^DT`. -/
noncomputable def wBox (h : ℝ) (LO : ℕ) : O → ℝ :=
  ∑ n ∈ Finset.Icc 1 LO, (X.MOO h) ^ (n - 1) *ᵥ X.uODT h
/-- `ξ` is a stationary version of the chain `X` on the probability space `(Ω, Pr)`, observed from
time `0` on: the state at each time is measurable, every path is continuous from the right, and at
times `0 ≤ t₀ ≤ t₁ ≤ ⋯ ≤ t_n` the states are `i₀, …, i_n` with probability
`π(i₀) ∏_k P(t_{k+1} − t_k)(i_k, i_{k+1})`, where `P(h) = e^{Q h}`. -/
structure IsStationaryChain {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω)
    (ξ : ℝ → Ω → O ⊕ C) : Prop where
  measurable : ∀ t, 0 ≤ t → ∀ i, MeasurableSet {ω | ξ t ω = i}
  rightContinuous : ∀ ω t, 0 ≤ t → ∀ᶠ r in 𝓝[>] t, ξ r ω = ξ t ω
  law : ∀ (n : ℕ) (t : ℕ → ℝ) (i : ℕ → O ⊕ C), 0 ≤ t 0 → Monotone t →
    Pr {ω | ∀ k ≤ n, ξ (t k) ω = i k} =
      ENNReal.ofReal (X.pi (i 0) * ∏ k ∈ Finset.range n, X.P (t (k + 1) - t k) (i k) (i (k + 1)))
/-- Joint density of an open dwell and the closed dwell after it,
`J⁻¹ u_Oᵀ e^{S_OO t} S_OC e^{S_CC t_c} u_C`, for times `≥ 0`. -/
noncomputable def fOC (t tc : ℝ) : ℝ :=
  X.J⁻¹ * (X.uO ⬝ᵥ ((NormedSpace.exp (t • X.SOO) * X.SOC * NormedSpace.exp (tc • X.SCC)) *ᵥ X.uC))
/-- Joint density of a closed dwell and the open dwell after it,
`J⁻¹ u_Cᵀ e^{S_CC t_c} S_CO e^{S_OO t} u_O`, for times `≥ 0`. -/
noncomputable def fCO (tc t : ℝ) : ℝ :=
  X.J⁻¹ * (X.uC ⬝ᵥ ((NormedSpace.exp (tc • X.SCC) * X.SCO * NormedSpace.exp (t • X.SOO)) *ᵥ X.uO))
/-- Joint density of a closed dwell, the open dwell after it and the next closed dwell, for times `≥
0`. -/
noncomputable def fCOC (t1 t t2 : ℝ) : ℝ :=
  X.J⁻¹ * (X.uC ⬝ᵥ ((NormedSpace.exp (t1 • X.SCC) * X.SCO * NormedSpace.exp (t • X.SOO) *
    X.SOC * NormedSpace.exp (t2 • X.SCC)) *ᵥ X.uC))
/-- Discrete run-entry rate `r_entry(h) := J_DT(h) / h`, for `h > 0` (Proposition 2.11). -/
noncomputable def rEntry (h : ℝ) : ℝ := X.JDT h / h

end ReversibleCTMC

section
variable {O C Ω ι : Type*} {m k : ℕ}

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
/-- The order-`d` truncated Hausdorff linear matrix inequalities on `[0,1]`: for `d = 2K`, `H₀ ⪰ 0`
and `L_{ρ(1−ρ)} ⪰ 0`; for `d = 2K+1`, `H₁ ⪰ 0` and `H₀^{(K)} − H₁ ⪰ 0`. -/
def HausdorffLMI (m : ℕ → ℝ) (d : ℕ) : Prop :=
  (Even d → (hankel0 m (d / 2)).PosSemidef ∧ (hankelL m (d / 2)).PosSemidef) ∧
  (Odd d → (hankel1 m (d / 2)).PosSemidef ∧ (hankelD m (d / 2)).PosSemidef)

/-! ## Explicit gateway-blindness twins (Theorem 2.7) -/
/-- `A := [[−2, 1], [1, −1]]`. -/ def twinA : Matrix (Fin 2) (Fin 2) ℝ := !![-2, 1; 1, -1]
/-- `E₁ := diag(1, 0)`. -/ def twinE1 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
/-- `R := (1/13) [[12, −5], [5, 12]]`. -/
noncomputable def twinR : Matrix (Fin 2) (Fin 2) ℝ := !![12 / 13, -5 / 13; 5 / 13, 12 / 13]
/-- `A' := R A Rᵀ`. -/ noncomputable def twinA' : Matrix (Fin 2) (Fin 2) ℝ := twinR * twinA * twinRᵀ
/-- `E₂ := diag(12/7, 5/17)`. -/
noncomputable def twinE2 : Matrix (Fin 2) (Fin 2) ℝ := !![12 / 7, 0; 0, 5 / 17]
/-- `a := (1/2)(1, 1)`. -/ noncomputable def twinVecA : Fin 2 → ℝ := ![1 / 2, 1 / 2]
/-- `S⁽¹⁾ := [[A, E₁], [E₁, A]]`. -/
def twinS1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := fromBlocks twinA twinE1 twinE1 twinA
/-- `S⁽²⁾ := [[A', E₂], [E₂, A']]`. -/
noncomputable def twinS2 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  fromBlocks twinA' twinE2 twinE2 twinA'
/-- `√π₁ := (a, a)`. -/
noncomputable def twinSqrtPi1 : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim twinVecA twinVecA
/-- `√π₂ := (a', a')` with `a' := R a`. -/
noncomputable def twinSqrtPi2 : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim (twinR *ᵥ twinVecA) (twinR *ᵥ twinVecA)
/-- Undo the stationary similarity: `Q = Π^{-1/2} S Π^{1/2}`, entrywise `S_ij √π_j / √π_i`, `r = √π
> 0`. -/
noncomputable def unsymmetrize {n : Type*} (S : Matrix n n ℝ) (r : n → ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j => S i j * r j / r i
/-- Unit intra-macrostate edges and `Q_OC = Q_CO = I₂`. -/
def cycle4Q : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  fromBlocks !![-2, 1; 1, -2] 1 1 !![-2, 1; 1, -2]
/-- Augment an apo generator `Q₀` on `O ⊕ C` with one blocked state `B` (the new closed state
`Sum.inr (Sum.inr ())`), linked to every open state: `O_i → B` at rate `k_on[L]`, `B → O_i` at rate
`koff_i`, all apo rates unchanged. -/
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
/-- The channel is open at time `t`. -/
def OpenAt (ξ : ℝ → Ω → O ⊕ C) (t : ℝ) : Set Ω := {ω | (ξ t ω).isLeft}
/-- The channel is closed at time `t`. -/
def ClosedAt (ξ : ℝ → Ω → O ⊕ C) (t : ℝ) : Set Ω := {ω | (ξ t ω).isRight}
/-- The channel is open at every time of `[a, b]`. -/
def OpenOn (ξ : ℝ → Ω → O ⊕ C) (a b : ℝ) : Set Ω := {ω | ∀ r ∈ Set.Icc a b, (ξ r ω).isLeft}
/-- The channel is closed at every time of `[a, b]`. -/
def ClosedOn (ξ : ℝ → Ω → O ⊕ C) (a b : ℝ) : Set Ω := {ω | ∀ r ∈ Set.Icc a b, (ξ r ω).isRight}

/-! ## Frames and runs (Theorems 2.3 and 2.4(3), (4)) -/
/-- The frames of a path at step `h > 0`: frame `k` shows the state at time `k h`. -/
def frames (ξ : ℝ → Ω → O ⊕ C) (h : ℝ) (ω : Ω) : ℕ → O ⊕ C := fun k => ξ (k * h) ω
/-- Number of successive open frames from frame `s` on. It is `0` if frame `s` is closed. If no
frame from `s` on is closed, then the value is `0` as well, so a value `≥ 1` always means a run of
exactly that length that is followed by a closed frame. -/
noncomputable def openRun (y : ℕ → O ⊕ C) (s : ℕ) : ℕ := sInf {n | (y (s + n)).isRight}
/-- Number of successive closed frames from frame `s` on, with the same convention. -/
noncomputable def closedRun (y : ℕ → O ⊕ C) (s : ℕ) : ℕ := sInf {n | (y (s + n)).isLeft}
/-- An open run starts at frame `s + 1`: frame `s` is closed and frame `s + 1` is open. -/
def OpenEntry (y : ℕ → O ⊕ C) (s : ℕ) : Prop := (y s).isRight ∧ (y (s + 1)).isLeft
/-- A closed run starts at frame `s + 1`. -/
def ClosedEntry (y : ℕ → O ⊕ C) (s : ℕ) : Prop := (y s).isLeft ∧ (y (s + 1)).isRight
/-- `N_k^O` at an open entry (`OpenEntry y s`): the open run that starts at frame `s + 1`. -/
noncomputable def runO (y : ℕ → O ⊕ C) (s : ℕ) : ℕ := openRun y (s + 1)
/-- `N_k^C`: the closed run that follows it. -/
noncomputable def runOC (y : ℕ → O ⊕ C) (s : ℕ) : ℕ := closedRun y (s + 1 + runO y s)
/-- `N_{k+1}^O`: the next open run. -/
noncomputable def runOCO (y : ℕ → O ⊕ C) (s : ℕ) : ℕ := openRun y (s + 1 + runO y s + runOC y s)
/-- At a closed entry (`ClosedEntry y s`): the closed run that starts at frame `s + 1`. -/
noncomputable def runC (y : ℕ → O ⊕ C) (s : ℕ) : ℕ := closedRun y (s + 1)
/-- The open run that follows it. -/
noncomputable def runCO (y : ℕ → O ⊕ C) (s : ℕ) : ℕ := openRun y (s + 1 + runC y s)
/-- The box event of Theorem 2.4(4) at an open entry: three complete runs with `N_k^O ≤ L_O`,
`N_k^C ≤ L_C`, `N_{k+1}^O ≤ L_O`. -/
def BoxOCO (y : ℕ → O ⊕ C) (s LO LC : ℕ) : Prop :=
  OpenEntry y s ∧ runO y s ∈ Set.Icc 1 LO ∧ runOC y s ∈ Set.Icc 1 LC ∧ runOCO y s ∈ Set.Icc 1 LO
/-- The paired box at an open entry: two complete runs with `N_k^O ≤ L_O`, `N_k^C ≤ L_C`. -/
def BoxOC (y : ℕ → O ⊕ C) (s LO LC : ℕ) : Prop :=
  OpenEntry y s ∧ runO y s ∈ Set.Icc 1 LO ∧ runOC y s ∈ Set.Icc 1 LC
/-- The paired box at a closed entry: two complete runs, closed then open. -/
def BoxCO (y : ℕ → O ⊕ C) (s LO LC : ℕ) : Prop :=
  ClosedEntry y s ∧ runC y s ∈ Set.Icc 1 LC ∧ runCO y s ∈ Set.Icc 1 LO
/-- All complete triples in a recording of the frames `0, …, T − 1`, without a box: the closed frame
that ends the third run is still recorded. -/
def CompleteOCO (y : ℕ → O ⊕ C) (s T : ℕ) : Prop :=
  OpenEntry y s ∧ 1 ≤ runO y s ∧ 1 ≤ runOC y s ∧ 1 ≤ runOCO y s ∧
    s + 1 + runO y s + runOC y s + runOCO y s < T
/-- The masked probe `ψ(n) := 𝟙{n ≥ n₀} z^{n − n₀}` of Theorem 2.4(3). -/
noncomputable def probe (n0 : ℕ) (z : ℝ) (n : ℕ) : ℝ := if n0 ≤ n then z ^ (n - n0) else 0
/-- `‖Σ^{-1/2} x‖₂ = √(xᵀ Σ⁻¹ x)`, for `Σ ≻ 0`. -/
noncomputable def mahal [Fintype ι] [DecidableEq ι] (Sig : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ := √(x ⬝ᵥ (Sig⁻¹ *ᵥ x))
/-- `‖Σ^{1/2} y‖₂ = √(yᵀ Σ y)`, for `Σ ≻ 0`. -/
noncomputable def dualNorm [Fintype ι] (Sig : Matrix ι ι ℝ) (y : ι → ℝ) : ℝ := √(y ⬝ᵥ (Sig *ᵥ y))
/-- The truncated moment cone `𝒦_HH` of order `d`: sequences whose first `d + 1` entries satisfy the
Hausdorff inequalities. The later entries play no role. -/
def khh (d : ℕ) : Set (ℕ → ℝ) := {m | HausdorffLMI m d}
/-- The objective `‖Σ^{-1/2}(m − m̂)‖₂`, `Σ ≻ 0`, on the observed moments `m_i`, `i ∈ I`. The
moments outside `I` are free latent variables. -/
noncomputable def objHH (I : Finset ℕ) (Sig : Matrix I I ℝ) (mhat : I → ℝ) (m : ℕ → ℝ) : ℝ :=
  mahal Sig (fun i => m i - mhat i)
/-- `z_HH := inf {‖Σ^{-1/2}(m − m̂)‖₂ : m ∈ 𝒦_HH}`, for `Σ ≻ 0`. -/
noncomputable def zHH (d : ℕ) (I : Finset ℕ) (Sig : Matrix I I ℝ) (mhat : I → ℝ) : ℝ :=
  ⨅ m : khh d, objHH I Sig mhat m
/-- Index pairs `(i, j)` with `i ≤ j`. -/
abbrev SymIdx (m : ℕ) : Type := {p : Fin m × Fin m // p.1 ≤ p.2}
/-- `svec`: the entries `A_{ij}`, `i ≤ j`, of a symmetric matrix, off-diagonal ones times `√2`. -/
noncomputable def svec {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) : SymIdx m → ℝ :=
  fun p => if p.1.1 = p.1.2 then A p.1.1 p.1.2 else √2 * A p.1.1 p.1.2
/-- `z_PSD := min {‖Σ_C^{-1/2} svec(C − Ĉ)‖₂ : C ⪰ 0}`, for `Σ_C ≻ 0` and symmetric `Ĉ`. -/
noncomputable def zPSD {m : ℕ} (Sig : Matrix (SymIdx m) (SymIdx m) ℝ)
    (Chat : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  ⨅ Cm : {Cm : Matrix (Fin m) (Fin m) ℝ // Cm.PosSemidef}, mahal Sig (svec (Cm.1 - Chat))
/-- The confidence ellipsoid `ℰ_z(Ĉ) := {C : ‖Σ_C^{-1/2} svec(C − Ĉ)‖₂ ≤ z}` of symmetric matrices,
for `Σ_C ≻ 0` and symmetric `Ĉ`. -/
def ellipsoidC {m : ℕ} (Sig : Matrix (SymIdx m) (SymIdx m) ℝ) (Chat : Matrix (Fin m) (Fin m) ℝ)
    (z : ℝ) : Set (Matrix (Fin m) (Fin m) ℝ) :=
  {Cm | Cm.IsSymm ∧ mahal Sig (svec (Cm - Chat)) ≤ z}
/-- Numerator `vᵀ Uᵀ Ĉ U v`. -/
noncomputable def sweepN (Chat : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin m) (Fin k) ℝ)
    (v : Fin k → ℝ) : ℝ := v ⬝ᵥ ((Uᵀ * Chat * U) *ᵥ v)
/-- Denominator `‖Σ_C^{1/2} svec(U v vᵀ Uᵀ)‖₂`. -/
noncomputable def sweepD (Sig : Matrix (SymIdx m) (SymIdx m) ℝ) (U : Matrix (Fin m) (Fin k) ℝ)
    (v : Fin k → ℝ) : ℝ := dualNorm Sig (svec (U * vecMulVec v v * Uᵀ))
/-- The direction `v(θ) = (cos θ, sin θ)`. -/
noncomputable def angleVec (θ : ℝ) : Fin 2 → ℝ := ![Real.cos θ, Real.sin θ]
/-- The ratio in the angle sweep. -/
noncomputable def sweepRatio (Sig : Matrix (SymIdx m) (SymIdx m) ℝ)
    (Chat : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin m) (Fin 2) ℝ) (θ : ℝ) : ℝ :=
  sweepN Chat U (angleVec θ) / sweepD Sig U (angleVec θ)
/-- `z_{r ≤ 2}(U) := min_{θ ∈ [0, π)}` of the ratio, for `Σ_C ≻ 0`, symmetric `Ĉ` and `Uᵀ U = I`. -/
noncomputable def zAngle (Sig : Matrix (SymIdx m) (SymIdx m) ℝ) (Chat : Matrix (Fin m) (Fin m) ℝ)
    (U : Matrix (Fin m) (Fin 2) ℝ) : ℝ :=
  ⨅ θ : Set.Ico (0 : ℝ) Real.pi, sweepRatio Sig Chat U θ
/-- The standard normal distribution function `Φ`. -/
noncomputable def Phi (x : ℝ) : ℝ := ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x
/-- The masked probe `𝟙{t ≥ t₀} e^{−s (t − t₀)}` of a dwell time `t`. -/
noncomputable def expProbe (t0 s t : ℝ) : ℝ := if t0 ≤ t then Real.exp (-s * (t - t0)) else 0
/-- Means `∫_0^∞ φ_a f` of the probes for a dwell density `f`. Here and in the next three definitions the integrals
have to converge, as they do for bounded measurable probes. Otherwise Lean gives `0`. -/
noncomputable def meanOf {m : ℕ} (f : ℝ → ℝ) (φ : Fin m → ℝ → ℝ) : Fin m → ℝ :=
  fun a => ∫ t in Set.Ioi 0, φ a t * f t
/-- `𝔼[φ_a(T) χ_b(T')]` for the joint density `F` of a dwell `T` and the dwell `T'` after it. -/
noncomputable def gramPair {m k : ℕ} (F : ℝ → ℝ → ℝ) (φ : Fin m → ℝ → ℝ) (χ : Fin k → ℝ → ℝ) :
    Matrix (Fin m) (Fin k) ℝ :=
  Matrix.of fun a b => ∫ t in Set.Ioi 0, ∫ t' in Set.Ioi 0, φ a t * χ b t' * F t t'
/-- `𝔼[φ_a(T₁) χ_b(T₂)]` for the joint density `F` of three successive dwells `T₁, T', T₂`. -/
noncomputable def gramTriple {m k : ℕ} (F : ℝ → ℝ → ℝ → ℝ) (φ : Fin m → ℝ → ℝ)
    (χ : Fin k → ℝ → ℝ) : Matrix (Fin m) (Fin k) ℝ :=
  Matrix.of fun a b => ∫ t1 in Set.Ioi 0, ∫ t' in Set.Ioi 0, ∫ t2 in Set.Ioi 0,
    φ a t1 * χ b t2 * F t1 t' t2
/-- Covariance matrix of the probes of a dwell with density `f` and the next dwell of the same
class, for the joint density `F` with the dwell between them (both marginals of `F` are `f`). -/
noncomputable def covTriple {m : ℕ} (f : ℝ → ℝ) (F : ℝ → ℝ → ℝ → ℝ) (φ : Fin m → ℝ → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  gramTriple F φ φ - vecMulVec (meanOf f φ) (meanOf f φ)
/-- Covariance matrix of the probes `ψ_a(N_k^O)` and `ψ_b(N_{k+1}^O)` of two successive open runs of
the frames, given an event `E` of positive probability at which an open run starts at frame `s + 1`.
-/
noncomputable def covRuns [MeasurableSpace Ω] {m : ℕ} (Pr : Measure Ω) (y : Ω → ℕ → O ⊕ C) (s : ℕ) (E : Set Ω)
    (ψ : Fin m → ℕ → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun a b => cov[fun ω => ψ a (runO (y ω) s), fun ω => ψ b (runOCO (y ω) s); Pr[|E]]
/-- The data of Remark 2.10: two open states without a direct transition, with conditional apo
occupancies `(0.99, 0.01)` and exit rates `(0.01, 100)`, and the reversible blocker with
`k_on[L] = 2`. -/
def MedianExample (X0 : ReversibleCTMC (Fin 2) (Fin 1)) (XL : ReversibleCTMC (Fin 2) (Fin 1 ⊕ Unit)) :
    Prop :=
  X0.Q (Sum.inl 0) (Sum.inl 1) = 0 ∧ X0.Q (Sum.inl 0) (Sum.inr 0) = 1 / 100 ∧
    X0.Q (Sum.inl 1) (Sum.inr 0) = 100 ∧ X0.pi (Sum.inl 0) / X0.piOtot = 99 / 100 ∧
    ∃ c, 0 < c ∧ XL.Q = blockerQ X0.Q 2 fun o => c * X0.pi (Sum.inl o)

end

end GatingSDP
