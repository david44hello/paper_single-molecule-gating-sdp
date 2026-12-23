-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Defs.Model

/-!
# Matrix formulas (Section 2)

The closed-form expressions of the paper for means, second moments and covariances, used only in the
steps of the proofs. That they are the means and covariances of the chain is proved in the folder
`Proofs`. The compared theorems in `GatingSDP.Paper.Theorems` need only `GatingSDP.Defs.Model`.
-/

@[expose] public section

namespace GatingSDP

open Matrix MeasureTheory ProbabilityTheory Filter Topology

namespace ReversibleCTMC

variable {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C]
variable (X : ReversibleCTMC O C)

/-! ## The symmetrized generator and the boundary flux (Definition 2.1) -/

/-- Block `Q_CO`. -/
def QCO : Matrix C O ℝ := X.Q.toBlocks₂₁

/-! ## Pillar I in continuous time (Theorem 2.2) -/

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

/-- `u_C^DT := M_CO Π_O^{1/2} 𝟙_O`. -/
noncomputable def uCDT (h : ℝ) : C → ℝ := X.MCO h *ᵥ X.aO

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

/-! ## The stationary chain as a process (Section 2.1) -/

/-- Entry distribution of open dwells, `p_O^in := J⁻¹ Π_O^{1/2} u_O`. -/
noncomputable def pInO (o : O) : ℝ := X.J⁻¹ * (X.uO o * X.aO o)

/-- Exit rates of open dwells, `r_O^out := Π_O^{-1/2} u_O`. -/
noncomputable def rOutO (o : O) : ℝ := X.uO o / X.aO o

/-- The same chain with the names of the two classes exchanged: its open states are the closed
states of `X`. -/
def swap : ReversibleCTMC C O where
  Q := X.Q.submatrix Sum.swap Sum.swap
  pi := fun i => X.pi i.swap
  offDiag_nonneg := fun i j hij => X.offDiag_nonneg _ _ fun he =>
    hij (Sum.swap_leftInverse.injective he)
  rowSum_zero := fun i => by
    rw [← X.rowSum_zero i.swap]
    exact (Equiv.sumComm C O).sum_comp fun j => X.Q i.swap j
  pi_pos := fun i => X.pi_pos _
  pi_sum_one := by
    rw [← X.pi_sum_one]
    exact (Equiv.sumComm C O).sum_comp X.pi
  detailedBalance := fun i j => X.detailedBalance _ _
  irreducible := fun i j => by
    have key : ∀ a b, Relation.ReflTransGen (fun a b => 0 < X.Q a b) a b →
        Relation.ReflTransGen (fun a b => 0 < X.Q.submatrix Sum.swap Sum.swap a b)
          a.swap b.swap := by
      intro a b hab
      induction hab with
      | refl => exact .refl
      | tail _ hbc ih =>
        exact ih.tail (by simpa only [Matrix.submatrix_apply, Sum.swap_swap] using hbc)
    simpa only [Sum.swap_swap] using key _ _ (X.irreducible i.swap j.swap)

end ReversibleCTMC

end GatingSDP
