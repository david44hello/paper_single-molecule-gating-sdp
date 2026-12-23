-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Proofs.SmallTaylor

/-! # Continuity of matrix operations at a distinguished step size -/

open Matrix Filter Topology NormedSpace Asymptotics
namespace GatingSDP.SmallStep
noncomputable section

variable {n m p : Type*} {t : ℝ}

public theorem ca_mm {A : ℝ → Matrix m n ℝ} {B : ℝ → Matrix n p ℝ} [Fintype n]
    (ha : ContinuousAt A t) (hb : ContinuousAt B t) :
    ContinuousAt (fun h => A h * B h) t :=
  (continuous_fst.matrix_mul continuous_snd).continuousAt.comp (ha.prodMk hb)

public theorem ca_mv {A : ℝ → Matrix m n ℝ} {v : ℝ → n → ℝ} [Fintype n]
    (ha : ContinuousAt A t) (hv : ContinuousAt v t) :
    ContinuousAt (fun h => A h *ᵥ v h) t :=
  (continuous_fst.matrix_mulVec continuous_snd).continuousAt.comp (ha.prodMk hv)

public theorem ca_vm {A : ℝ → Matrix m n ℝ} {v : ℝ → m → ℝ} [Fintype m]
    (hv : ContinuousAt v t) (ha : ContinuousAt A t) :
    ContinuousAt (fun h => v h ᵥ* A h) t :=
  (continuous_fst.matrix_vecMul continuous_snd).continuousAt.comp (hv.prodMk ha)

public theorem ca_outer {u : ℝ → m → ℝ} {v : ℝ → n → ℝ}
    (hu : ContinuousAt u t) (hv : ContinuousAt v t) :
    ContinuousAt (fun h => vecMulVec (u h) (v h)) t :=
  (continuous_fst.matrix_vecMulVec continuous_snd).continuousAt.comp (hu.prodMk hv)

public theorem ca_dot {u v : ℝ → n → ℝ} [Fintype n]
    (hu : ContinuousAt u t) (hv : ContinuousAt v t) :
    ContinuousAt (fun h => u h ⬝ᵥ v h) t :=
  (continuous_fst.dotProduct continuous_snd).continuousAt.comp (hu.prodMk hv)

public theorem ca_tr {A : ℝ → Matrix m n ℝ} (ha : ContinuousAt A t) :
    ContinuousAt (fun h => (A h)ᵀ) t :=
  continuous_id.matrix_transpose.continuousAt.comp ha

public theorem ca_entry {A : ℝ → Matrix m n ℝ} (ha : ContinuousAt A t) (i : m) (j : n) :
    ContinuousAt (fun h => A h i j) t :=
  (continuous_id.matrix_elem i j).continuousAt.comp ha

public theorem ca_matrix {A : ℝ → Matrix m n ℝ}
    (ha : ∀ i j, ContinuousAt (fun h => A h i j) t) : ContinuousAt A t :=
  continuousAt_pi.mpr fun i => continuousAt_pi.mpr (ha i)

public theorem ca_inv [Fintype n] [DecidableEq n] {A : ℝ → Matrix n n ℝ}
    (ha : ContinuousAt A t) (h : (A t).det ≠ 0) : ContinuousAt (fun s => (A s)⁻¹) t := by
  have hc : ContinuousAt Ring.inverse (A t).det := by
    simp only [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext fun _ => Ring.inverse_eq_inv _]
    exact continuousAt_inv₀ h
  exact (continuousAt_matrix_inv _ hc).comp ha

public theorem evt_unit [Fintype n] [DecidableEq n] {A : ℝ → Matrix n n ℝ}
    (ha : ContinuousAt A t) (h : (A t).det ≠ 0) :
    ∀ᶠ s in 𝓝 t, IsUnit (A s).det := by
  have hc : ContinuousAt (fun s => (A s).det) t := continuous_id.matrix_det.continuousAt.comp ha
  exact (hc.eventually_ne h).mono fun _ hn => isUnit_iff_ne_zero.mpr hn

end
end GatingSDP.SmallStep
