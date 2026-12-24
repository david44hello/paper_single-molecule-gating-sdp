-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Proofs.SmallKernel

/-! # Regularity of the scaled and fixed probe families -/

open Matrix Filter Topology NormedSpace Asymptotics
namespace GatingSDP.SmallStep
noncomputable section

variable {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C]
    (X : ReversibleCTMC O C) {m : ℕ}

private theorem regular_probes (n0 : ℕ) (z : ℝ → Fin m → ℝ)
    (D : ℝ → Matrix (O ⊕ C) (O ⊕ C) ℝ) (hd : ContinuousAt D 0)
    (hM : ∀ h, X.M h = 1 + h • D h)
    (q : ℝ → ℝ) (hq : ∀ h, 0 < h → q h ≠ 0)
    (A : Fin m → ℝ → Matrix O O ℝ)
    (hA : ∀ i, ContinuousAt (A i) 0) (h0 : ∀ i, (A i 0).det ≠ 0)
    (hdA : ∀ h i, 1 - z h i • X.MOO h = q h • A i h) :
    ∃ V : ℝ → Matrix (Fin m) O ℝ, ContinuousAt V 0 ∧
      ∀ᶠ h in 𝓝[>] (0 : ℝ), X.VODT h n0 (z h) = (h / q h) • V h := by
  let v (h : ℝ) := (D h).toBlocks₁₂ *ᵥ X.aC
  let w (h : ℝ) := v h ᵥ* (X.MOO h) ^ (n0 - 1)
  let V (h : ℝ) := Matrix.of fun i => w h ᵥ* (A i h)⁻¹
  have hv : ContinuousAt v 0 :=
    ca_mv (ca_matrix (A := fun h => (D h).toBlocks₁₂)
      fun i j => ca_entry hd (.inl i) (.inr j)) continuousAt_const
  have hm : ContinuousAt X.M 0 := by
    rw [funext hM]
    exact continuousAt_const.add (continuousAt_id.smul hd)
  have hm' : ContinuousAt X.MOO 0 :=
    ca_matrix fun i j => ca_entry hm (.inl i) (.inl j)
  have hw : ContinuousAt w 0 := ca_vm hv (hm'.pow _)
  refine ⟨V, ca_matrix fun i j => continuousAt_pi.mp
    (ca_vm hw (ca_inv (hA i) (h0 i))) j, ?_⟩
  have hall : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ i, IsUnit (A i h).det :=
    eventually_all.mpr fun i => evt_unit (hA i) (h0 i)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hall] with h hh hi
  have hB : X.MOC h = h • (D h).toBlocks₁₂ := by
    rw [ReversibleCTMC.MOC, hM]
    ext i j
    change (1 + h • D h : Matrix (O ⊕ C) (O ⊕ C) ℝ) (Sum.inl i) (Sum.inr j) = _
    simp only [Matrix.add_apply, one_apply, reduceCtorEq, ↓reduceIte, zero_add]
    rfl
  have hu : X.uODT h = h • v h := by rw [ReversibleCTMC.uODT, hB, smul_mulVec]
  ext i j
  rw [ReversibleCTMC.VODT, Matrix.of_apply, hu, hdA, scale_inv _ _ (hi i) (hq h hh),
    smul_vecMul, smul_vecMul, vecMul_smul, smul_smul, ← div_eq_mul_inv]
  rfl

private theorem moo_expansion (D : ℝ → Matrix (O ⊕ C) (O ⊕ C) ℝ)
    (hM : ∀ h, X.M h = 1 + h • D h) (h : ℝ) :
    X.MOO h = 1 + h • (D h).toBlocks₁₁ := by
  rw [ReversibleCTMC.MOO, hM]
  change (1 : Matrix (O ⊕ C) (O ⊕ C) ℝ).submatrix Sum.inl Sum.inl +
    h • (D h).toBlocks₁₁ = _
  rw [submatrix_one _ Sum.inl_injective]

public theorem scaled_probes [Nonempty C] (n0 : ℕ) (s : Fin m → ℝ) (hs : ∀ i, 0 < s i)
    (D : ℝ → Matrix (O ⊕ C) (O ⊕ C) ℝ) (hd : ContinuousAt D 0) (hd0 : D 0 = X.S)
    (hM : ∀ h, X.M h = 1 + h • D h) :
    ∃ V : ℝ → Matrix (Fin m) O ℝ, ContinuousAt V 0 ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ),
      X.VODT h n0 (fun i => Real.exp (-s i * h)) = V h := by
  let z (i : Fin m) (h : ℝ) := Real.exp (-s i * h)
  let A (i : Fin m) (h : ℝ) := -(dslope (z i) 0 h) • (1 : Matrix O O ℝ) -
    z i h • (D h).toBlocks₁₁
  have hz (i : Fin m) : HasDerivAt (z i) (-s i) 0 := by
    simpa [z] using ((hasDerivAt_id' (0 : ℝ)).const_mul (-s i)).exp
  have ha (i : Fin m) : ContinuousAt (A i) 0 :=
    ((continuousAt_dslope_same.mpr (hz i).differentiableAt).neg.smul continuousAt_const).sub
      ((hz i).continuousAt.smul (ca_matrix (A := fun h => (D h).toBlocks₁₁)
        fun i j => ca_entry hd (.inl i) (.inl j)))
  have h0 (i : Fin m) : (A i 0).det ≠ 0 := by
    have hi : A i 0 = s i • (1 : Matrix O O ℝ) - X.SOO := by
      dsimp only [A]
      rw [dslope_same, (hz i).deriv, neg_neg, show z i 0 = 1 by simp [z], one_smul, hd0]
      rfl
    rw [hi]
    exact (probe_invertible _ X.open_pd _ (hs i).le).ne_zero
  have eq (h : ℝ) (i : Fin m) : 1 - z i h • X.MOO h = h • A i h := by
    have hz' : h * dslope (z i) 0 h = z i h - 1 := by
      simpa only [sub_zero, smul_eq_mul, show z i 0 = 1 by simp [z]] using
        sub_smul_dslope (z i) 0 h
    rw [moo_expansion X D hM]
    dsimp only [A]
    rw [smul_sub, smul_smul, mul_neg, hz']
    module
  obtain ⟨V, hv, he⟩ := regular_probes X n0 (fun h i => z i h) D hd hM id
    (fun _ hp => hp.ne') A ha h0 eq
  refine ⟨V, hv, ?_⟩
  filter_upwards [self_mem_nhdsWithin, he] with h hh hV
  simpa only [id, div_self (show 0 < h from hh).ne', one_smul] using hV

public theorem fixed_probes (n0 : ℕ) (z : Fin m → ℝ) (hz : ∀ i, 0 < z i ∧ z i < 1)
    (D : ℝ → Matrix (O ⊕ C) (O ⊕ C) ℝ) (hd : ContinuousAt D 0)
    (hM : ∀ h, X.M h = 1 + h • D h) :
    ∃ V : ℝ → Matrix (Fin m) O ℝ, ContinuousAt V 0 ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ),
      X.VODT h n0 z = h • V h := by
  let A (i : Fin m) (h : ℝ) := 1 - z i • X.MOO h
  have hm : ContinuousAt X.M 0 := by
    rw [funext hM]
    exact continuousAt_const.add (continuousAt_id.smul hd)
  have hm' : ContinuousAt X.MOO 0 :=
    ca_matrix fun i j => ca_entry hm (.inl i) (.inl j)
  have ha (i : Fin m) : ContinuousAt (A i) 0 :=
    continuousAt_const.sub ((show ContinuousAt (fun _ : ℝ => z i) 0 from continuousAt_const).smul hm')
  have h0 (i : Fin m) : (A i 0).det ≠ 0 := by
    have hi : A i 0 = (1 - z i) • (1 : Matrix O O ℝ) := by
      simp [A, moo_expansion X D hM, sub_smul]
    rw [hi]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (PosDef.one.smul (sub_pos.mpr (hz i).2)).isUnit).ne_zero
  simpa only [div_one] using regular_probes X n0 (fun _ => z) D hd hM (fun _ => 1)
    (fun _ _ => one_ne_zero) A ha h0 (fun h i => (one_smul ℝ (A i h)).symm)

end
end GatingSDP.SmallStep
