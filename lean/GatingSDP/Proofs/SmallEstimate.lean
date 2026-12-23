-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Proofs.SmallProbes

/-! # Small-step rank inflation at a rank-one continuous gateway -/

open Matrix Filter Topology Asymptotics
namespace GatingSDP.ReversibleCTMC
open SmallStep

private theorem order_from_extension (f g : ℝ → ℝ) (n : ℕ) (hc : ContinuousAt g 0)
    (he : ∀ᶠ h in 𝓝[>] (0 : ℝ), f h = h ^ n * g h) :
    f =O[𝓝[>] 0] (fun h => h ^ n) := by
  apply isBigO_of_div_tendsto_nhds _ (g 0)
  · refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin, he] with h hh hf
    simp only [Pi.div_apply, hf, mul_div_cancel_left₀ _ (pow_ne_zero n (show 0 < h from hh).ne')]
  · filter_upwards [he] with h hf hn
    rw [hf, hn, zero_mul]

variable {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C]

public theorem thm_2_6_2_proof [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) (hr : X.gatewayRank = 1)
    (n0 : ℕ) (_hn0 : 1 ≤ n0) {m : ℕ} (s : Fin m → ℝ) (hs : ∀ a, 0 < s a) (z : Fin m → ℝ)
    (hz : ∀ a, 0 < z a ∧ z a < 1) (a b : Fin m) :
    (fun h => X.covOODT h (X.VODT h n0 (fun c => Real.exp (-s c * h))) a b) =O[𝓝[>] 0]
      (fun h => h ^ 4) ∧
    (fun h => X.covOODT h (X.VODT h n0 z) a b) =O[𝓝[>] 0] (fun h => h ^ 6) := by
  obtain ⟨R,hR,hE⟩ := exp_expansion X.S
  let D (h : ℝ) := X.S + h • ((2 : ℝ)⁻¹ • (X.S * X.S)) + h ^ 2 • R h
  have hd : ContinuousAt D 0 := by unfold D; fun_prop
  have hd0 : D 0 = X.S := by simp [D]
  have hM : ∀ h, X.M h = 1 + h • D h := hE
  obtain ⟨Y,hy,hc⟩ := fourth_order X hr R hR D hd hd0 (fun _ => rfl) hM
  have ht (V : ℝ → Matrix (Fin m) O ℝ) (hv : ContinuousAt V 0) :
      ContinuousAt (fun h => (V h * Y h * (V h)ᵀ) a b) 0 :=
    ca_entry (ca_mm (ca_mm hv hy) (ca_tr hv)) a b
  constructor
  · obtain ⟨V,hv,he⟩ := scaled_probes X n0 s hs D hd hd0 hM
    refine order_from_extension _ _ 4 (ht V hv) ?_
    filter_upwards [hc, he] with h hc' he'
    rw [he', hc', Matrix.smul_apply, smul_eq_mul]
  · obtain ⟨V,hv,he⟩ := fixed_probes X n0 z hz D hd hM
    refine order_from_extension _ _ 6 (ht V hv) ?_
    filter_upwards [hc, he] with h hc' he'
    rw [he', hc', transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul]
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring

end GatingSDP.ReversibleCTMC
