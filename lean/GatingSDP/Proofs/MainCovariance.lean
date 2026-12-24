-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Proofs.AverageLinks
public import GatingSDP.Proofs.DwellLaw
public import GatingSDP.Proofs.Factor
public import GatingSDP.Proofs.Conditioning
public import GatingSDP.Proofs.Covariance
public import GatingSDP.Proofs.Discrete
public import GatingSDP.Proofs.Recording
import all GatingSDP.Proofs.DensityLinks
import all GatingSDP.Proofs.Recording

/-!
# Theorem 2.4
-/

@[expose] public section

namespace GatingSDP

open Matrix MeasureTheory ProbabilityTheory Asymptotics Filter Topology

universe u

namespace ReversibleCTMC

variable {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C] [Nonempty O]
  [Nonempty C] {Ω : Type*} [MeasurableSpace Ω]

/-! ### Auxiliary lemmas -/

/-- An entry of `c V K Wᵀ` is the value of the bilinear form of `K` at a row of `V` and a row of
`W`. -/
private theorem form_entry {n p q : Type*} [Fintype n] (c : ℝ) (V : Matrix p n ℝ)
    (K : Matrix n n ℝ) (W : Matrix q n ℝ) (a : p) (b : q) :
    (c • (V * K * Wᵀ)) a b = c * (V a ⬝ᵥ (K *ᵥ W b)) := by
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc, Matrix.mul_apply]
  rfl

/-- The moments of the masked probes given both retention events, in terms of the density: the
probability of the events is `p`, and the centered second moments are the conditional covariance. -/
private theorem retained_links (X : ReversibleCTMC O C) (t0 : ℝ) (ht0 : 0 ≤ t0) {m : ℕ}
    (s : Fin m → ℝ) (hs : ∀ a, 0 ≤ s a) :
    let φ := fun a => expProbe t0 (s a)
    let e := fun _ : Fin 1 => expProbe t0 0
    gramTriple X.fOCO e e 0 0 = X.pJoint t0 ∧
    ∀ a b, gramTriple X.fOCO φ φ a b / X.pJoint t0 -
      gramTriple X.fOCO φ e a 0 / X.pJoint t0 * (gramTriple X.fOCO e φ 0 b / X.pJoint t0) =
        X.covOOcond t0 (X.VOt t0 s) a b := by
  intro φ e
  have hrow : X.VOt t0 (fun _ : Fin 1 => 0) 0 = X.retO t0 := X.maskedRow_zero t0
  have hee := X.gramTriple_fOCO t0 ht0 (fun _ : Fin 1 => 0) (fun _ => le_rfl)
    (fun _ : Fin 1 => 0) (fun _ => le_rfl)
  have hpe := X.gramTriple_fOCO t0 ht0 s hs (fun _ : Fin 1 => 0) (fun _ => le_rfl)
  have hep := X.gramTriple_fOCO t0 ht0 (fun _ : Fin 1 => 0) (fun _ => le_rfl) s hs
  have hpp := X.gramTriple_fOCO t0 ht0 s hs s hs
  have h1 : gramTriple X.fOCO e e 0 0 = X.pJoint t0 := by
    refine (congrFun (congrFun hee 0) 0).trans ?_
    rw [form_entry, hrow, pJoint]
  have h2 (a : Fin m) : gramTriple X.fOCO φ e a 0 =
      X.J⁻¹ * (X.VOt t0 s a ⬝ᵥ (X.KOO *ᵥ X.retO t0)) := by
    refine (congrFun (congrFun hpe a) 0).trans ?_
    rw [form_entry, hrow]
  have h3 (b : Fin m) : gramTriple X.fOCO e φ 0 b =
      X.J⁻¹ * (X.VOt t0 s b ⬝ᵥ (X.KOO *ᵥ X.retO t0)) := by
    refine (congrFun (congrFun hep 0) b).trans ?_
    rw [form_entry, hrow, ← dotProduct_transpose_mulVec, real_symm X.KOO_psd]
  have h4 (a b : Fin m) : gramTriple X.fOCO φ φ a b = X.GOO (X.VOt t0 s) a b :=
    congrFun (congrFun hpp a) b
  refine ⟨h1, fun a b => ?_⟩
  have hmu (a : Fin m) : X.muOcond t0 (X.VOt t0 s) a =
      X.J⁻¹ * (X.VOt t0 s a ⬝ᵥ (X.KOO *ᵥ X.retO t0)) / X.pJoint t0 := by
    rw [div_eq_inv_mul]
    rfl
  rw [h2, h3, h4, covOOcond, Matrix.sub_apply, vecMulVec_apply, hmu, hmu, Matrix.smul_apply,
    smul_eq_mul, div_eq_inv_mul (X.GOO (X.VOt t0 s) a b)]

/-- Two states and six frames: the expected total of `F` over all complete triples. An entry at
frame `1` allows the four length triples `(1,1,1)`, `(2,1,1)`, `(1,2,1)`, `(1,1,2)`, an entry at
frame `2` only `(1,1,1)`, a later entry none. -/
private theorem naive_total {X : ReversibleCTMC (Fin 1) (Fin 1)} {Pr : Measure Ω}
    {ξ : ℝ → Ω → Fin 1 ⊕ Fin 1} (hξ : X.IsStationaryChain Pr ξ) (h : ℝ) (hh : 0 < h) :
    ∃ w : ℝ, 0 < w ∧ ∀ F : ℕ → ℕ → ℝ, ∫ ω, ∑ s ∈ Finset.range 6,
      {ω | CompleteOCO (frames ξ h ω) s 6}.indicator
        (fun ω => F (runO (frames ξ h ω) s) (runOCO (frames ξ h ω) s)) ω ∂Pr =
      w * (2 * F 1 1 + X.P h (Sum.inl 0) (Sum.inl 0) * F 2 1 +
        X.P h (Sum.inr 0) (Sum.inr 0) * F 1 1 + X.P h (Sum.inl 0) (Sum.inl 0) * F 1 2) := by
  have := hξ.isProbabilityMeasure
  obtain ⟨w, hw, hq⟩ := runEvent_prob hξ h hh
  refine ⟨w, hw, fun F => ?_⟩
  let E1 : Set Ω := {ω | OpenEntry (frames ξ h ω) 1 ∧ runO (frames ξ h ω) 1 = 1 ∧
    runOC (frames ξ h ω) 1 = 1 ∧ runOCO (frames ξ h ω) 1 = 1}
  have hE1 : MeasurableSet E1 := by
    obtain ⟨he, _, h1, h2, h3, _⟩ := hξ.measurable_runs h hh.le 1
    exact he.inter ((h1 (measurableSet_singleton 1)).inter
      ((h2 (measurableSet_singleton 1)).inter (h3 (measurableSet_singleton 1))))
  have hP1 : Pr.real E1 = w := by
    have h0 := hq (1, 1, 1) (by decide)
    rw [runEvent, hξ.run_prob_OCO h hh 0 1 1 1 le_rfl le_rfl le_rfl] at h0
    rw [hξ.run_prob_OCO h hh 1 1 1 1 le_rfl le_rfl le_rfl, h0]
    simp
  have hpoint (ω : Ω) : ∑ s ∈ Finset.range 6, {ω | CompleteOCO (frames ξ h ω) s 6}.indicator
      (fun ω => F (runO (frames ξ h ω) s) (runOCO (frames ξ h ω) s)) ω =
      ∑ q ∈ sixCases, (runEvent (frames ξ h) q).indicator (fun _ => F q.1 q.2.2) ω +
        E1.indicator (fun _ => F 1 1) ω := by
    have hlate (s : ℕ) (hs : 2 ≤ s) : {ω | CompleteOCO (frames ξ h ω) s 6}.indicator
        (fun ω => F (runO (frames ξ h ω) s) (runOCO (frames ξ h ω) s)) ω = 0 := by
      refine Set.indicator_of_notMem ?_ _
      rintro ⟨_, h1, h2, h3, h4⟩
      omega
    have hone : {ω | CompleteOCO (frames ξ h ω) 1 6}.indicator
        (fun ω => F (runO (frames ξ h ω) 1) (runOCO (frames ξ h ω) 1)) ω =
        E1.indicator (fun _ => F 1 1) ω := by
      by_cases hc : ω ∈ E1
      · obtain ⟨he, h1, h2, h3⟩ := hc
        have hmem : ω ∈ {ω | CompleteOCO (frames ξ h ω) 1 6} :=
          ⟨he, by omega, by omega, by omega, by omega⟩
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (show ω ∈ E1 from ⟨he, h1, h2, h3⟩),
          h1, h3]
      · rw [Set.indicator_of_notMem hc]
        refine Set.indicator_of_notMem (fun hmem => hc ?_) _
        obtain ⟨he, h1, h2, h3, h4⟩ := hmem
        exact ⟨he, by omega, by omega, by omega⟩
    rw [← Finset.sum_subset (Finset.range_mono (by norm_num : 2 ≤ 6)) fun s _ hs =>
      hlate s (not_lt.mp fun hlt => hs (Finset.mem_range.mpr hlt)), Finset.sum_range_succ,
      Finset.sum_range_one, indicator_cases (frames ξ h) F, hone]
  have hint (q : ℕ × ℕ × ℕ) :
      Integrable ((runEvent (frames ξ h) q).indicator fun _ => F q.1 q.2.2) Pr :=
    (integrable_const _).indicator (measurableSet_runEvent hξ h hh q)
  simp_rw [hpoint]
  rw [integral_add (integrable_finsetSum _ fun q _ => hint q)
    ((integrable_const _).indicator hE1), integral_finsetSum _ fun q _ => hint q,
    integral_indicator_const _ hE1, hP1]
  simp_rw [integral_indicator_const _ (measurableSet_runEvent hξ h hh _)]
  rw [Finset.sum_congr rfl fun q hmem => by rw [hq q hmem]]
  simp only [sixCases, smul_eq_mul]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num
  ring

/-! ### The theorem -/

/-- **Theorem 2.4**, the joint density. Given an opening between `s` and `a = s + h`, the channel is
open on `[a, a + t₁]`, closed on `[b, b + t_c]` with `b = a + t₁ + δ`, open on `[c, c + t₂]` with
`c = b + t_c + δ`, and closed at `c + t₂ + δ` with probability `f_OCO(t₁, t_c, t₂) δ³ + o(δ³)`. -/
theorem theorem_2_4_density_proof (X : ReversibleCTMC O C) {Pr : Measure Ω} {ξ : ℝ → Ω → O ⊕ C}
    (hξ : X.IsStationaryChain Pr ξ) (s t1 tc t2 : ℝ) (hs : 0 ≤ s) (ht1 : 0 ≤ t1) (htc : 0 ≤ tc)
    (ht2 : 0 ≤ t2) :
    Tendsto (fun p : ℝ × ℝ =>
      let a := s + p.1
      let b := a + t1 + p.2
      let c := b + tc + p.2
      Pr.real (ClosedAt ξ s ∩ OpenOn ξ a (a + t1) ∩ ClosedOn ξ b (b + tc) ∩ OpenOn ξ c (c + t2) ∩
        ClosedAt ξ (c + t2 + p.2)) / Pr.real (ClosedAt ξ s ∩ OpenAt ξ a) / p.2 ^ 3)
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (X.fOCO t1 tc t2)) := by
  exact X.sec_2_1_joint_density_proof hξ s t1 tc t2 hs ht1 htc ht2

/-- **Theorem 2.4(1), (2)**, masked probes with cutoff `t₀ ≥ 0` (`t₀ = 0` is part (1)). With
`R = (−S_CC)^{1/2}`, `B = S_OC R⁻¹`, `x = R Π_C^{1/2} 𝟙` and the probe matrix `V`:
`C_OO = J⁻¹ V B (I − x xᵀ/‖x‖²) Bᵀ Vᵀ ⪰ 0` and `rank C_OO ≤ r_gw − 1`. -/
theorem theorem_2_4_1_proof (X : ReversibleCTMC O C) (t0 : ℝ) (ht0 : 0 ≤ t0) {m : ℕ} (s : Fin m → ℝ)
    (hs : ∀ a, 0 ≤ s a) :
    let cov := covTriple X.fO X.fOCO fun a => expProbe t0 (s a)
    let V : Matrix (Fin m) O ℝ := Matrix.of fun a =>
      (X.uO ᵥ* NormedSpace.exp (t0 • X.SOO)) ᵥ* (s a • (1 : Matrix O O ℝ) - X.SOO)⁻¹
    cov.PosSemidef ∧ cov.rank + 1 ≤ X.gatewayRank ∧
    ∃ R : Matrix C C ℝ, R.PosDef ∧ R * R = -X.SCC ∧
      (let B := X.SOC * R⁻¹
       let x := R *ᵥ X.aC
       B.rank = X.gatewayRank ∧ x ⬝ᵥ x = X.J ∧ B *ᵥ x = X.uO ∧ x = Bᵀ *ᵥ X.aO ∧
       cov = X.J⁻¹ • (V * B * (1 - (x ⬝ᵥ x)⁻¹ • vecMulVec x x) * Bᵀ * Vᵀ)) := by
  intro cov V
  have hcov : cov = X.covOO V := (X.covTriple_open t0 ht0 s hs).1
  obtain ⟨-, hpsd, hrank⟩ := X.covariance_bounds V
  obtain ⟨R, hR, hRR, -, h1, h2, h3, h4, h5, -⟩ := X.thm_2_4_1_factor_proof
  rw [hcov]
  exact ⟨hpsd, hrank, R, hR, hRR, h1, h3, h2, h4, h5 m V⟩

/-- **Theorem 2.4(2)**, both open dwells `≥ t₀`. With `F = V B/√J` and
`b = Bᵀ (−S_OO)⁻¹ e^{S_OO t₀} u_O/√J`, this event has the probability `p = ‖b‖² ≥ ℙ(T^O ≥ t₀)²`, with
equality if `r_gw = 1` or if all open states have one exit rate, and the conditional covariance is
`p⁻¹ F (I − b bᵀ/p) Fᵀ ⪰ 0` with rank `≤ r_gw − 1`. -/
theorem theorem_2_4_2_proof (X : ReversibleCTMC O C) (t0 : ℝ) (ht0 : 0 ≤ t0) {m : ℕ} (s : Fin m → ℝ)
    (hs : ∀ a, 0 ≤ s a) :
    let φ := fun a => expProbe t0 (s a)
    let e := fun _ : Fin 1 => expProbe t0 0
    let p := gramTriple X.fOCO e e 0 0
    let cov : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun a b => gramTriple X.fOCO φ φ a b / p -
      gramTriple X.fOCO φ e a 0 / p * (gramTriple X.fOCO e φ 0 b / p)
    let S := ∫ t in Set.Ici t0, X.fO t
    0 < p ∧ S ^ 2 ≤ p ∧ (X.gatewayRank = 1 ∨ (∃ κ : ℝ, X.uO = κ • X.aO) → p = S ^ 2) ∧
    cov.PosSemidef ∧ cov.rank + 1 ≤ X.gatewayRank ∧
    ∃ R : Matrix C C ℝ, R.PosDef ∧ R * R = -X.SCC ∧
      (let F := (√X.J)⁻¹ • ((Matrix.of fun a => (X.uO ᵥ* NormedSpace.exp (t0 • X.SOO)) ᵥ*
         (s a • (1 : Matrix O O ℝ) - X.SOO)⁻¹) * (X.SOC * R⁻¹))
       let b := (√X.J)⁻¹ • ((X.SOC * R⁻¹)ᵀ *ᵥ
         ((-X.SOO)⁻¹ *ᵥ (NormedSpace.exp (t0 • X.SOO) *ᵥ X.uO)))
       p = b ⬝ᵥ b ∧ cov = p⁻¹ • (F * (1 - p⁻¹ • vecMulVec b b) * Fᵀ)) := by
  intro φ e p cov S
  obtain ⟨hp, hentry⟩ := X.retained_links t0 ht0 s hs
  have hp' : p = X.pJoint t0 := hp
  have hcov : cov = X.covOOcond t0 (X.VOt t0 s) := by
    ext a b
    refine Eq.trans ?_ (hentry a b)
    simp only [cov, hp', Matrix.of_apply]
    rfl
  obtain ⟨hpos, hbound, -, hpsd, hrank⟩ := X.thm_2_4_2_joint_proof t0 ht0 s hs
  obtain ⟨R, hR, hRR, hone, -, -, -, -, -, hfac⟩ := X.thm_2_4_1_factor_proof
  obtain ⟨hb, hF⟩ := hfac t0 ht0 m (X.VOt t0 s)
  rw [hcov, hp']
  exact ⟨hpos, hbound, fun hr => X.thm_2_4_2_equality_proof hr t0 ht0, hpsd, by omega,
    R, hR, hRR, hb, hF⟩

/-- **Theorem 2.4(3)**, the frames at any step `h > 0`: the covariance of the masked probes of two
successive open runs is `J_DT⁻¹ V B (I − x xᵀ/‖x‖²) Bᵀ Vᵀ ⪰ 0` with `R = (I − M_CC)^{1/2}`,
`B = M_OC R⁻¹`, `x = R Π_C^{1/2} 𝟙`, and its rank is at most `rank P_OC − 1`. -/
theorem theorem_2_4_3_proof (X : ReversibleCTMC O C) {Pr : Measure Ω} {ξ : ℝ → Ω → O ⊕ C}
    (hξ : X.IsStationaryChain Pr ξ) (h : ℝ) (hh : 0 < h) (s n0 : ℕ) (hn0 : 1 ≤ n0) {m : ℕ}
    (z : Fin m → ℝ) (hz : ∀ a, 0 < z a ∧ z a ≤ 1) :
    let cov := covRuns Pr (frames ξ h) s {ω | OpenEntry (frames ξ h ω) s} fun a => probe n0 (z a)
    let V : Matrix (Fin m) O ℝ := Matrix.of fun a =>
      (X.uODT h ᵥ* X.MOO h ^ (n0 - 1)) ᵥ* (1 - z a • X.MOO h)⁻¹
    cov.PosSemidef ∧ cov.rank + 1 ≤ (X.POC h).rank ∧ (X.POC h).rank = (X.MOC h).rank ∧
    (X.POC h).rank ≤ min (Fintype.card O) (Fintype.card C) ∧
    ∃ R : Matrix C C ℝ, R.PosDef ∧ R * R = 1 - X.MCC h ∧
      (let B := X.MOC h * R⁻¹
       let x := R *ᵥ X.aC
       B.rank = (X.POC h).rank ∧ x ⬝ᵥ x = X.JDT h ∧ B *ᵥ x = X.uODT h ∧ x = Bᵀ *ᵥ X.aO ∧
       cov = (X.JDT h)⁻¹ • (V * B * (1 - (x ⬝ᵥ x)⁻¹ • vecMulVec x x) * Bᵀ * Vᵀ)) := by
  intro cov V
  have hcov : cov = X.covOODT h V := (X.covRuns_links hξ h hh s n0 hn0 z hz).1
  obtain ⟨hpsd, hrank⟩ := X.dt_bounds h hh V
  have hPM : X.gatewayRankDT h = (X.POC h).rank := X.rank_DT h
  obtain ⟨R, hR, hRR, h1, h2, h3, h4, h5⟩ := (X.thm_2_4_3_factor_proof h hh).1
  rw [hcov, ← hPM]
  exact ⟨hpsd, hrank, rfl, X.dt_size h, R, hR, hRR, h1, h3, h2, h4, h5 m V⟩

omit [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C] [Nonempty O] [Nonempty C] in
/-- **Theorem 2.4(4)**, the box is decided inside the recording: if two records agree, open or closed,
on the frames `0, …, T − 1`, then at an entry with `t_start = s + 1`, `t_start + 2 L_O + L_C < T`,
the box event and the three run lengths are the same for both; for pairs `t_start + L_O + L_C < T`
is enough. -/
theorem theorem_2_4_4_observed_proof (y y' : ℕ → O ⊕ C) (T : ℕ)
    (hy : ∀ k < T, (y k).isLeft = (y' k).isLeft) (s LO LC : ℕ) :
    (s + 1 + 2 * LO + LC < T → BoxOCO y s LO LC → BoxOCO y' s LO LC ∧ runO y s = runO y' s ∧
      runOC y s = runOC y' s ∧ runOCO y s = runOCO y' s) ∧
    (s + 1 + LO + LC < T →
      (BoxOC y s LO LC → BoxOC y' s LO LC ∧ runO y s = runO y' s ∧ runOC y s = runOC y' s) ∧
      (BoxCO y s LO LC → BoxCO y' s LO LC ∧ runC y s = runC y' s ∧ runCO y s = runCO y' s)) := by
  obtain ⟨h1, h2⟩ := thm_2_4_4_observed_proof y y' T hy s LO LC
  refine ⟨fun hT hb => ⟨(h1 hT).1.mp hb, (h1 hT).2 hb⟩, fun hT => ?_⟩
  obtain ⟨h3, h4, h5, h6⟩ := h2 hT
  exact ⟨fun hb => ⟨h3.mp hb, h4 hb⟩, fun hb => ⟨h5.mp hb, h6 hb⟩⟩

/-- **Theorem 2.4(4)**, the covariance in the box. Given an entry the box event has the probability
`p_box = J_DT⁻¹ wᵀ K w > 0`, and with `G = K^{1/2}`, `g = G w` the covariance given the box event is
`(p_box J_DT)⁻¹ V G (I − g gᵀ/‖g‖²) G Vᵀ ⪰ 0` with rank `≤ rank P_OC − 1`. -/
theorem theorem_2_4_4_box_proof (X : ReversibleCTMC O C) {Pr : Measure Ω} {ξ : ℝ → Ω → O ⊕ C}
    (hξ : X.IsStationaryChain Pr ξ) (h : ℝ) (hh : 0 < h) (s n0 LO LC : ℕ) (hn0 : 1 ≤ n0)
    (hLO : 1 ≤ LO) (hLC : 1 ≤ LC) {m : ℕ} (z : Fin m → ℝ) (hz : ∀ a, 0 < z a ∧ z a ≤ 1) :
    let box := {ω | BoxOCO (frames ξ h ω) s LO LC}
    let p := (Pr[|{ω | OpenEntry (frames ξ h ω) s}]).real box
    let cov := covRuns Pr (frames ξ h) s box fun a => probe n0 (z a)
    0 < p ∧ p = (X.JDT h)⁻¹ * (X.wBox h LO ⬝ᵥ (X.KBox h LC *ᵥ X.wBox h LO)) ∧
    cov.PosSemidef ∧ cov.rank + 1 ≤ (X.POC h).rank ∧
    ∃ G : Matrix O O ℝ, G.PosSemidef ∧ G * G = X.KBox h LC ∧
      (let g := G *ᵥ X.wBox h LO
       cov = (p * X.JDT h)⁻¹ • (X.VBox h n0 LO z * G * (1 - (g ⬝ᵥ g)⁻¹ • vecMulVec g g) * G *
         (X.VBox h n0 LO z)ᵀ)) := by
  intro box p cov
  obtain ⟨hpos, hprob, -⟩ :=
    X.thm_2_4_4_box_law_proof hξ h hh s n0 LO LC hn0 hLO hLC (fun _ : Fin 1 => 1) 0 0
  have hp : p = X.pBox h LO LC := hprob
  have hcov : cov = X.covBox h n0 LO LC z :=
    (X.covRuns_links hξ h hh s n0 hn0 z hz).2 LO LC hLO hLC
  obtain ⟨-, -, hpsd, hrank⟩ := X.thm_2_4_4_proof h hh n0 LO LC hn0 z hz hpos
  have hone := (X.dt_bounds h hh (0 : Matrix (Fin 1) O ℝ)).2
  obtain ⟨G, hG, hGG, -, -, hfac⟩ := (X.thm_2_4_3_factor_proof h hh).2 LO LC hLO hLC
  rw [hcov, hp, ← X.rank_DT h]
  exact ⟨hpos, rfl, hpsd, by omega, G, hG, hGG, hfac m n0 z hn0⟩

/-- **Theorem 2.4(4)**, the pooled sampler. Of a recording of `T` frames keep the entries with
`t_start + 2 L_O + L_C < T`. For every function `F` of the two open runs, the expected total of `F`
over the kept box events divided by their expected number is the mean of `F` given one box event, so
the pooled covariance is the one of the box. -/
theorem theorem_2_4_4_pooled_proof (X : ReversibleCTMC O C) {Pr : Measure Ω} {ξ : ℝ → Ω → O ⊕ C}
    (hξ : X.IsStationaryChain Pr ξ) (h : ℝ) (hh : 0 < h) (T LO LC : ℕ) (hLO : 1 ≤ LO)
    (hLC : 1 ≤ LC) (hT : 1 + 2 * LO + LC < T) (F : ℕ → ℕ → ℝ) (s : ℕ) :
    let kept := (Finset.range T).filter (fun s => s + 1 + 2 * LO + LC < T)
    let total := fun F : ℕ → ℕ → ℝ => ∫ ω, ∑ s ∈ kept, {ω | BoxOCO (frames ξ h ω) s LO LC}.indicator
      (fun ω => F (runO (frames ξ h ω) s) (runOCO (frames ξ h ω) s)) ω ∂Pr
    0 < total (fun _ _ => 1) ∧ total F / total (fun _ _ => 1) =
      ∫ ω, F (runO (frames ξ h ω) s) (runOCO (frames ξ h ω) s)
        ∂Pr[|{ω | BoxOCO (frames ξ h ω) s LO LC}] := by
  obtain ⟨hpos, hmean, -⟩ := X.thm_2_4_4_pooled_proof hξ h hh T 1 LO LC le_rfl hLO hLC hT
    (fun _ : Fin 1 => 1) 0 0
  exact ⟨hpos, hmean F s⟩

/-- **Theorem 2.4(4)**, box symmetry. For all probes `f` of the open and `g` of the closed run the box
mean over open-closed pairs at an open entry equals the one over closed-open pairs at a closed entry,
`G_OC^box = (G_CO^box)ᵀ`; in the box of triples `(N_k^O, N_k^C)` and `(N_{k+1}^O, N_k^C)` have the
same means. -/
theorem theorem_2_4_4_symm_proof (X : ReversibleCTMC O C) {Pr : Measure Ω} {ξ : ℝ → Ω → O ⊕ C}
    (hξ : X.IsStationaryChain Pr ξ) (h : ℝ) (hh : 0 < h) (s s' LO LC : ℕ) (hLO : 1 ≤ LO)
    (hLC : 1 ≤ LC) (f g : ℕ → ℝ) :
    ∫ ω, f (runO (frames ξ h ω) s) * g (runOC (frames ξ h ω) s)
        ∂Pr[|{ω | BoxOC (frames ξ h ω) s LO LC}] =
      ∫ ω, g (runC (frames ξ h ω) s') * f (runCO (frames ξ h ω) s')
        ∂Pr[|{ω | BoxCO (frames ξ h ω) s' LO LC}] ∧
    ∫ ω, f (runO (frames ξ h ω) s) * g (runOC (frames ξ h ω) s)
        ∂Pr[|{ω | BoxOCO (frames ξ h ω) s LO LC}] =
      ∫ ω, f (runOCO (frames ξ h ω) s) * g (runOC (frames ξ h ω) s)
        ∂Pr[|{ω | BoxOCO (frames ξ h ω) s LO LC}] := by
  exact (X.thm_2_4_4_box_symm_proof hξ h hh s s' LO LC hLO hLC f g).2.2

/-- **Theorem 2.4(4)**, all complete triples instead of the box. For every chain with one open and one
closed state and a recording of six frames, the covariance from the expected totals over all complete
triples is `−a² (1 − z)²/(2 + 2a + b)² < 0`, where `a`, `b` are the probabilities to stay open and to
stay closed for one step. -/
theorem theorem_2_4_4_naive_proof (X : ReversibleCTMC (Fin 1) (Fin 1)) {Pr : Measure Ω}
    {ξ : ℝ → Ω → Fin 1 ⊕ Fin 1} (hξ : X.IsStationaryChain Pr ξ) (h : ℝ) (hh : 0 < h) (z : ℝ)
    (hz : 0 < z) (hz1 : z < 1) :
    let a := X.P h (Sum.inl 0) (Sum.inl 0)
    let b := X.P h (Sum.inr 0) (Sum.inr 0)
    let total := fun F : ℕ → ℕ → ℝ => ∫ ω, ∑ s ∈ Finset.range 6,
      {ω | CompleteOCO (frames ξ h ω) s 6}.indicator
        (fun ω => F (runO (frames ξ h ω) s) (runOCO (frames ξ h ω) s)) ω ∂Pr
    let mean := fun F : ℕ → ℕ → ℝ => total F / total (fun _ _ => 1)
    let covC := mean (fun n n' => probe 1 z n * probe 1 z n') -
      mean (fun n _ => probe 1 z n) * mean (fun _ n' => probe 1 z n')
    0 < total (fun _ _ => 1) ∧ covC = -(a ^ 2 * (1 - z) ^ 2 / (2 + 2 * a + b) ^ 2) ∧ covC < 0 := by
  -- the identity holds for every real `z ≠ 1`, the sign is not needed
  have _ := hz
  intro a b total mean covC
  have ha : 0 < a := X.thm_2_3_1_irreducible_proof h hh _ _
  have hb : 0 < b := X.thm_2_3_1_irreducible_proof h hh _ _
  obtain ⟨w, hw, htotal⟩ := naive_total hξ h hh
  have ht (F : ℕ → ℕ → ℝ) :
      total F = w * (2 * F 1 1 + a * F 2 1 + b * F 1 1 + a * F 1 2) := htotal F
  have hp1 : probe 1 z 1 = 1 := by simp [probe]
  have hp2 : probe 1 z 2 = z := by simp [probe]
  have hcov : covC = -(a ^ 2 * (1 - z) ^ 2 / (2 + 2 * a + b) ^ 2) := by
    simp only [covC, mean, ht, hp1, hp2]
    have hsum : w * (2 * 1 + a * 1 + b * 1 + a * 1) = w * (2 + 2 * a + b) := by ring
    rw [hsum]
    field_simp
    ring
  refine ⟨?_, hcov, ?_⟩
  · simp only [ht]
    positivity
  · have hz' : 0 < 1 - z := sub_pos.mpr hz1
    rw [hcov, neg_lt_zero]
    positivity

end ReversibleCTMC

end GatingSDP
