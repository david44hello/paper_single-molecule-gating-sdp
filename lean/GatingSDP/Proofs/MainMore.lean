-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Proofs.AverageLinks
public import GatingSDP.Proofs.ChainExists
public import GatingSDP.Proofs.Median
public import GatingSDP.Proofs.Mean
public import GatingSDP.Proofs.Schur

/-!
# The gateway rank from a confidence set, the level of the tests, and Remark 2.10
-/

@[expose] public section

namespace GatingSDP

open Matrix MeasureTheory ProbabilityTheory

theorem theorem_2_5_3_gateway_proof {O C Ω : Type*} [Fintype O] [Fintype C] [DecidableEq O]
    [DecidableEq C] [Nonempty O] [Nonempty C] [MeasurableSpace Ω] (X : ReversibleCTMC O C)
    {Pr : Measure Ω} {ξ : ℝ → Ω → O ⊕ C} (hξ : X.IsStationaryChain Pr ξ) {m k : ℕ}
    (E : Set (Matrix (Fin m) (Fin m) ℝ)) (hE : ∀ Cm ∈ E, Cm.PosSemidef → k ≤ Cm.rank) :
    (∀ (t0 : ℝ) (s : Fin m → ℝ), 0 ≤ t0 → (∀ a, 0 ≤ s a) →
      covTriple X.fO X.fOCO (fun a => expProbe t0 (s a)) ∈ E → k + 1 ≤ X.gatewayRank) ∧
    ∀ (h : ℝ) (s n0 : ℕ) (z : Fin m → ℝ), 0 < h → 1 ≤ n0 → (∀ a, 0 < z a ∧ z a ≤ 1) →
      covRuns Pr (frames ξ h) s {ω | OpenEntry (frames ξ h ω) s} (fun a => probe n0 (z a)) ∈ E →
        k + 1 ≤ (X.POC h).rank ∧ k + 1 ≤ min (Fintype.card O) (Fintype.card C) := by
  refine ⟨fun t0 s ht0 hs hmem => ?_, fun h s n0 z hh hn0 hz hmem => ?_⟩
  · rw [(X.covTriple_open t0 ht0 s hs).1] at hmem
    obtain ⟨-, hpsd, hrank⟩ := X.covariance_bounds (X.VOt t0 s)
    exact (Nat.succ_le_succ (hE _ hmem hpsd)).trans hrank
  · rw [(X.covRuns_links hξ h hh s n0 hn0 z hz).1] at hmem
    obtain ⟨hpsd, hrank⟩ := X.dt_bounds h hh (X.VODT h n0 z)
    have hle := (Nat.succ_le_succ (hE _ hmem hpsd)).trans hrank
    exact ⟨hle.trans (X.thm_2_4_3_proof h hh n0 hn0 z hz).2.2.2.2.1.le, hle.trans (X.dt_size h)⟩

theorem tests_level_proof {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (α z : ℝ) :
    (∀ (d : ℕ) (I : Finset ℕ) (Sig : Ω → Matrix I I ℝ) (mhat : Ω → I → ℝ), ∀ m ∈ khh d,
      0 ≤ z → (∀ ω, (Sig ω).PosDef) →
      let cover := {ω | objHH I (Sig ω) (mhat ω) m ≤ z}
      MeasurableSet cover → 1 - α ≤ Pr.real cover →
        Pr.real {ω | z < zHH d I (Sig ω) (mhat ω)} ≤ α) ∧
    ∀ (m r : ℕ) (Cm : Matrix (Fin m) (Fin m) ℝ) (Sig : Ω → Matrix (SymIdx m) (SymIdx m) ℝ)
      (Chat : Ω → Matrix (Fin m) (Fin m) ℝ), (∀ ω, (Sig ω).PosDef) → (∀ ω, (Chat ω).IsSymm) →
      0 ≤ z → Cm.PosSemidef → Cm.rank + 1 ≤ r →
      let cover := {ω | Cm ∈ ellipsoidC (Sig ω) (Chat ω) z}
      MeasurableSet cover → 1 - α ≤ Pr.real cover →
        Pr.real {ω | z < zPSD (Sig ω) (Chat ω)} ≤ α ∧
        ∀ (k : ℕ) (U : Matrix (Fin m) (Fin k) ℝ), Uᵀ * U = 1 → r ≤ k →
          Pr.real {ω | ∀ C' ∈ ellipsoidC (Sig ω) (Chat ω) z, (Uᵀ * C' * U).PosDef} ≤ α := by
  have hflag : ∀ A B : Set Ω, MeasurableSet A → A ⊆ Bᶜ → 1 - α ≤ Pr.real A → Pr.real B ≤ α := by
    intro A B hA hAB hcov
    have hle : Pr.real B ≤ Pr.real Aᶜ := measureReal_mono (Set.subset_compl_comm.mp hAB)
    rw [probReal_compl_eq_one_sub hA] at hle
    linarith
  refine ⟨fun d I Sig mhat m hm _ _ hA hcov => hflag _ _ hA (fun ω hω hbad => ?_) hcov,
    fun m r Cm Sig Chat _ _ _ hpsd hrank hA hcov =>
      ⟨hflag _ _ hA (fun ω hω hbad => ?_) hcov, fun k U _ hrk =>
        hflag _ _ hA (fun ω hω hbad => ?_) hcov⟩⟩
  · have hle : zHH d I (Sig ω) (mhat ω) ≤ objHH I (Sig ω) (mhat ω) m :=
      ciInf_le ⟨0, by rintro _ ⟨m', rfl⟩; exact Real.sqrt_nonneg _⟩ (⟨_, hm⟩ : khh d)
    exact absurd (hbad.trans_le (hle.trans hω)) (lt_irrefl _)
  · have hle : zPSD (Sig ω) (Chat ω) ≤ mahal (Sig ω) (svec (Cm - Chat ω)) :=
      ciInf_le ⟨0, by rintro _ ⟨C', rfl⟩; exact Real.sqrt_nonneg _⟩
        (⟨_, hpsd⟩ : {C' : Matrix (Fin m) (Fin m) ℝ // C'.PosSemidef})
    exact absurd (hbad.trans_le (hle.trans hω.2)) (lt_irrefl _)
  · have hk : k ≤ Cm.rank := by simpa using compress_rank Cm U (hbad Cm hω)
    omega

theorem remark_2_10_proof :
    (∃ X0 XL, MedianExample X0 XL) ∧ ∀ X0 XL, MedianExample X0 XL →
      (∃ t0 tL : ℝ, (∀ t, 0 ≤ t → (∫ r in Set.Ici t, X0.fO r = 1 / 2 ↔ t = t0)) ∧
        (∀ t, 0 ≤ t → (∫ r in Set.Ici t, XL.fO r = 1 / 2 ↔ t = tL)) ∧
        |t0 - 0.00703| ≤ 0.000005 ∧ |tL - 0.13897| ≤ 0.000005 ∧ t0 < tL) ∧
      (∀ l : ℝ, -l ∈ spectrum ℝ X0.SOO ↔ l = 1 / 100 ∨ l = 100) ∧
      (∀ l : ℝ, -l ∈ spectrum ℝ XL.SOO ↔ l = 1 / 100 + 2 ∨ l = 100 + 2) ∧
      ∫ t in Set.Ioi 0, t * X0.fO t = 10000 / 10099 ∧
      ∫ t in Set.Ioi 0, t * XL.fO t = 10000 / 30099 := by
  constructor
  · obtain ⟨X0, c, XL, h01, hr0, hr1, hp0, -, hc, hQ⟩ := ReversibleCTMC.rem_2_10_exists_proof
    rw [Fin.sum_univ_one] at hr0 hr1
    exact ⟨X0, XL, h01, hr0, hr1, hp0, c, hc, hQ⟩
  · rintro X0 XL ⟨h01, hr0, hr1, hp0, c, hc, hQ⟩
    have hsum : X0.pi (Sum.inl 0) + X0.pi (Sum.inl 1) = X0.piOtot := by
      rw [ReversibleCTMC.piOtot, Fin.sum_univ_two]
    have hpos : 0 < X0.piOtot := hsum ▸ add_pos (X0.pi_pos _) (X0.pi_pos _)
    have hp1 : X0.pi (Sum.inl 1) / X0.piOtot = 1 / 100 := by
      rw [← hsum] at hp0 hpos ⊢
      rw [div_eq_iff hpos.ne'] at hp0 ⊢
      linarith
    obtain ⟨hmed, h0, hL, hm0, hmL, -⟩ := X0.rem_2_10_proof h01 (by rwa [Fin.sum_univ_one])
      (by rwa [Fin.sum_univ_one]) hp0 hp1 c hc XL hQ
    refine ⟨hmed, fun l => ?_, fun l => ?_, hm0, hmL⟩
    · rw [h0, neg_inj, neg_inj]
    · rw [hL, neg_inj, neg_inj]

end GatingSDP
