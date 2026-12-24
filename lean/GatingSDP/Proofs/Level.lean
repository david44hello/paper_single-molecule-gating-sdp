-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GatingSDP.Defs.Formulas
public import GatingSDP.Proofs.Runs
public import GatingSDP.Proofs.Certificates
public import GatingSDP.Proofs.Discrete
public import GatingSDP.Proofs.Covariance
public import GatingSDP.Proofs.Conditioning
public import GatingSDP.Proofs.Factor

/-!
# The level of the tests
-/

@[expose] public section

namespace GatingSDP

open Matrix MeasureTheory ProbabilityTheory Asymptotics Filter Topology

universe u

namespace ReversibleCTMC

variable {O C : Type*} [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq C]
variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Theorems 2.3(4) and 2.5(2), (3)**, the level. The estimates and their covariance matrices are
random. If the ellipsoid of radius `z` contains the true value with probability at least `1 − α`,
then each of three tests errs with probability at most `α`: `z_HH > z` and `z_PSD > z` for a
reversible chain, and a compression that is positive definite on the whole ellipsoid for a chain with
gateway rank `≤ k`. The bounds hold one by one, not for the three tests together. The
true covariance is `C_OO` or the jointly conditioned `C_OO^cond` with `r_gw`, or at step `h`
`C_OO^DT` or the box covariance `C_OO^box` with `r_gw^DT`. -/
theorem test_level_proof [Nonempty O] [Nonempty C] (X : ReversibleCTMC O C) (Pr : Measure Ω)
    [IsProbabilityMeasure Pr] (α z : ℝ) :
    (∀ (d : ℕ) (I : Finset ℕ), (∀ i ∈ I, i ≤ d) → ∀ (Sig : Ω → Matrix I I ℝ) (mhat : Ω → I → ℝ)
      (h : ℝ) (n0 : ℕ), 0 < h → 1 ≤ n0 → (∀ ω, (Sig ω).PosDef) →
      MeasurableSet {ω | objHH I (Sig ω) (mhat ω) (X.mO h n0) ≤ z} →
      1 - α ≤ Pr.real {ω | objHH I (Sig ω) (mhat ω) (X.mO h n0) ≤ z} →
      Pr.real {ω | z < zHH d I (Sig ω) (mhat ω)} ≤ α) ∧
    ∀ (m r : ℕ) (Ctrue : Matrix (Fin m) (Fin m) ℝ),
      ((∃ V : Matrix (Fin m) O ℝ, Ctrue = X.covOO V ∧ r = X.gatewayRank) ∨
        (∃ (t0 : ℝ) (s : Fin m → ℝ), 0 ≤ t0 ∧ (∀ a, 0 ≤ s a) ∧
          Ctrue = X.covOOcond t0 (X.VOt t0 s) ∧ r = X.gatewayRank) ∨
        (∃ (h : ℝ) (V : Matrix (Fin m) O ℝ), 0 < h ∧ Ctrue = X.covOODT h V ∧
          r = X.gatewayRankDT h) ∨
        ∃ (h : ℝ) (n0 LO LC : ℕ) (w : Fin m → ℝ), 0 < h ∧ 1 ≤ n0 ∧ 1 ≤ LO ∧ 1 ≤ LC ∧
          (∀ a, 0 < w a ∧ w a ≤ 1) ∧ Ctrue = X.covBox h n0 LO LC w ∧ r = X.gatewayRankDT h) →
      ∀ (Sig : Ω → Matrix (SymIdx m) (SymIdx m) ℝ) (Chat : Ω → Matrix (Fin m) (Fin m) ℝ),
        (∀ ω, (Sig ω).PosDef) → (∀ ω, (Chat ω).IsSymm) →
        MeasurableSet {ω | Ctrue ∈ ellipsoidC (Sig ω) (Chat ω) z} →
        1 - α ≤ Pr.real {ω | Ctrue ∈ ellipsoidC (Sig ω) (Chat ω) z} →
        Pr.real {ω | z < zPSD (Sig ω) (Chat ω)} ≤ α ∧
        ∀ (k : ℕ) (U : Matrix (Fin m) (Fin k) ℝ), Uᵀ * U = 1 → r ≤ k →
          Pr.real {ω | ∀ Cm ∈ ellipsoidC (Sig ω) (Chat ω) z, (Uᵀ * Cm * U).PosDef} ≤ α := by
  have hflag : ∀ A B : Set Ω, MeasurableSet A → A ⊆ Bᶜ → 1 - α ≤ Pr.real A → Pr.real B ≤ α := by
    intro A B hA hAB hcov
    have hle : Pr.real B ≤ Pr.real Aᶜ :=
      measureReal_mono (Set.subset_compl_comm.mp hAB)
    rw [probReal_compl_eq_one_sub hA] at hle
    linarith
  refine ⟨fun d I hI Sig mhat h n0 hh hn0 _ hA hcov => hflag _ _ hA ?_ hcov, ?_⟩
  · intro ω hω hbad
    have hmem : X.mO h n0 ∈ khh d := X.thm_2_3_3_chain_proof h hh n0 hn0 d
    have hle : zHH d I (Sig ω) (mhat ω) ≤ objHH I (Sig ω) (mhat ω) (X.mO h n0) :=
      ciInf_le ⟨0, by rintro _ ⟨m, rfl⟩; exact Real.sqrt_nonneg _⟩ (⟨_, hmem⟩ : khh d)
    exact absurd (hbad.trans_le (hle.trans hω)) (lt_irrefl _)
  · intro m r Ctrue htrue Sig Chat _ _ hA hcov
    have hprop : Ctrue.PosSemidef ∧ Ctrue.rank + 1 ≤ r := by
      rcases htrue with ⟨V, rfl, rfl⟩ | ⟨t0, s, ht0, hs, rfl, rfl⟩ | ⟨h, V, hh, rfl, rfl⟩ |
        ⟨h, n0, LO, LC, w, hh, hn0, hLO, hLC, hw, rfl, rfl⟩
      · exact (X.covariance_bounds V).2
      · obtain ⟨-, -, -, hpsd, hrank⟩ := X.thm_2_4_2_joint_proof t0 ht0 s hs
        have hone := (Nat.succ_le_succ (Nat.zero_le _)).trans
          (X.covariance_bounds (X.VOt t0 s)).2.2
        exact ⟨hpsd, by omega⟩
      · exact X.dt_bounds h hh V
      · obtain ⟨T, -, -, ht, hpos, -⟩ := (X.thm_2_4_3_factor_proof h hh).2 LO LC hLO hLC
        have hbox : 0 < X.pBox h LO LC :=
          (pos_iff_pos_of_mul_pos (ht ▸ hpos)).2 (X.JDT_pos h hh)
        obtain ⟨-, -, hpsd, hrank⟩ := X.thm_2_4_4_proof h hh n0 LO LC hn0 w hw hbox
        have hone := (Nat.succ_le_succ (Nat.zero_le _)).trans (X.dt_bounds h hh (X.VODT h n0 w)).2
        exact ⟨hpsd, by omega⟩
    have hpsd := hprop.1
    refine ⟨hflag _ _ hA ?_ hcov, fun k U hU hrk => hflag _ _ hA ?_ hcov⟩
    · intro ω hω hbad
      have hle : zPSD (Sig ω) (Chat ω) ≤ mahal (Sig ω) (svec (Ctrue - Chat ω)) :=
        ciInf_le ⟨0, by rintro _ ⟨Cm, rfl⟩; exact Real.sqrt_nonneg _⟩
          (⟨_, hpsd⟩ : {Cm : Matrix (Fin m) (Fin m) ℝ // Cm.PosSemidef})
      exact absurd (hbad.trans_le (hle.trans hω.2)) (lt_irrefl _)
    · intro ω hω hbad
      have hpos : (Uᵀ * Ctrue * U).PosDef := hbad Ctrue hω
      have hk : k ≤ Ctrue.rank := by simpa using compress_rank Ctrue U hpos
      have hr := hprop.2
      omega

end ReversibleCTMC

end GatingSDP
