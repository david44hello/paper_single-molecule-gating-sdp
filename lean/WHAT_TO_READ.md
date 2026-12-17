# What to read

The paper studies a finite, irreducible, reversible continuous-time Markov chain whose states are split into open states and closed states, as in single-molecule gating. It proves that the dwell-time statistics of such a chain lie in explicit convex cones: a completely monotone cone for one dwell (Theorem 2.2), a truncated Hausdorff moment cone under stroboscopic sampling at any frame interval (Theorem 2.3), and a positive semidefinite covariance cone for consecutive dwells whose rank is bounded by the gateway rank minus one (Theorems 2.4–2.6). It constructs explicit rational twins that have the same dwell densities but different gateway ranks (Theorem 2.7), treats pooled heterogeneous molecules (Corollary 2.8) and an open-channel pore blocker (Theorem 2.9), and gives a flux limit for sampling (Proposition 2.11).

Lean's mathematical library (Mathlib) has no theory of the trajectories of continuous-time Markov chains (jump chains and holding times). The dwell-time density, the joint density of an open dwell, the following closed dwell and the next open dwell, and the probabilities of discrete runs are therefore defined in Lean by the closed-form matrix formulas printed in the paper. These are the standard aggregated-Markov formulas of Colquhoun and Hawkes. That these formulas are the probabilities of the chain's trajectories is not formalized here. The continuous-time open means and open–closed–open Gram matrices are proved equal to integrals of these densities; the discrete moments and the cross moments start from their printed matrix formulas. Selected conclusions that the paper derives from the formulas are formalized, as listed below.

The definitions are in [GatingSDP/Defs/Basic.lean](GatingSDP/Defs/Basic.lean). Every statement is in [GatingSDP/Paper/Statements.lean](GatingSDP/Paper/Statements.lean). [CLAIM_MAP.tsv](CLAIM_MAP.tsv) maps each printed claim to its theorem, or gives the reason it is not formalized.

Every theorem below is proved from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). No other axiom, no cited result and no computer check is assumed.

## Definitions

- `ReversibleCTMC O C`: a generator `Q` on the open states `O` and closed states `C` with nonnegative off-diagonal rates and zero row sums, a strictly positive probability vector `π` with detailed balance `π_i Q_ij = π_j Q_ji`, and irreducibility (every state reaches every state along transitions of positive rate).
- `S = Π^{1/2} Q Π^{-1/2}` and its blocks; the flux vectors `u_O`, `u_C`; the one-way flux `J`; the gateway rank `r_gw = rank Q_OC`.
- `fO`, `fC`: the open and closed dwell densities `J⁻¹ u_Oᵀ e^{S_OO t} u_O` and `J⁻¹ u_Cᵀ e^{S_CC t} u_C`. `fOCO`: the open–closed–open density. `pO`: the discrete open-run probabilities at step `h`, from `M = e^{S h}`.
- `covOO`, `covOC`, `covOODT`, `covOOcond`, `covBox`: the centered consecutive-dwell covariances, defined as Gram matrix minus the product of the means, for any probe matrix.
- `HausdorffLMI m d`: the order-`d` truncated Hausdorff linear matrix inequalities on `[0,1]`.

## Proved

- Definition 2.1 (`def_2_1`): `S` is symmetric; `rank Q_OC = rank Q_CO = rank S_OC = r_gw ≤ min(N_O, N_C)`; `S_OO` and `S_CC` are negative definite; the four printed expressions for `J` agree and `J > 0`.
- Theorem 2.2 (`thm_2_2_1_open`, `thm_2_2_1_closed`, `thm_2_2_2`, `thm_2_2_3_bins`, `thm_2_2_3_farkas`, `thm_2_2_3_poly`): each dwell density (open and closed) is a nonnegative mixture of decaying exponentials whose rates are the negated eigenvalues of the killed block, normalized; for open dwells, left truncation keeps the form, and the bin probabilities, the outer Farkas certificate and the equal-width polynomial follow.
- Theorem 2.3 (`thm_2_3_1`, `thm_2_3_1_irreducible`, `thm_2_3_2`, `thm_2_3_3_necessity`, `thm_2_3_3_chain`, `thm_2_3_3_outer_example`, `thm_2_3_4_sound`): for every `h > 0`, `e^{Qh}` is stochastic, reversible and has positive entries; `0 ≺ M_OO ≺ I` and `0 ≺ M_CC ≺ I`; the run law is a normalized geometric mixture on `(0,1)`; the moments of every finite measure on `[0,1]` satisfy the Hausdorff inequalities at every order, so the chain's conditional run sequence does; the printed boundary example; and soundness of the polynomial certificate.
- Theorem 2.4 (`thm_2_4_1`, `thm_2_4_1_mean_laplace`, `thm_2_4_1_gram_laplace`, `thm_2_4_2_masked`, `thm_2_4_2_masked_laplace`, `thm_2_4_2_joint`, `thm_2_4_3`, `thm_2_4_4`): the centered covariance identity and positive semidefiniteness; rank at most `r_gw − 1` in continuous time, including masking and joint conditioning (with `p ≥ ℙ(T ≥ t₀)²`), and at most `r_gw^DT − 1` in discrete time, including box selection with positive box probability. The continuous-time open means and open–closed–open Gram matrices, with and without masking, equal the Laplace integrals of the densities.
- Theorem 2.5 (`thm_2_5_1_symm`, `thm_2_5_1_rank`, `thm_2_5_1_oneway`, `thm_2_5_1_cycle`, `thm_2_5_2`, `thm_2_5_3_compress`, `thm_2_5_3_certificate`): transpose symmetry, the cross-covariance rank bound, the one-way implications and the symmetric 4-state cycle where the converse fails; a positive semidefinite dual witness is nonnegative on every reversible chain; compressed positive definiteness certifies the gateway rank.
- Theorem 2.6 (`thm_2_6_1`, `thm_2_6_2`): `1 + rank C_OO^DT ≤ r_gw^DT ≤ min(N_O, N_C)`; and if `r_gw = 1`, each entry of `C_OO^DT` is `O(h⁴)` as `h → 0` under scaled probes `z_a = e^{−s_a h}` with `s_a > 0`, and `O(h⁶)` under fixed probes `z_a ∈ (0,1)`, for any cutoff `n₀ ≥ 1`.
- Theorem 2.7 (`thm_2_7`): the two printed rational chains are valid irreducible reversible generators with gateway ranks `1` and `2`, identical open and closed dwell densities, zero covariance for the first and covariance of rank `1` for the second, for any two distinct positive probes.
- Corollary 2.8 (`cor_2_8_1`, `cor_2_8_2`): for finite mixtures, the pooled covariance is the mixture of covariances plus the covariance of the means, hence positive semidefinite; pooled cross Gram matrices stay transposes; pooled run sequences stay in the Hausdorff cone; and a two-molecule example where pooling adds rank.
- Theorem 2.9 (`thm_2_9_1`, `thm_2_9_2`, `thm_2_9_2_mean`, `thm_2_9_3`, `thm_2_9_3_raise`): the blocked chain satisfies detailed balance if and only if the unblocking rates are a positive multiple of the original (apo) open occupancies; the killed block becomes `S_OO − k_on I`, so every decay rate rises by `k_on`; the flux and the mean open dwell `π_O^tot / J` change as printed, and the mean strictly decreases; the gateway rank rises by at most one, zero covariance is preserved under the printed conditions, and an example where the rank rises from `1` to `2`.
- Proposition 2.11 (`prop_2_11_flux_limit`): `J_DT(h) → π_O^tot π_C^tot` as `h → ∞`.

## Not formalized here

The identification of the dwell-time formulas with trajectory probabilities, and the sampling statements about finite trajectories under a fixed horizon (Theorem 2.4(4)); the converse half of the truncated Hausdorff moment theorem (Krein and Nudel'man 1977; Schmüdgen 2017, Theorems 3.1–3.2), which no statement here uses; convex duality, the Slater condition and attainment of the minimum in Theorem 2.3(4); the confidence-ellipsoid programs and the angle sweep of Theorem 2.5(2)–(3); the median example of Remark 2.10; and the central-limit scaling of Proposition 2.11. Sections 3–5 are numerical methods and data analysis. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) gives the reason for each.

## Differences from the paper's route

- The covariance identities of Theorem 2.4 are stated and proved in a square-root-free form. With `K = S_OC (−S_CC)⁻¹ S_CO`, the paper's `V B (I − x xᵀ/‖x‖²) Bᵀ Vᵀ` equals `V (K − K a aᵀ K / aᵀ K a) Vᵀ` with `a = Π_O^{1/2} 𝟙`, so no matrix square root is needed; the box case is treated the same way.
- The rank drop by one is proved from a strict inclusion of kernels: the centering direction lies outside the kernel of `K` and is killed by the centered matrix.
- The Laplace integrals are evaluated in the eigenbasis of the killed blocks, one variable at a time.

## How this release was checked

The project was built from a clean checkout with Lean 4.35.0 and the pinned Mathlib dependencies. Lean reported exactly `propext`, `Classical.choice` and `Quot.sound` for each of the 40 results listed in [AUDIT.md](AUDIT.md). The shorter [PrintAxioms.lean](PrintAxioms.lean) shows the types and axiom dependencies of 15 of them.

Lean's `leanchecker` replayed all 36 library modules that contain declarations. The root module only imports other modules. The export covered all 643 distinct safe declaration names in the library, including all 40 results. All seven checks of that export passed. They used Lean's default and paranoid kernels, Lean4Lean, con-leche, con-ron, the NanoDa bundled with Lean, and NanoDa 0.4.32. The two NanoDa runs use the same implementation.

The standard and paranoid modes of `lake comparator` accepted all 40 proofs against the separate statements in [Challenge.lean](../comparator/Challenge.lean). A further standard run using NanoDa 0.4.32 also passed. All three comparisons used the same exported statements and proofs. The comparison checks agreement with the Lean statements. The correspondence with the paper is described in [CLAIM_MAP.tsv](CLAIM_MAP.tsv).
