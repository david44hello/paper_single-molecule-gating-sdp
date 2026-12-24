# Timing Alone Catches Single Molecules Secretly Burning Energy

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/DVGYV.OIQMT  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25454817  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25328481

## Abstract

Single-channel patch clamp, single-molecule FRET and MINFLUX tracking record only which of two macrostates (open or closed, bound or unbound) a molecule occupies, usually at a finite frame interval. Deciding whether such a record is consistent with thermodynamic equilibrium normally requires fitting a kinetic model, and the answer can depend on the assumed state graph, on transitions faster than one frame, and on differences between molecules. We give model-free tests based on convex cones that contain the observable dwell-time statistics of every finite irreducible reversible Markov chain, of any size or graph. First, under instantaneous sampling at any frame interval, the discrete dwell-time distribution of every reversible chain lies in the truncated Hausdorff moment cone on [0,1], which two linear matrix inequalities describe exactly, however fast the unresolved transitions are. Second, the covariance of consecutive open dwells is positive semidefinite, with rank at most one less than the gateway rank (the rank of the open-to-closed rate block) in continuous time, and at most one less than the rank of the matching block of the sampled transition matrix at any frame interval; for gateway rank one the sampled covariance is O(Δt⁴) as the frame interval Δt shrinks (O(Δt⁶) for fixed probes). The equilibrium cones survive pooling over statically heterogeneous molecules, and explicit reversible twins with identical dwell-time densities have different gateway ranks. Third, a reversible state-independent open-channel blocker shifts every open-dwell decay rate equally and strictly shortens the mean open time, although the median open time can increase. Cone violations are certified by dual witnesses whose feasibility is checked in exact rational arithmetic. In 700 simulated equilibrium controls the tests raise no false alarm, and the covariance test detects strongly driven hidden cycles that leave dwell-time densities completely monotone. On public data, the tests flag bound-dwell distributions that are not completely monotone in 6 of 9 ATP conditions of kinesin-1 stepping while internal comparators stay low, reject a common observed gateway rank of one across 24 single-channel SK potassium-channel recordings, and show how two-state coarse-graining can hide a driven ribosome cycle.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_single-molecule-gating-sdp/tree/main/lean . Theorems 2.2–2.7 and 2.9, Corollary 2.8, Remark 2.10 and Proposition 2.11 are proved from Mathlib using only Lean's three standard axioms, with no step of this paper and no result of the literature assumed. The theorems on sampled frames are about the stationary process itself, whose existence is proved, too. Those in continuous time are about the dwell densities, which are proved to be limits of its probabilities. The theorems are stated in 41 statements and checked with lake comparator using nanoda 0.4.32. Hypotheses about the data are the coverage of the confidence ellipsoids and, in Proposition 2.11, a central limit theorem for the test statistic. Not formalized: how h₀ in Theorem 2.6(2) depends on the chain, the claim in Theorem 2.5(2) that the test also finds chains whose dwell densities are completely monotone, Corollary 2.8 for infinitely many molecules and for general event-selection rules, the advice on estimation in its part (2), and Sections 3–6.

Theorem numbers as in version 2 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000276&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_single-molecule-gating-sdp/

## Contents

- `paper/single_molecule_gating_sdp_v2.pdf`: the paper (v2, 24 pages).
- `paper/single_molecule_gating_sdp_v2.tex`: its LaTeX source.
- `paper/figures/fig1_theory_and_controls.pdf, paper/figures/fig3_kinesin_minflux_atp.pdf, paper/figures/fig2_sk_channel_pharmacology.pdf, paper/figures/fig4_smfret_and_codesign.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 06:18:22 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981402** (`2026-12-24 06:27:04 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
