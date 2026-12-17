# Timing Alone Catches Single Molecules Secretly Burning Energy

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)

This repository contains the frozen manuscript ([`paper/single_molecule_gating_sdp_v1.pdf`](paper/single_molecule_gating_sdp_v1.pdf), `v1`), public LaTeX source with figures ([`paper/single_molecule_gating_sdp.tex`](paper/single_molecule_gating_sdp.tex)), and Lean 4 formalization companion (`lean/` and `comparator/`) for *Timing Alone Catches Single Molecules Secretly Burning Energy*.

## Summary

Single-channel patch clamp, single-molecule FRET, and MINFLUX tracking record only which of two macrostates a molecule occupies, usually at a finite frame interval `Δt > 0`. We give model-free convex-cone tests containing the observable dwell-time statistics of every finite irreducible reversible Markov chain of arbitrary state count or graph topology. Under instantaneous stroboscopic sampling at any frame interval, every discrete dwell-time distribution lies in the truncated Hausdorff moment cone on `[0, 1]` characterized by two linear matrix inequalities regardless of sub-frame transitions. The centered covariance of consecutive open dwells is positive semidefinite with rank at most `r_gw − 1` (one less than the gateway rank) in continuous time, and at most one less than the rank of the sampled transition block at a finite frame interval, with `O(Δt⁴)` (`O(Δt⁶)` for fixed probes) small-step scaling when `r_gw = 1`; the equilibrium cones survive pooling over statically heterogeneous molecules, while explicit reversible twins with identical dwell-time densities have distinct gateway ranks. A reversible state-independent open-channel blocker shifts every open-dwell decay rate equally and strictly shortens the mean open time (even though the median can increase). Cone violations are certified by exact-rational dual witnesses: across `700` simulated equilibrium controls the tests raise no false alarm and the covariance test detects strongly driven hidden cycles, and on public MINFLUX kinesin-1, SK potassium-channel patch-clamp, and smFRET ribosome datasets they flag non-completely-monotone bound dwells in `6/9` kinesin ATP conditions and reject a common observed gateway rank of one across `24` single-channel SK recordings.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/single_molecule_gating_sdp_v1.pdf` | Frozen `v1` manuscript PDF (24 pages) |
| `paper/single_molecule_gating_sdp.tex` | Public LaTeX source for `v1` |
| `paper/figures/` | Four publication figure PDFs (`fig1_theory_and_controls.pdf`, `fig2_sk_channel_pharmacology.pdf`, `fig3_kinesin_minflux_atp.pdf`, `fig4_smfret_and_codesign.pdf`) |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`40` mapped declarations across `38` `.lean` files, `0` custom axioms, `0` cited axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, figures, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`40` unconditional declarations across `40` mapped rows of `53` total rows, `0` custom axioms, `0` cited axioms; `8` rows explicitly not formalized + `5` not counted remain in paper):** Selected conclusions of Section 2 (Theorems 2.2–2.7 and 2.9, Corollary 2.8, and the flux limit of Proposition 2.11) are proved in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) from Lean's three standard axioms alone (`propext`, `Classical.choice`, `Quot.sound`), starting from the paper's closed-form matrix formulas for dwell densities, run probabilities, and probe moments, and checked with `lake comparator` using `nanoda 0.4.32`. The identification of these formulas with trajectory probabilities, the classical converse of the truncated Hausdorff moment theorem, fixed-horizon sampling and paired box reversal, the convex-duality and statistical steps, and the numerical and experimental results remain outside the formalization. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
