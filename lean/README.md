# Lean proofs: semidefinite dwell-time cones for reversible gating chains

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_single-molecule-gating-sdp).

The paper's results in Section 2 are statements about the dwell times of a finite, irreducible, reversible continuous-time Markov chain whose states are split into open and closed states. Lean's mathematical library (Mathlib) has no theory of the trajectories of such chains, so the dwell-time densities and run probabilities are defined here by the closed-form matrix formulas printed in the paper. From these, this folder proves in Lean 4, with Mathlib: Definition 2.1's identities, the normalized exponential mixtures and necessary sampled Hausdorff moment inequalities of Theorems 2.2 and 2.3, the covariance cones and gateway-rank bounds of Theorems 2.4–2.6 (including the small-step bound), the explicit rational twins of Theorem 2.7, Corollary 2.8 on pooled molecules, the pore-blocker law of Theorem 2.9, and the flux limit of Proposition 2.11. They are proved from Lean's three standard axioms, with no other axiom, no cited result and no computer check assumed.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 40 distinct declarations across 40 mapped rows (13 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
