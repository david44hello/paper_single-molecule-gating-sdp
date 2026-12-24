<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-24-000276](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000276&version=1).**

The formalized main theorems are proved using only Lean's three standard axioms, with no external results assumed (scope exceptions listed below).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 24, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_single-molecule-gating-sdp/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization: Timing Alone Catches Single Molecules Secretly Burning Energy

This folder proves the numbered results of Section 2 of the paper: Theorems 2.2 to 2.7 and 2.9, Corollary 2.8, Remark 2.10 and Proposition 2.11. Four details are left out, see below.

- **About the process.** The theorems about the channel speak about a stationary reversible Markov chain with right-continuous paths, which exists. Dwells and runs of frames are events of its paths.
- **No hypothesis from the literature.** The truncated Hausdorff moment theorem, the existence of the process and the duality of the convex programs are proved here.
- **Hypotheses about statistics:** the coverage of the confidence ellipsoid in `tests_level`, and a central limit theorem in `proposition_2_11_design`.
- **Not covered:** the numerical methods, simulations and data analyses of Sections 3 to 5, and the open problems of Section 6. Of Section 2: how $h_0$ depends on the chain in Theorem 2.6 (2), an example of a driven chain for Theorem 2.5 (2), and Corollary 2.8 for infinitely many molecules and for general event-selection rules.

All proofs use only Lean's three standard axioms. The one file with open proofs is `RegistryChallenge.lean`. It states the 41 compared theorems for an independent check with `lake comparator`. Start with [WHAT_TO_READ.md](WHAT_TO_READ.md). The scope of each statement is in `CLAIM_MAP.tsv` and [AUDIT_NOTES.md](AUDIT_NOTES.md).

## How to check it

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
```

The script scans the sources, builds the library and `RegistrySolution`, and compares the axiom reports of the declarations in `CLAIM_MAP.tsv` with `AUDIT.md`. It does not build `RegistryChallenge`. The comparator checks that file separately.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
