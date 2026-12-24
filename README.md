# Timing Alone Catches Single Molecules Secretly Burning Energy

Lean 4 formalization of Section 2 of the paper with this title by Dave Goel ([doi:10.5281/zenodo.25328481](https://doi.org/10.5281/zenodo.25328481)).

Often one sees of a single molecule only whether it is in one of two classes of states, for example whether an ion channel is open or closed. Can the times alone show that it is not in equilibrium, so that it burns energy? The paper answers without a kinetic model. For every finite reversible Markov chain the statistics of the dwell times lie in explicit convex cones. A confidence set outside such a cone is evidence against equilibrium, and a dual certificate shows it.

**The theorems are about the process, not only about formulas.** A stationary reversible chain with right-continuous paths is observed from time 0 on. Dwells and runs of frames are events of its paths. Lean proves that this process exists, and that the matrix formulas of the paper are the densities of its dwells and the probabilities and covariances of its runs. In continuous time the covariances are integrals against these densities.

**Nothing is taken from the literature as a hypothesis.** All theorems are proved from the definitions, with Lean's three standard axioms. This includes the truncated Hausdorff moment theorem on $`[0,1]`$, the existence of the process, and the duality of the two convex programs.

**Two statistical facts are hypotheses,** as in the paper: that a confidence ellipsoid contains the true value with probability at least $`1-\alpha`$ (`tests_level`), and a central limit theorem for the test statistic (`proposition_2_11_design`).

## What is compared

`lean/RegistryChallenge.lean` has the definitions and 41 theorems. It imports Mathlib only. The library in `lean/GatingSDP/` proves the theorems, and `lean/RegistrySolution.lean` collects them.

**Setting.** $`Q`$ is the generator of a finite irreducible chain that satisfies detailed balance for a positive probability vector $`\pi`$. Its states are split into open and closed ones, and there are both. $`S=\Pi^{1/2}Q\Pi^{-1/2}`$ has the blocks $`S_{OO},S_{OC},S_{CO},S_{CC}`$. The gateway rank is $`r_{gw}=\operatorname{rank}Q_{OC}`$, and $`J`$ is the flux from open to closed. A stationary version with right-continuous paths exists (`process_exists`). At step $`h>0`$ the frames show the state at the times $`0,h,2h,\dots`$, without errors, and $`P=e^{Qh}`$, $`M=e^{Sh}`$.

**Theorem 2.2, one dwell.** Each part holds for open and for closed dwells.

- Given an opening between $`s`$ and $`s+h`$, the channel stays open for a further time $`t`$ with a probability that tends to $`\int_t^\infty f_O`$ as $`h\downarrow0`$, where $`f_O(t)=J^{-1}u_O^\top e^{S_{OO}t}u_O`$ (`theorem_2_2_density`).
- $`f_O`$ is a mixture of decaying exponentials with weights that are not negative, and it is normalized (`theorem_2_2_1`). After a left truncation at $`t_0\ge0`$ the remaining time has a density of this form, and the bins have the printed probabilities (`theorem_2_2_2`).
- If $`y^\top a(\lambda)\ge0`$ for all $`\lambda>0`$, then $`y^\top q\ge0`$ for the bin probabilities $`q`$. For bins of equal width this is a condition on one polynomial on $`[0,1]`$ (`theorem_2_2_3`), and it can be checked without a grid (`theorem_2_2_3_check`).

**Theorem 2.3, runs of frames, for every step $`h>0`$.**

- $`P`$ is stochastic, reversible and has positive entries, $`0\prec M\preceq I`$, $`0\prec M_{OO}\prec I`$ and $`0\prec M_{CC}\prec I`$ (`theorem_2_3_1`). An open run has the printed law, a mixture of geometric laws with ratios in $`(0,1)`$ (`theorem_2_3_2`).
- The sequence $`m_k=\mathbb P(N=n_0+k\mid N\ge n_0)`$, $`n_0\ge1`$, satisfies the Hausdorff matrix inequalities of every order (`theorem_2_3_3_chain`). Numbers $`m_0,\dots,m_d`$ satisfy those of order $`d`$ if and only if they are the moments of a finite measure on $`[0,1]`$ (`theorem_2_3_3`). The cone is larger than the set of the sequences of chains (`theorem_2_3_3_outer`).
- For observed moments of orders at most $`d`$ and a positive definite covariance matrix the distance $`z_{HH}`$ from an estimate to the cone, in the norm $`\|\Sigma^{-1/2}\,\cdot\,\|`$ of this matrix $`\Sigma`$, is a convex program. It has a minimum if $`m_0`$ is observed or has an upper bound $`R\ge0`$, and need not have one otherwise (`theorem_2_3_4_program`). If $`z_{HH}>z\ge0`$, a polynomial that is not negative on $`[0,1]`$ separates the ellipsoid of radius $`z`$ in this norm from the cone (`theorem_2_3_4_duality`).

**Theorem 2.4, two successive open dwells.** $`C_{OO}`$ is the covariance matrix of the probes $`e^{-s_at}`$, $`s_a\ge0`$, of an open dwell and the next one.

- The joint density of an open, a closed and an open dwell is the printed formula (`theorem_2_4_density`).
- $`C_{OO}\succeq0`$ and $`\operatorname{rank}C_{OO}\le r_{gw}-1`$, with the printed factorization, also with a cutoff $`t_0\ge0`$ (`theorem_2_4_1`) and under the condition that both dwells are at least $`t_0`$ (`theorem_2_4_2`).
- For the frames at any step the covariance of the masked probes $`\mathbb 1\{n\ge n_0\}z_a^{n-n_0}`$, $`n_0\ge1`$, $`0<z_a\le1`$, of an open run and the next one is positive semidefinite with rank at most $`\operatorname{rank}P_{OC}-1`$, also with the printed factorization (`theorem_2_4_3`).
- Recordings of fixed length, with caps $`L_O,L_C\ge1`$: for entries with $`t_{start}+2L_O+L_C<T`$ the box event is decided inside the recording of $`T`$ frames (`theorem_2_4_4_observed`). It has positive probability, and the covariance given the box is positive semidefinite with rank at most $`\operatorname{rank}P_{OC}-1`$ (`theorem_2_4_4_box`). For $`T>1+2L_O+L_C`$ the ratios of expected totals over all kept entries give this covariance (`theorem_2_4_4_pooled`), and the box means are symmetric under time reversal (`theorem_2_4_4_symm`). If one takes all complete triples instead, the covariance from the expected totals is negative for a probe $`z^{n-1}`$ with $`0<z<1`$ and every chain with one open and one closed state in a recording of six frames (`theorem_2_4_4_naive`).

**Theorem 2.5, symmetry and certificates.**

- The joint densities for an open and a closed dwell, a closed and an open one, and closed, open, closed (`theorem_2_5_density`).
- $`C_{OC}=C_{CO}^\top`$ for the covariances of an open dwell and the closed dwell after it, and of a closed dwell and the open dwell after it, for probe rates $`\ge0`$. The rank is at most $`r_{gw}-1`$, and $`r_{gw}=1`$ gives $`C_{OO}=C_{CC}=C_{OC}=0`$ (`theorem_2_5_1`). For the frames the symmetry holds with rank at most $`\operatorname{rank}P_{OC}-1`$ (`theorem_2_5_1_frames`). The converse fails for a cycle with four states (`theorem_2_5_1_cycle`).
- For a symmetric estimate and a positive definite covariance matrix the distance $`z_{PSD}`$ to the positive semidefinite cone is attained. If $`z_{PSD}>z\ge0`$, there is a dual matrix $`Y\succeq0`$ that separates (`theorem_2_5_2`).
- Let the covariance matrix of the estimate be positive definite, the estimate symmetric and $`z\ge0`$. If $`U^\top CU\succ0`$ on the whole ellipsoid, for $`U`$ with $`k\ge1`$ orthonormal columns, then every $`C\succeq0`$ in it has rank at least $`k`$ (`theorem_2_5_3`). If it contains the covariance of a reversible chain in continuous time, then $`r_{gw}\ge k+1`$. If it contains the covariance of the frames, then $`\operatorname{rank}P_{OC}\ge k+1`$ (`theorem_2_5_3_gateway`). For $`k=2`$ a sweep over one angle decides the condition, with at most four critical points besides $`\theta=\pi/2`$ unless the ratio is constant (`theorem_2_5_3_sweep`).
- Let the estimated covariance matrices be positive definite, the estimates of $`C`$ symmetric and $`z\ge0`$. If the ellipsoid covers the true value with probability at least $`1-\alpha`$, and this event is measurable, then each of the three tests errs with probability at most $`\alpha`$ (`tests_level`). The paper prints no such statement. It is added here.

**Theorem 2.6.** Let $`n_0\ge1`$. At every step $`1+\operatorname{rank}C_{OO}\le\operatorname{rank}P_{OC}\le\min(N_O,N_C)`$ for the frames and $`0<z_a\le1`$. If $`r_{gw}=1`$, the entries of this covariance are $`O(h^4)`$ for the probes $`e^{-s_ah}`$ with $`s_a>0`$, and $`O(h^6)`$ for fixed probes in $`(0,1)`$, as $`h\downarrow0`$ (`theorem_2_6`).

**Theorem 2.7.** Two explicit chains have the same dwell densities and the gateway ranks 1 and 2. For two distinct positive probe rates the first has $`C_{OO}=0`$, and the second has a $`C_{OO}`$ of rank 1 (`theorem_2_7`).

**Corollary 2.8.** For finitely many reversible molecules with fixed nonnegative weights of sum 1 the pooled covariance, cross moments and run sequence stay in the cones (`corollary_2_8_1`), but pooling can add rank (`corollary_2_8_2`).

**Theorem 2.9, a blocker of the open channel** with binding rate $`k_{on}>0`$. Detailed balance survives if and only if the unblocking rates are a positive multiple of the open occupancies (`theorem_2_9_1`). Then every decay rate of the open dwells rises by $`k_{on}`$ and the mean open time falls strictly (`theorem_2_9_2`). The gateway rank rises by at most one, and $`C_{OO}`$ of the blocked channel vanishes for all probes if and only if all open states have the same closing rate before the block (`theorem_2_9_3`).

**Remark 2.10.** In the printed example the blocker raises the median open time, although both decay rates rise and the mean falls (`remark_2_10`).

**Proposition 2.11.** For long steps the rate at which open runs start is of the exact order $`1/h`$ (`proposition_2_11_rate`). If the test statistic $`W_N`$ obeys the central limit theorem $`W_N-\sqrt N\,\delta_N\to N(0,1)`$ and $`\sqrt N\,\delta_N\to\kappa`$, the power of the one-sided test $`W_N>z_{1-\alpha}`$ tends to $`1-\Phi(z_{1-\alpha}-\kappa)`$. In the Gaussian model $`W_N\sim N(\sqrt N\,\delta,1)`$ with $`\delta>0`$ the least number of pairs for power at least $`1-\beta`$ is $`\lceil(z_{1-\alpha}+z_{1-\beta})^2/\delta^2\rceil`$ if $`z_{1-\alpha}+z_{1-\beta}\ge0`$ (`proposition_2_11_design`).

**Not covered:** Sections 3 to 5 (numerical methods, simulations, data analysis), the conjecture and the open questions of Section 6, and camera exposure, filters and misclassified frames. Of Section 2: how $`h_0`$ depends on the chain in Theorem 2.6 (2), an example of a driven chain for Theorem 2.5 (2), and Corollary 2.8 for infinitely many molecules and for general event-selection rules.

The guide in the folder [`lean`](lean/README.md) explains the definitions and how the proofs go.

## Check it

```bash
cd lean
./scripts/check.sh
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
