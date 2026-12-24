# What to read

This guide explains what the Lean files prove about *Timing Alone Catches Single Molecules Secretly Burning Energy* and where to look.

## The short version

1. The 41 compared theorems are in `GatingSDP/Paper/Theorems.lean`, under the numbers of the paper.
2. All their definitions are in `GatingSDP/Defs/Model.lean`: the chain and its matrices, the process, dwells and runs, the moment cone, the ellipsoids.
3. The other files in `GatingSDP/Paper` are steps on the way, with a few facts that are only there (listed below).
4. `RegistryChallenge.lean` repeats the definitions and the 41 theorems with open proofs in one file, for the comparator.

To trust the result, read the first two files. Lean checks the rest.

## The definitions

- **The chain.** `ReversibleCTMC O C` is a generator `Q` on the finite set `O ⊕ C` of open and closed states, with a positive probability vector `pi`, detailed balance $\pi_iQ_{ij}=\pi_jQ_{ji}$, and irreducibility: every state reaches every other one along transitions of positive rate. The theorems ask for at least one open and one closed state.
- **Its matrices.** `S` is $\Pi^{1/2}Q\Pi^{-1/2}$, with the blocks `SOO`, `SOC`, `SCO`, `SCC`. `uO`, `uC` are the flux vectors, `J` is the flux from open to closed, `gatewayRank` is $r_{gw}=\operatorname{rank}Q_{OC}$. `P h` is $e^{Qh}$ and `M h` is $e^{Sh}$.
- **The process.** `X.IsStationaryChain Pr ξ` says that `ξ t ω` is the state at time $t\ge0$ on the path $\omega$: every path is continuous from the right, and at times $0\le t_0\le\dots\le t_n$ the states are $i_0,\dots,i_n$ with probability $\pi(i_0)\prod_kP(t_{k+1}-t_k)_{i_ki_{k+1}}$. `process_exists` gives such a process for every chain.
- **Dwells.** `OpenOn ξ a b` is the event that the channel is open at every time of $[a,b]$, and `ClosedOn` is the same for closed. `fO`, `fC`, `fOC`, `fCO`, `fOCO`, `fCOC` are the matrix formulas for the densities of one, two and three successive dwells. That they are the densities is what `theorem_2_2_density`, `theorem_2_4_density` and `theorem_2_5_density` say.
- **Frames and runs.** `frames ξ h ω k` is the state at time $kh$, with a step $h>0$ in every theorem. `OpenEntry y s` says that frame $s$ is closed and frame $s+1$ is open. `runO y s` is the length of the open run that starts there, `runOC` the closed run after it, `runOCO` the next open run. `runC` and `runCO` are the same for a run that starts closed. A run that never ends has the value 0. This has probability zero, and the probes with $n_0\ge1$ are 0 there.
- **Boxes.** `BoxOCO y s LO LC` says that an open run starts at frame $s+1$ and that the three runs have lengths between 1 and $L_O$, $L_C$, $L_O$. `CompleteOCO y s T` says that three complete runs and the closed frame after them lie in the frames $0,\dots,T-1$, without caps.
- **Probes.** `expProbe t0 s t` is $\mathbb 1\{t\ge t_0\}e^{-s(t-t_0)}$, and `probe n0 z n` is $\mathbb 1\{n\ge n_0\}z^{n-n_0}$.
- **Covariances.** `covTriple f F φ` is the covariance matrix of the probes of a dwell and the next dwell of the same class, as integrals against the joint density `F` and the density `f`. `covRuns Pr y s E ψ` is the covariance matrix of the probes of two successive open runs, given the event `E`.
- **Moment cone.** `HausdorffLMI m d` are the two matrix inequalities of order $d$, for even and for odd $d$. `khh d` is the cone. `zHH` is the infimum of $\|\Sigma^{-1/2}(m-\hat m)\|$ over the cone. Only the moments in the finite set `I` are observed. Every theorem that uses `zHH` asks that $\Sigma$ is positive definite.
- **Ellipsoids of matrices.** `svec` writes a symmetric matrix as a vector, with $\sqrt2$ at the entries off the diagonal. `ellipsoidC Sig Chat z` is the set of symmetric $C$ with $\|\Sigma^{-1/2}\operatorname{svec}(C-\hat C)\|\le z$. `zPSD` is the distance from $\hat C$ to the positive semidefinite cone in this norm. `sweepRatio` and `zAngle` are the ratio of the angle sweep and its infimum over $[0,\pi)$. The theorems ask that $\Sigma$ is positive definite, that $\hat C$ is symmetric, and for the sweep that $U$ has orthonormal columns.
- **Blocker.** `blockerQ Q0 kon koff` adds one closed state that is joined to every open state, with the binding rate `kon` and the unblocking rates `koff`.

## The theorems

| Paper | Lean, in `Paper/Theorems.lean` | Proof, in the folder `Proofs` |
| --- | --- | --- |
| Section 2.1, the process | `process_exists` | `ChainExists`, `GridLimit` |
| Theorem 2.2 | `theorem_2_2_density`, `theorem_2_2_1`, `theorem_2_2_2`, `theorem_2_2_3`, `theorem_2_2_3_check` | `DwellLaw`, `Dwell`, `Bins`, `DensityLinks`, `BlockedChain` |
| Theorem 2.3 (1), (2) | `theorem_2_3_1`, `theorem_2_3_2` | `Sampling`, `Transition`, `Runs`, `RunLaw` |
| Theorem 2.3 (3) | `theorem_2_3_3_chain`, `theorem_2_3_3`, `theorem_2_3_3_outer` | `Runs`, `MomentConverse`, `SumsOfSquares`, `Examples` |
| Theorem 2.3 (4) | `theorem_2_3_4_program`, `theorem_2_3_4_duality` | `MomentProgram`, `Ellipsoid`, `ConeProjection` |
| Theorem 2.4, density, (1), (2) | `theorem_2_4_density`, `theorem_2_4_1`, `theorem_2_4_2` | `DwellLaw`, `Covariance`, `Factor`, `GramIntegral`, `Conditioning` |
| Theorem 2.4 (3) | `theorem_2_4_3` | `RunLaw`, `Discrete`, `Factor` |
| Theorem 2.4 (4) | `theorem_2_4_4_observed`, `theorem_2_4_4_box`, `theorem_2_4_4_pooled`, `theorem_2_4_4_symm`, `theorem_2_4_4_naive` | `Recording`, `BoxLaw` |
| Theorem 2.5 (1) | `theorem_2_5_density`, `theorem_2_5_1`, `theorem_2_5_1_frames`, `theorem_2_5_1_cycle` | `DwellLaw`, `DensityLinks`, `Certificates`, `RunLaw`, `Examples` |
| Theorem 2.5 (2) | `theorem_2_5_2` | `PsdProgram`, `Ellipsoid` |
| Theorem 2.5 (3) | `theorem_2_5_3`, `theorem_2_5_3_gateway`, `theorem_2_5_3_sweep` | `AngleSweep`, `MainMore` |
| Theorems 2.3 (4), 2.5 (2), (3), the level | `tests_level` | `MainMore` |
| Theorem 2.6 | `theorem_2_6` | `Discrete`, `SmallEstimate` and the other files `Small…` |
| Theorem 2.7 | `theorem_2_7` | `Twins`, `TwinChains`, `TwinRank` |
| Corollary 2.8 | `corollary_2_8_1`, `corollary_2_8_2` | `Pooling`, `PooledFrames`, `Examples` |
| Theorem 2.9 | `theorem_2_9_1`, `theorem_2_9_2`, `theorem_2_9_3` | `Blocker`, `BlockedChain`, `BlockerTail`, `Mean` |
| Remark 2.10 | `remark_2_10` | `Median` |
| Proposition 2.11 | `proposition_2_11_rate`, `proposition_2_11_design` | `Recording`, `Positivity`, `Design` |

The files `MainCones`, `MainCovariance`, `MainReversal`, `MainMore` and `MainBlocker` put the parts together.

## How the proofs go

1. **The process exists** (`ChainExists`). For each $m$ take the chain on the grid with step $1/m!$. Paths on the rational times form a compact space, because there are finitely many states, so these laws have a limit point. The mean number of jumps is bounded, so almost every path has a value immediately after every real time. These values form the process.
2. **Dwells are events of the process** (`DwellLaw`). By continuity from the right, "open on $[a,b]$" is the limit of "open at the points of a fine grid". The probability of the latter is a product of blocks of $P$, and its limit is $e^{tQ_{OO}}$ (`GridLimit`). Dividing by the length of the window gives the densities.
3. **Runs of frames** (`Cylinders`, `RunLaw`). The probability of a finite record is a product of blocks of $P$, and sums over the lengths are geometric series of matrices.
4. **The covariance** (`Covariance`, `Factor`). Integrated over the closed dwell in the middle, the joint density has the kernel $S_{OC}(-S_{CC})^{-1}S_{CO}=BB^\top$. Centering removes the direction $x$, which lies in the row space of $B$. So the rank falls by one. In the frames $I-M_{CC}$ takes the place of $-S_{CC}$.
5. **The moment theorem** (`SumsOfSquares`, `MomentConverse`). A polynomial that is not negative on $[0,1]$ is a combination of squares with the weights $1$ and $x(1-x)$, or $x$ and $1-x$. If numbers were not moments, a plane would separate them from the closed cone of moments. Its coefficients are such a polynomial, and the matrix inequalities contradict it.
6. **Duality** (`ConeProjection`, `Ellipsoid`). Both programs ask for the distance from a point to a convex cone in the norm of an ellipsoid. The difference between the point and its projection onto the closure of the cone gives the certificate.
7. **Small steps** (`SmallEstimate`). If $r_{gw}=1$, then $M_{OC}$ is a matrix of rank one up to an error $O(h^3)$. After centering only the error is left.

## Where the Lean proof differs from the paper

- **Theorem 2.2, 2.4, 2.5, densities.** The paper takes the densities from the theory of aggregated Markov chains. Lean defines them by the printed formulas and proves that they are limits of probabilities of the process.
- **Theorem 2.3 (3).** The paper cites the theory of moments. Lean proves the theorem.
- **Theorem 2.5 (1).** The paper argues with the time reversal of the process. Lean uses that $S$ is symmetric.
- **Theorem 2.9 (3).** The paper says when the covariance stays zero. Lean proves that this condition is also necessary.
- **Theorem 2.9 (1).** The condition on the cycle is stated for every path of positive rates, not only for one.

## Where the statements differ from version 1 of the paper

- **Theorem 2.2 (3).** The tail bin is $[t_0+K\Delta,\infty)$. The paper prints $[K\Delta,\infty)$, which is right for $t_0=0$ only.
- **Theorem 2.3 (3).** The equivalence is stated for all real numbers $m_0,\dots,m_d$, not only for the sequence of a chain.
- **Theorems 2.3 (4), 2.5 (2), (3).** The covariance matrix is positive definite, the radius is not negative, and the estimate $\hat C$ is symmetric. For $k=2$ the case of a constant ratio is included.
- **Theorem 2.4 (4).** The caps are at least 1.
- **Theorem 2.9.** The factor $c$ of the unblocking rates is positive. In part (3) the condition for a vanishing covariance is necessary, too.
- **Remark 2.10.** The two open states have no direct transition.
- **Proposition 2.11.** The central limit theorem in the hypothesis is $W_N-\sqrt N\,\delta_N\to N(0,1)$. The least number of pairs, for power at least $1-\beta$, is for the Gaussian model $N(\sqrt N\,\delta,1)$ with $\delta>0$ and $\alpha+\beta\le1$.

Footnote 2 in version 1 of the paper describes the first release of the Lean files. That release started from the matrix formulas. This one also has the process, the moment theorem, the recordings of fixed length, the duality and the statistics of Proposition 2.11.

## What is only in the library

These claims of Section 2 are proved, but they are not among the compared theorems. `CLAIM_MAP.tsv` marks them with "no" in the last column.

- Definition 2.1: the ranks of $Q_{OC}$, $Q_{CO}$ and $S_{OC}$ agree, $S_{OO}$ and $S_{CC}$ are negative definite, the formulas for $u_O$, $u_C$ and $J$ (`def_2_1`), and detailed balance is the symmetry of $S$ (`def_2_1_balance`). $\pi$ is the only stationary distribution (`sec_2_1_stationary`).
- Section 2.1: the entry distribution and the exit rates of an open dwell (`sec_2_1_vectors`, `sec_2_1_entry_exit`).
- Theorem 2.3 (4): the norms are those with the square root of the covariance matrix (`mahal_eq_norm`).
- Theorem 2.4 (4): the sampler that pools pairs of runs (`thm_2_4_4_pooled_pairs`).
- Corollary 2.8 (1): the pooled cross moments of open and closed runs at a finite step (`cor_2_8_1_frames`). The compared theorem has them in continuous time. For one molecule in the frames see `theorem_2_5_1_frames`.
- Theorem 2.9: the occupancies of the blocked chain (`thm_2_9_exists`).

## What is not covered

- Sections 3 to 5: numerical methods, simulations, data analysis and structures. They are computations, not theorems.
- Open Question 6.1, Conjecture 6.2 and Open Question 6.3.
- That an estimated ellipsoid covers the true value, and that the test statistic obeys a central limit theorem. The first is a hypothesis of `tests_level`, the second one of `proposition_2_11_design`.
- In Theorem 2.5 (2) and (3) the paper forms the ellipsoid around an estimate $\hat C$. Lean asks that $\hat C$ is symmetric. An estimate that is not has to be replaced by its symmetric part first.
- In Theorem 2.5 (2) an example of a chain without detailed balance whose dwell densities are completely monotone but whose covariance is flagged. Lean proves that the certificate is right, not that it finds every such chain.
- In Theorem 2.6 (2) how $h_0$ depends on $\|S\|$ and $\lambda_{\min}(-S_{CC})$. Lean has the bounds for $h\downarrow0$.
- Corollary 2.8 for infinitely many molecules and for general event-selection rules, and the advice on estimation in its part (2). Lean has all successive open dwells, for the frames the masked probes of successive open runs, and the run sequence given a length of at least $n_0$.
- Camera exposure, filters and misclassified frames. The frames are the states at the times $kh$.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
