# Notes on scope

## Assumptions

No file declares an axiom, and no theorem has a published theorem as a hypothesis. The hypotheses are the assumptions of the paper about the channel, the frames and the statistics.

| Theorem of the paper | What is given |
| --- | --- |
| All theorems about the channel | a finite irreducible generator with detailed balance for a positive probability vector, at least one open and one closed state |
| Theorems about dwells and runs as events | in addition a stationary version of the chain with right-continuous paths. It exists by `process_exists` |
| Theorems 2.3 (1) to (3), 2.4 (3), (4), 2.6 | a step $h>0$ and frames without errors. Cutoffs $n_0\ge1$, probes $0<z_a\le1$, and caps $L_O,L_C\ge1$ for the box |
| Theorems 2.4 (1), (2), 2.5 (1) | a cutoff $t_0\ge0$ and probe rates $s_a\ge0$ |
| Theorem 2.3 (4) | a positive definite covariance matrix, and observed moments with indices at most $d$ |
| Theorem 2.5 (2), (3) | a positive definite covariance matrix and a symmetric estimate $\hat C$. For the compression a matrix $U$ with orthonormal columns |
| The level of the tests | the ellipsoid contains the true value with probability at least $1-\alpha$, and this event is measurable |
| Theorem 2.6 (2) | $r_{gw}=1$ |
| Corollary 2.8 | finitely many reversible molecules, and weights that are not negative and have the sum 1. No selection of events, except that the runs of the run sequence have a length of at least $n_0$ |
| Theorem 2.9 | $k_{on}>0$, and in parts (2), (3) unblocking rates $c\,\pi_i$ with $c>0$ |
| Proposition 2.11, design | a central limit theorem for the whitened statistic, and quantiles $\Phi(z_{1-\alpha})=1-\alpha$, $\Phi(z_{1-\beta})=1-\beta$ |

## Conventions

- **Time.** The process is observed from time 0 on. The paper numbers the frames by all integers. By stationarity the entry frame $s\ge0$ is arbitrary, and all statements hold for every such $s$.
- **Densities as limits.** "Given an opening at time $s$" is a condition of probability zero. Lean takes an opening between $s$ and $s+h$ and lets $h\downarrow0$. For two and three dwells the channel changes its class inside windows of length $\delta$, and the probability is divided by $\delta^2$ or $\delta^3$.
- **Runs without an end.** `openRun` is an infimum of natural numbers, and it is 0 if no closed frame follows. This has probability zero, the probes are 0 there, and the box events ask for lengths of at least 1.
- **Covariances in continuous time** are integrals of the probes against the joint densities, for $t>0$. In the frames they are Mathlib's covariances under the conditional probability, given that an open run starts at frame $s+1$.
- **Order of the moment cone.** For $d=0$ the matrix $L_{\rho(1-\rho)}$ has size zero, and the condition is $m_0\ge0$.
- **Theorem 2.2 (3).** The last bin is $[\tau_N,\infty)$. For bins of equal width it starts at $t_0+N\Delta$.
- **Theorem 2.4 (4).** The box and the pooled sampler are those of the paper, with $t_{start}=s+1$. The pooled mean is the ratio of the expected total and the expected number of kept box events.
- **Theorem 2.5 (3), sweep.** If the polynomial $G$ is zero, the ratio is constant, and $\theta=\pi/2$ alone decides.
- **Level of the tests.** The three bounds hold one by one. For the three tests together only the sum $3\alpha$ follows. The set on which a test rejects need not be measurable. Then the bound holds for its outer measure.
- **Remark 2.10.** The example has no direct transition between its two open states. The medians are given to five decimals.
- **Proposition 2.11.** The formula $\lceil(z_{1-\alpha}+z_{1-\beta})^2/\delta^2\rceil$ is for the Gaussian model $N(\sqrt N\,\delta,1)$ with $z_{1-\alpha}+z_{1-\beta}\ge0$, that is, $\alpha+\beta\le1$.
- **Default values.** Lean gives a value to every expression, for example 0 to $1/0$, to the inverse of a singular matrix and to an integral that does not exist. The conditional probabilities have conditions of positive probability: $J_{DT}>0$, $p_{box}>0$ and $\mathbb P(N\ge n_0)>0$ are parts of the theorems. $J$ is positive, the matrices $-S_{OO}$, $-S_{CC}$, $I-M_{OO}$, $I-M_{CC}$ are positive definite, and the covariance matrices of the estimates are positive definite by hypothesis. The infima $z_{HH}$, $z_{PSD}$ and $z_{r\le2}$ are over nonempty sets, and the first two have the lower bound 0. The denominator in the sweep is positive. The integrals exist: the probes are bounded and the densities decay exponentially, and inside a box the runs have finitely many lengths, so every function of them is bounded there. The ratio in the sweep is differentiable, because its denominator is positive.
