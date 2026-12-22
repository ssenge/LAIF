# Multiplicative noise raises the growth rate when rare in stage-structured populations

8 December 2026, updated 22 December 2026

## Result

| Result | Statement | Status |
|---|---|---|
| Theorem 1 | Stage-structured population with primitive mean projection matrix $\bar B$ and projection matrices $B_t = \bar B \circ e^{sZ_t}$ (entrywise), with bounded noise $Z_t$ that is independent and identically distributed in time and has $\mathbb E Z_t = 0$ on the log scale. The stochastic growth rate $\gamma(s)$ satisfies $\gamma(s) \ge \log \rho(\bar B)$ for every $s$. Either the noise is the same on every positive entry of $\bar B$, and then $\gamma(s) = \log \rho(\bar B)$ for all $s$, or $\gamma(s) > \log \rho(\bar B)$ for every $s \ne 0$. For $\lvert s\rvert \le 1$, $\gamma(s) = \log\rho(\bar B) + \tfrac{s^2}{2}\,\mathbb E[\mathrm{Var}_w Z] + O(\lvert s\rvert^3)$ | Lean (all three parts); written proof below; numerical checks. The second-order term is that of [1, (15)]; part 1 also follows from the convexity in [4] |
| Corollary 2 | Stochastic LPA (larva, pupa, adult) model of [1] with bounded log-mean-zero noise $s\xi^l, s\xi^p, s\xi^a$ that is independent and identically distributed in time: the growth rate when rare vanishes at exactly one birth rate $b_c(s)$. Unless the three terms are almost surely equal, $b_c(s) < b_0 = \mu_a/(1 - \mu_l)$ for every $s \ne 0$, and $b_c(s)/b_0 = 1 - \frac{s^2}{2(1 + 2\mu_a)}\big(\mu_a\mathbb E(\xi^l - \xi^p)^2 + \mathbb E(\xi^l - \xi^a)^2 + \mathbb E(\xi^p - \xi^a)^2\big) + O(\lvert s\rvert^3)$. Under the hypotheses of [1, Theorem 5.2], $b_c(s)$ is the critical birth rate for persistence; this is the case of noise independent in time of a conjecture of [1] | Lean: growth when rare is positive for all birth rates above some $b_1 < b_0$ unless the terms are equal, and zero at $b_0$ if they are. Claim (written proof below): uniqueness of $b_c(s)$, its expansion, and persistence. Simulations of $b_c(s)$ for four noise types |

## Setting

[1] gives a persistence theory for interacting structured populations in fluctuating environments. A population
persists when its growth rate when rare, the dominant Lyapunov exponent of the products of the linearized projection
matrices $B_t$, is positive. In the stochastic LPA model of flour beetles, larval recruitment $bA_t$ carries the
factor $e^{\xi^l_t}$, larval survival $(1 - \mu_l)L_t$ the factor $e^{\xi^p_t}$, and adult recruitment and survival
$P_t + (1 - \mu_a)A_t$ the factor $e^{\xi^a_t}$, besides cannibalism terms that equal one at low density. The
linearization at extinction is therefore $\bar B \circ e^{Z_t}$ with $\bar B$ the deterministic LPA matrix at low
density.

[1] shows that there is a critical birth rate $b_{\mathrm{crit}}$ separating extinction from persistence. When
$\xi^l = \xi^p = \xi^a$ with mean zero, $b_{\mathrm{crit}} = \mu_a/(1 - \mu_l)$, the deterministic value. When the three
terms are not perfectly correlated, [1] conjectures that this form of noise always decreases the critical birth rate.

## Theorem 1

Let $\bar B \ge 0$ be primitive with dominant eigenvalue $\lambda$, right and left Perron vectors $u, v > 0$, $v^\top u = 1$.
Let $Z_t$ be independent and identically distributed random matrices on the support of $\bar B$, bounded, with
$\mathbb E Z_{t,ij} = 0$. Let $B_t(s) = \bar B \circ e^{sZ_t}$ and $\gamma(s) = \lim_t \frac1t \mathbb E \log \lVert B_t(s)\cdots B_1(s)\rVert$.
Write $w_{ij} = v_i \bar b_{ij} u_j/\lambda$, a probability on the positive entries of $\bar B$.

1. $\gamma(s) \ge \log\lambda$ for all $s$.
2. $\gamma(s) = \log\lambda + \tfrac{s^2}{2}\,\mathbb E\big[\sum_{ij} w_{ij} Z_{ij}^2 - (\sum_{ij} w_{ij} Z_{ij})^2\big] + O(s^3)$.
3. If $Z_t$ is not almost surely constant on the positive entries of $\bar B$, then $\gamma(s) > \log\lambda$ for every
   $s \ne 0$. Otherwise $B_t = e^{s\zeta_t}\bar B$ and $\gamma(s) = \log\lambda$.

Proof. Put $E = \{(i,j) : \bar b_{ij} > 0\}$, let $\lvert Z\rvert \le M$, $x_0 = \mathbf 1$, $x_{t+1} = B_t(s)x_t$, $a_t = v^\top x_t$ and
$q_t(i,j) = v_i\bar b_{ij}x_{t,j}/(\lambda a_t)$. Since $v^\top\bar B = \lambda v^\top$, $q_t$ is a probability on $E$, and

$$\log a_{t+1} = \log\lambda + \log a_t + \log\sum_E q_t(i,j)\,e^{sZ_{t,ij}}.$$

*Expected gain.* Let $g_s(q) = \mathbb E\log\sum_E q_{ij}e^{sZ_{ij}}$. By Jensen's inequality the logarithm is at least
$s\sum q_{ij}Z_{ij}$, which has mean zero, so $g_s(q) \ge 0$. If $Z$ is not almost surely constant on $E$ and $s \ne 0$, the
inequality is strict for every $q$ that is positive on $E$, and by continuity and compactness $g_s(q) \ge \kappa > 0$ for all $q$ with
$q \ge c > 0$ on $E$. Taylor's formula with third derivative at most $(2M)^3$ gives
$\lvert g_s(q) - \tfrac{s^2}{2}\mathbb E\mathrm{Var}_q Z\rvert \le \tfrac43M^3\lvert s\rvert^3$.

*The state.* Let $\bar B^k > 0$. Comparing $B_t(s)$ with $e^{\pm\lvert s\rvert M}\bar B$ over $k$ steps gives a constant $c > 0$ with
$q_t \ge c$ on $E$ for all $t \ge k$ and all realizations. In the norm $\sum_i v_i\lvert y_i\rvert$ the matrix $(\bar B/\lambda)^k$ contracts the
vectors with $v^\top d = 0$ by a factor $1 - \eta$, and one noisy step differs from one step of $\bar B$ by $O(\lvert s\rvert)$. So
$\lvert q_t - w\rvert \le C(\lvert s\rvert + r^t)$ for $\lvert s\rvert \le 1$ with some $r < 1$.

*Conclusion.* $q_t$ depends on $Z_0, \dots, Z_{t-1}$ only and is independent of $Z_t$, so
$\mathbb E\log a_t = \log a_0 + t\log\lambda + \sum_{\tau<t}\mathbb E\,g_s(q_\tau)$. The limit $\gamma(s)$ exists by Fekete's lemma, and
the three bounds on $g_s$ give the three parts. If $Z = \zeta$ on $E$, then $g_s(q) = s\,\mathbb E\zeta = 0$. $\square$

## Corollary 2

*One critical birth rate.* The products are sums over life-cycle paths with a factor $b^j$ for $j$ births, so $\gamma$ is convex and
nondecreasing in $\log b$. It is at least $\log\rho(\bar B(b))$, which tends to infinity, and it is negative for small $b$, since at
$b = 0$ only the adult loop remains, with growth rate $\log(1 - \mu_a)$. So it has exactly one zero, where it changes sign.

*The decrease.* At $b_0$ the dominant eigenvalue is one, and Theorem 1 gives $\gamma > 0$ unless the terms are equal. The weights $w$ at
$b_0$ are $\mu_a/(1 + 2\mu_a)$ on births, the same on the step from larvae to pupae, and $1/(1 + 2\mu_a)$ on the two entries that carry $\xi^a$. The
derivative of $\log\rho$ in $\log b$ is the weight of the births. The expansion of Theorem 1 is uniform for $b$ near $b_0$, and solving
$\gamma = 0$ for $b$ gives the formula.

*Persistence.* Under the hypotheses of [1, Theorem 5.2] (positive cannibalism coefficients, bounded noise,
$(1 - \mu_a)e^{s\xi^a_t} \le 1 - \delta$) the sign of $\gamma$ decides between extinction and persistence. Terms that are perfectly correlated with
unequal amplitudes, such as $\xi^l = 2\xi^p = 2\xi^a$, are covered as well.

*Noise that is correlated in time.* Part 1 of Theorem 1 holds for stationary noise with mean zero, by Jensen's inequality on the path sums. The strict
inequality needs more. Take $\alpha_t, \beta_t$ mutually independent, bounded, with mean zero, the $\alpha_t$ identically distributed and the $\beta_t$
identically distributed, and set $\xi^a_t = \alpha_t - \alpha_{t-1}$, $\xi^p_t = \alpha_t - \beta_{t-1}$, $\xi^l_t = \beta_t - \alpha_{t-1}$. This noise is
stationary and ergodic with mean zero and the three terms are not perfectly correlated, but the products telescope to $D_{t-1}\bar B^tD_{-1}^{-1}$ with diagonal
$D_t$, so $\gamma = \log\lambda$ and the critical birth rate keeps its deterministic value. This suggests that for stationary noise the conjecture of [1] needs a
condition beyond imperfect correlation.

## Lean

`lean/NoiseGrowth/`, Lean 4 with Mathlib:

- `Defs.lean`: the noisy projection matrices, the population vector, the noise hypotheses (`IsNoise`) and the average
  growth $\frac1t\mathbb E\log\sum_i x_{t,i}$ (`growthAvg`).
- `Step.lean`, `Cone.lean`, `Contraction.lean`, `Expansion.lean`: the expected gain of one step, the one-step identity and the lower
  bound on the state, the contraction towards the stationary weights, and the existence of the limit.
- `Main.lean`: `growth_main` (the limit $\gamma(s)$ exists, $\gamma(s) \ge \log\lambda$, equality for noise that is the same on
  all positive entries, strict inequality for every $s \ne 0$ otherwise) and `growth_second_order` (the expansion in part 2). Together these are
  Theorem 1. The matrix enters with a positive eigenvalue $\lambda$ and positive eigenvectors.
- `LPA.lean`: `lpa_critical_lt` (unless the three noise terms are almost surely equal, the growth rate when rare is positive for all birth rates
  above some $b_1 < \mu_a/(1 - \mu_l)$) and `lpa_common_noise` (with one common noise term it is zero at $\mu_a/(1 - \mu_l)$).
- `Basic.lean`: a second route to part 3 by convexity (`lt_of_convex_of_quadratic`) and the variance identity (`weighted_variance_eq`,
  `weighted_variance_nonneg_and_eq_zero`).
- Non-vacuity: the `_nonvacuous` theorems apply the main theorems to independent fair coins, among them the LPA matrix with
  $\mu_l = \mu_a = 1/2$.

`axioms.txt`: only `propext`, `Classical.choice` and `Quot.sound`.

Not formalized: in Corollary 2, that the zero $b_c(s)$ is unique, its expansion in $s$, and the link to persistence through [1, Theorem 5.2]; the
example of noise that is correlated in time. In `growth_second_order` the constant may depend on the noise distribution.

## Scripts

`sim/check.py` (asserts): the telescoping stationary noise above (growth rate $\log\lambda$ up to $10^{-3}$); the linearized LPA model at the deterministic critical birth rate, with scalar noise
(growth rate equal to $s\,\overline{\zeta}$ up to $10^{-4}$) and with independent larval and adult noise (growth
rate positive, convex on the grid $s = 0, 0.1, 0.2, 0.3$, and within 15 % of the second-order value at
$s = 0.1$); five random four-stage matrices with Gaussian noise at $s = 0.5$ (growth rate above $\log\lambda$, close
to the second-order value).

`sim/critical_birth.py <folder> <noise type>` (asserts): the zero $b_c(s)$ of the simulated growth rate at $\mu_a = 0.5$, $\mu_l = 0.2$, for noise on births
only, on adults only, on all three stages independently, and equal noise, $s = 0.1, \dots, 0.6$. At $s = 0.1$ it agrees with the formula of Corollary 2 to
within $2 \cdot 10^{-4}$. The weighted noise sum, which has mean zero, is subtracted to reduce the variance.

## References

[1] G. Roth, S. J. Schreiber, Persistence in fluctuating environments for interacting structured populations,
J. Math. Biol. 69 (2014) 1267–1317. arXiv:1304.1862.
[2] (background: the exponent is analytic in the parameters) D. Ruelle, Analyticity properties of the characteristic exponents of random matrix products, Adv. Math. 32
(1979).
[3] (background: small-noise approximations) S. Tuljapurkar, Population Dynamics in Variable Environments, Springer, 1990.
[4] J. E. Cohen, Convexity properties of products of random nonnegative matrices, Proc. Natl. Acad. Sci. USA 77
(1980) 3749–3752.

## Use of AI

The proofs, scripts and Lean files were developed with Claude Opus 5.5 and Claude Opus 5.6.
