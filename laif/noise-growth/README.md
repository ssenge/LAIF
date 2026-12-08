# Multiplicative noise raises the growth rate when rare in stage-structured populations

8 Dec 2026

## Result

| Result | Statement | Status |
|---|---|---|
| Theorem 1 | Stage-structured population with primitive mean projection matrix $\bar B$ and projection matrices $B_t = \bar B \circ e^{sZ_t}$ (entrywise), with bounded noise $Z_t$ that is independent and identically distributed in time and has $\mathbb E Z_t = 0$ on the log scale. The stochastic growth rate $\gamma(s)$ satisfies $\gamma(s) \ge \log \rho(\bar B)$ for every $s$. Either the noise is the same on every positive entry of $\bar B$, and then $\gamma(s) = \log \rho(\bar B)$ for all $s$, or $\gamma(s) > \log \rho(\bar B)$ for every $s \ne 0$. Near $s = 0$, $\gamma(s) = \log\rho(\bar B) + \tfrac{s^2}{2}\,\mathbb E[\mathrm{Var}_w Z] + O(s^3)$ | Claim, assuming the analyticity of the Lyapunov exponent and its second-order expansion [2, 3]; Lean for the last step of part 3 and the variance identity; numerical checks. Convexity in $s$ is a case of [4] |
| Corollary 2 | Stochastic LPA (larva, pupa, adult) model of [1] under the hypotheses of its Theorem 5.2, with log-mean-zero noise on larval recruitment, larval survival and adult recruitment and survival that is independent and identically distributed in time: unless the three noise terms are almost surely equal, the critical birth rate for persistence is strictly below its deterministic value $\mu_a/(1 - \mu_l)$. This is the case of noise independent in time of a conjecture of [1], which was supported there by a small-noise expansion | Claim, as Theorem 1 |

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

Proof. For a fixed realization, every entry of the product $B_t(s)\cdots B_1(s)$ is a sum over stage paths of
$c\,e^{sS}$, where $c > 0$ is a product of entries of $\bar B$ and $S$ is the sum of the noise along the path. So
$F_t(s) = \log \mathbf 1^\top B_t(s)\cdots B_1(s)x_0$ is a log-sum-exp of linear functions of $s$, hence convex. Then
$\varphi_t(s) = \mathbb E F_t(s)/t$ is convex, and $\gamma = \lim_t \varphi_t$ is convex. Convexity of the growth rate
of random nonnegative matrix products in such parameters was shown in [4].

At $s = 0$ the path weights do not depend on the noise, so $\varphi_t'(0)$ is a fixed linear combination of the
$\mathbb E Z_{\tau,ij} = 0$, and $\varphi_t'(0) = 0$. A convex function lies above its tangent, so
$\varphi_t(s) \ge \varphi_t(0) = \frac1t \log \mathbf 1^\top\bar B^t x_0$, and part 1 follows as $t \to \infty$.

$\varphi_t''(0) = \frac1t\,\mathbb E\,\mathrm{Var}_\pi(S)$, the variance of the path sum under the path law $\pi$ at $s = 0$.
Independence in time and mean zero remove all products of noise at different times, so
$\varphi_t''(0) = \frac1t\sum_\tau \mathbb E\big[\mathrm{Var}_{\pi_\tau} Z_\tau\big]$, with $\pi_\tau$ the law of the entry
used at step $\tau$. By primitivity $\pi_\tau \to w$ away from the two ends. Products of $k$ consecutive matrices
are positive for some $k$, and they map the positive cone strictly into itself, uniformly in the noise. So $\gamma$
is real-analytic in $s$ [2], as a locally uniform limit of the analytic $\varphi_t$ on a complex neighbourhood, and
$\gamma''(0) = \lim_t \varphi_t''(0) = \mathbb E[\mathrm{Var}_w Z]$. This is part 2 (the same value as the classical
small-noise approximation [3]).

Since $w_{ij} > 0$ exactly on the positive entries, $\mathbb E[\mathrm{Var}_w Z] = 0$ only if $Z_t$ is constant there.
Otherwise $\gamma''(0) > 0$, so $\gamma(s) \ge \gamma(0) + cs^2$ for $|s| \le \delta$ and some $c, \delta > 0$. A
convex function with this property lies strictly above $\gamma(0)$ at every $s \ne 0$. This is part 3.

Corollary 2 follows under the hypotheses of Theorem 5.2 of [1] (positive cannibalism coefficients, bounded noise, $(1 - \mu_a)e^{\xi^a_t} \le 1 - \delta$), which make the sign of $\gamma$ decide between persistence and extinction. The birth rate $b$ multiplies one entry, $\gamma$ is strictly increasing in $b$ [1], and
$\gamma = 0$ at $b = \mu_a/(1 - \mu_l)$ without noise. Unless $\xi^l = \xi^p = \xi^a$, Theorem 1 gives $\gamma > 0$
there, so $b_{\mathrm{crit}} < \mu_a/(1 - \mu_l)$. The perfectly correlated case of [1] with unequal amplitudes, such as $\xi^l = 2\xi^p = 2\xi^a$, is covered as well.

Scope: bounded noise, independent and identically distributed in time. Part 1 holds for any stationary noise
with mean zero, since it uses only convexity and $\varphi_t'(0) = 0$. Independence in time is needed for parts 2
and 3. Take $\alpha_t, \beta_t$ independent, bounded, with mean zero, and set $\xi^a_t = \alpha_t - \alpha_{t-1}$,
$\xi^p_t = \alpha_t - \beta_{t-1}$, $\xi^l_t = \beta_t - \alpha_{t-1}$. This noise is stationary with mean zero and the
three terms are not perfectly correlated, but the products telescope to $D_t \bar B^t D_0^{-1}$ with diagonal $D_t$,
so $\gamma = \log\lambda$ and the critical birth rate keeps its deterministic value. For stationary noise the
conjecture of [1] therefore needs a condition beyond imperfect correlation.

## Lean

`lean/NoiseGrowth/Basic.lean`, Lean 4 with Mathlib:

- `lt_of_convex_of_quadratic`: a convex function on $\mathbb R$ with $\varphi(s) \ge \varphi(0) + cs^2$ for
  $|s| \le \delta$ satisfies $\varphi(s) > \varphi(0)$ for every $s \ne 0$ (last step of part 3);
- `weighted_variance_eq`, `weighted_variance_nonneg_and_eq_zero`: with weights summing to one,
  $\sum w z^2 - (\sum w z)^2 = \sum w (z - m)^2 \ge 0$, and it vanishes only if $z$ is constant on the entries of
  positive weight;
- non-vacuity: `lt_of_convex_of_quadratic_nonvacuous` ($\varphi(s) = s^2$) and `weighted_variance_pos_example`.

`axioms.txt`: only `propext`, `Classical.choice` and `Quot.sound`.

Not formalized: the convexity of the log-sum-exp path sums, the Lyapunov exponent and its analyticity, the
second-order formula, and Corollary 2.

## Scripts

`sim/check.py` (asserts): the telescoping stationary noise above (growth rate $\log\lambda$ up to $10^{-3}$); the linearized LPA model at the deterministic critical birth rate, with scalar noise
(growth rate equal to $s\,\overline{\zeta}$ up to $10^{-4}$) and with independent larval and adult noise (growth
rate positive, convex on the grid $s = 0, 0.1, 0.2, 0.3$, and within 15 % of the second-order value at
$s = 0.1$); five random four-stage matrices with Gaussian noise at $s = 0.5$ (growth rate above $\log\lambda$, close
to the second-order value).

## References

[1] G. Roth, S. J. Schreiber, Persistence in fluctuating environments for interacting structured populations,
J. Math. Biol. 69 (2014) 1267–1317. arXiv:1304.1862.
[2] D. Ruelle, Analyticity properties of the characteristic exponents of random matrix products, Adv. Math. 32
(1979).
[3] S. Tuljapurkar, Population Dynamics in Variable Environments, Springer, 1990.
[4] J. E. Cohen, Convexity properties of products of random nonnegative matrices, Proc. Natl. Acad. Sci. USA 77
(1980) 3749–3752.

## Use of AI

The proofs, scripts and Lean files were developed with Claude Opus 5.5.
