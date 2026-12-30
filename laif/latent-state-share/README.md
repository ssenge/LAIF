# How much of a latent is state? A lower bound from lag correlations

Written 30 Dec 2026.

A world model can keep a latent of healthy variance that reads the noise of the frames instead of the state. In [1] this is called signal collapse; statistics of the training sample cannot detect it, and a held-out probe with state labels can. This page gives lower bounds on the share of the variance of a latent that comes from the state. They use only the correlations of the latent with itself at a few time lags on held-out trajectories, need no state labels, and hold for any fixed encoder of a single frame, linear or not, when the frame noise is independent over time.

The simplest bound, by a single lag correlation, is known [2]. For reversible dynamics the bounds below combine several lags. For a scalar latent and a positive transition operator the bound is the best possible from these lags.

## Setting

The state s_t is a stationary Markov chain with law π and transition operator P on L²(π), (Pg)(s) = E[g(s_{t+1}) | s_t = s]. The frames o_t are independent given the states, o_t depends only on s_t, and the law of o_t given s_t is the same at all times. The latent is z_t = f(o_t) for any function f with 0 < Var z < ∞. Let g(s) = E[z_t | s_t = s] − E z and

    R = Var(E[z | s]) / Var z = |g|² / Var z,

the **state share** of the latent: the largest R² with which z can be predicted from the state. It is 0 for a latent that reads only frame noise and 1 for a latent that is a function of the state. Let c_h = Cov(z_t, z_{t+h}) and ρ_h = c_h / Var z for h ≥ 1.

The chain is *reversible* when P is self-adjoint, and P is *positive* when in addition ⟨g, Pg⟩ ≥ 0 for all g.

## Results

**Known bound [2, Proposition 2].** For every stationary chain, reversible or not, R ≥ |ρ_h| for every h ≥ 1. In [2] it reads R ≥ ρ_h, for a signal plus an uncorrelated error and data centred per unit, and it also covers errors with bounded persistence; the absolute value follows from the proof below.

**Theorem 1 (several lags).** Let P be self-adjoint. For k ≥ 1 let c = (c_1, …, c_k)ᵀ and H = (c_{i+j}), i, j = 1, …, k. Then H is positive semidefinite and, with the pseudo-inverse H⁺,

    R · Var z ≥ cᵀ H⁺ c.

For k = 1 and ρ_2 > 0 this reads R ≥ ρ_1² / ρ_2. The bound uses the lags 1 to 2k and does not decrease in k. Equality holds exactly when g is a sum of eigenfunctions of P with at most k distinct nonzero eigenvalues.

**Theorem 2 (best possible).** Let P be positive and H nonsingular. Among all models of the setting with a positive P that have the same Var z and the same c_1, …, c_{2k}, the smallest value of R · Var z is cᵀ H^{−1} c, and it is attained.

If P is only self-adjoint, Theorem 1 holds but need not be the best possible: for c_1 = 0 and c_2 > 0 it gives 0 for k = 1, while R ≥ ρ_2.

**Theorem 3 (vector latents).** Let P be self-adjoint, let z_t take values in ℝ^d with finite second moments and let C_h = Cov(z_t, z_{t+h}). Then C_h is symmetric, C_2 is positive semidefinite, and in the order of symmetric matrices

    Cov(E[z | s]) ⪰ C_1 C_2⁺ C_1.

## When the bounds do not apply

- **No reversibility.** The bounds of Theorems 1 and 3 can fail. For the chain on three states that stays with probability 0.6 and steps from s to s + 1 (mod 3) with probability 0.4, and the noise-free latent z = √2 cos(2πs/3), R = 1 while ρ_1²/ρ_2 = 0.4²/0.04 = 4. The rotating state in the example of [1] is not reversible either. In these cases R ≥ |ρ_h| still holds. More generally, since g(s_t) is a stationary process, the Toeplitz matrix with R on the diagonal and ρ_{|i−j|} off the diagonal is positive semidefinite, which can give more: R ≥ 0.546 from the two lags of the example. For x_{t+1} = Ax_t + w_t with A stable and normal white noise of covariance Q, the chain is reversible exactly when AQ = QAᵀ; systems with position and velocity are in general not.
- **Actions that depend on the frame noise.** Actions are covered when a_t depends only on s_t and on fresh randomness, with P the transition operator under this policy. If the action uses the noisy frame, even R ≥ |ρ_h| can fail: for s_{t+1} = ε_t and z_t = s_t + 2ε_t with independent normal ε_t, R = 0.2 and ρ_1 = 0.4.
- **Frame noise that is correlated in time** can move the bounds in either direction.
- **No stationarity.** Episodes that start from a fixed reset, or a policy that changes over time, are outside the setting.
- **Anything with memory can count as state**, including a static background or a moving distractor, so the bounds do not show that the latent holds the state of the task. Covariances that are centred in each episode remove a static background, with a bias of order 1/T for episodes of length T.
- **Population values.** The statements are about exact covariances, on data that the encoder was not trained on. Estimates can exceed R: in a simulation with 200000 steps the estimate for k = 2 was 0.885 for a share of 0.867, itself estimated with fresh noise, and for a share near 0.01 the estimates were negative (`sim/check.py`). A use on data needs a confidence interval, and H⁺ is sensitive when H is close to singular.
- **Trained models.** The bounds have been tested only on the small trained encoders of the next section, not on a full-size world model.

## Test on small trained encoders

**World and model.** A bump moves in the unit square by a random walk that is reflected at the walls, so the dynamics are reversible by construction. The frames have 32 × 32 pixels and white pixel noise of standard deviation 0.5 or 2. A small convolutional encoder to 4 latents and a predictor of the next latent from the latent and the action are trained for 1500 steps with the prediction loss and SIGReg, on 2, 16 or 256 trajectories of 50 frames. With three seeds this gives 18 encoders. All numbers are from 400 held-out trajectories. The share and the bounds are for the whole latent, with covariances summed over the 4 coordinates, for which the same proofs apply. The true share is estimated from two independent noise draws of the same states.

| Held-out bound | 5 % bootstrap lower end at most the true share | Median of estimate / true share (8 encoders with share ≥ 0.1) |
|---|---|---|
| ρ_1 | 16 of 18 | 0.82 |
| ρ_1² / ρ_2 | 18 of 18 | 0.96 |

In the two other cases for ρ_1 the true share was itself estimated slightly below 0. Of the 18 encoders, 10 read almost only noise (share at most 0.012) although their latents vary; ρ_1 was at most 0.006 for all of these and at least 0.26 for the other 8.

**Scope.** One toy world, a very small encoder, reversible dynamics, held-out data, and only the two bounds of the table. The table does not support the bounds with more lags, whose single estimates should not be used without a confidence interval.

## Proofs

**Lag covariances.** Given the states, z_t and z_{t+h} are independent for h ≥ 1, so c_h = E[g(s_t) g(s_{t+h})] = ⟨g, P^h g⟩. Since |P^h| ≤ 1, |c_h| ≤ |g|² = R · Var z, which is the known bound.

**Theorem 1.** As P is self-adjoint, H_ij = ⟨g, P^{i+j} g⟩ = ⟨P^i g, P^j g⟩ is the Gram matrix of Pg, …, P^k g, and c_i = ⟨g, P^i g⟩. So H ⪰ 0 and cᵀH⁺c is the squared length of the projection of g onto V_k = span(Pg, …, P^k g). It is at most |g|² and does not decrease in k. Equality means g ∈ V_k, that is, q(P)g = 0 for a polynomial q of degree at most k with q(0) = 1. By the spectral theorem this holds exactly when the spectral measure of g sits on the zeros of such a q, that is, on at most k points, none of them 0.

**Theorem 2.** Let m be the spectral measure of g on [0, 1], so that m has mass R · Var z and c_h = ∫ x^h dm. The measure ν = x dm has the moments ∫ x^j dν = c_{j+1} for j = 0, …, 2k − 1, no mass at 0, and at least k points in its support because H is nonsingular. Its Gauss quadrature with k nodes x_i ∈ (0, 1] and weights w_i > 0 has the same 2k moments (if ν has exactly k points, it is its own quadrature). Take k independent chains σ_i on {−1, 1} that change sign with probability (1 − x_i)/2, the state s = (σ_1, …, σ_k), and z_t = Σ_i √(w_i/x_i) σ_i + n_t with white noise n_t. This chain is reversible, its eigenvalues are products of the x_i, so its operator is positive, and its lag covariances are Σ_i w_i x_i^{h−1} = c_h for h = 1, …, 2k. Its state part has at most k distinct nonzero eigenvalues, so by the equality case of Theorem 1 its variance is cᵀH^{−1}c. By Theorem 1 for the original model this is at most Var z, so the noise variance can be chosen to make the variance of the latent Var z. No model does better by Theorem 1.

**Theorem 3.** With g the vector of the functions g_a = E[z_a | s] − E z_a, C_h has the entries ⟨g_a, P^h g_b⟩ and is symmetric. The block matrix with rows (Cov(E[z | s]), C_1) and (C_1, C_2) is the Gram matrix of the functions g_a and Pg_a, so it is positive semidefinite, and the claim is its generalized Schur complement.

## Scope and status

| Result | Scope | Status | Posted |
|---|---|---|---|
| Theorem 1 | Stationary reversible hidden Markov state, frames independent given the states, any encoder with finite variance; exact covariances | Proved above, not in Lean; checked numerically | 2026-12-30 |
| Theorem 2 | As Theorem 1, with a positive transition operator and H nonsingular | Proved above, not in Lean; checked numerically | 2026-12-30 |
| Theorem 3 | As Theorem 1, vector latents, lags 1 and 2 | Proved above, not in Lean; checked numerically | 2026-12-30 |

**Relation to other work.** Theorems 1 to 3 are, to our knowledge, new. The bound by one lag is Proposition 2 of [2]. For a single autoregressive signal with white error, ρ_1²/ρ_2 is the classical reliability estimate from three waves of a survey [3], there as an equality; we know [3] through summaries and the implementation [4], not from its original text. The literature on survey reliability is large, and an older version of Theorem 1 there is possible. That the lag covariances of a reversible chain are moments of a measure is standard and is used in [5] to estimate variances for Markov chain Monte Carlo.

## Simulations

`sim/check.py` (NumPy, one core, a few seconds), with asserts: Theorem 1 for k = 1, 2, 3 and the bound by one lag on 500 random reversible chains with random noisy frames and random encoders, in exact finite sums; Theorem 2 for k = 1, 2, 3 through the nodes, weights and moments of the quadrature in the proof; Theorem 3 on random chains; and the chain on three states. The example with actions and a nonlinear encoder of two signals at three noise levels are simulated and printed, without asserts.

## References

1. M. Ren, Y. Wang, C. Hoang, Y. Kuang, Y. LeCun. The content-geometry tradeoff in world models: when JEPA learns latent maps. arXiv:2611.35007, 2026.
2. A. S. Rosenberg. Reliable panel regression: a default workflow for slow-moving, mismeasured variables. arXiv:2606.14009, 2026.
3. D. R. Heise. Separating reliability and stability in test-retest correlation. American Sociological Review 34, 1969.
4. panelr: regression models and utilities for repeated measures and panel data, R package, function `heise`.
5. S. Berg, H. Song. Efficient shape-constrained inference for the autocovariance sequence from a reversible Markov chain. arXiv:2207.12705, 2023.

## Use of AI

Claude Opus 5.6 (Anthropic) was used throughout this research: to explore approaches, to develop and check the derivations, to write the simulation script, and to draft the text.
