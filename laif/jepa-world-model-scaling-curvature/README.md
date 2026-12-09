# Curvature of compute scaling laws for latent world models: sums of power laws against a loss ceiling

2026-12-09

The compute-optimal rollout error of the RoboJEPA latent world models [1] follows a second-order power law,
L(C) = E + A C^(α − γ ln C) with γ > 0, which extrapolates from models of 22M to 2B parameters to 4B and 8B
parameters better than the standard power law E + A C^(−α). In log-log coordinates the reducible error L − E then
falls ever more steeply as compute grows. This folder proves that no sum of power laws can bend this way, shows
that the rollout error of a predictor that shrinks a persistent mode bends exactly this way, and checks both in a
linear-Gaussian latent world, where SGD-trained predictors of width 1 to 48 reproduce the ranking of [1] and a
four-parameter ceiling law with the same number of parameters extrapolates better still. This hints that the
curvature in [1] may come from a loss ceiling, the error of the untrained predictor, rather than from returns that
keep accelerating with compute.

## Results

Write s = ln C and F(s) = L − E for the reducible error.

**Proposition 1 (sums of power laws are log-convex).** If F(s) = Σᵢ cᵢ e^(−aᵢ s) with cᵢ ≥ 0, then
F F'' ≥ F'², so ln F is convex in s: the log-log slope of F never steepens with compute. Hence a fitted
second-order law with γ > 0 cannot come from additive power-law terms, such as approximation and estimation
terms or a sum of per-step errors that each follow a power law. Proof: with weights wᵢ = cᵢ e^(−aᵢ s), the
inequality is the Cauchy-Schwarz inequality (Σ aᵢ wᵢ)² ≤ (Σ wᵢ)(Σ aᵢ² wᵢ).

**Proposition 2 (a shrunk mode bends the other way).** Let a latent mode with persistence ρ be predicted by
ρ(1 − y), a shrinkage y ∈ (0, 1). Its t-step rollout error is ρᵗ g(y) with g(y) = 1 − (1 − y)ᵗ, and with
w = 1 − y the elasticity of g is

    d ln g / d ln y = t wᵗ⁻¹ / Σ_{j<t} wʲ,

which is strictly decreasing in y for t ≥ 2, from 1 as y → 0 to 0 as y → 1. If the shrinkage falls as a power of
compute, y ∝ C^(−a), the squared rollout error has log-log slope −2a·(t wᵗ⁻¹ / Σ_{j<t} wʲ), which goes from 0
(saturated at the error of the untrained predictor) to −2a: the curve is concave in log-log coordinates, the sign of
γ > 0. For an overshooting predictor ρ(1 + y) the elasticity of (1 + y)ᵗ − 1 is t vᵗ⁻¹ / Σ_{j<t} vʲ with
v = 1 + y, strictly increasing in y, so the slope flattens instead. For long horizons, t → ∞ with x = t y fixed,
g tends to 1 − e^(−x), and the squared error to the ceiling shape (1 − e^(−x))².

**Ceiling laws.** These give the four-parameter laws

    L(C) = E + S φ((C/C₀)^(−a)),   φ(x) = (1 − e^(−x))²  or  φ(x) = x / (1 + x),

with E the irreducible error and E + S the ceiling. The second form is the broken power law of [2] with one break
and a flat first segment.

**The published laws of [1].** Over the compute window of [1] (2·10¹⁹ to 9.5·10²² FLOPs) the fitted second-order
laws have log-log slopes of L − E from −0.14 to −0.53 (DROID holdout) and from −0.11 to −0.47 (RoboCasa). The ceiling
laws reproduce both published curves over the whole window:

| Holdout | Form | Max deviation | E | E + S | a |
|---|---|---|---|---|---|
| DROID | (1 − e^(−x))² | 1.8·10⁻⁴ | 0.216 | 0.337 | 0.24 |
| DROID | x/(1 + x) | 1.4·10⁻⁴ | 0.215 | 0.358 | 0.42 |
| RoboCasa | (1 − e^(−x))² | 2.0·10⁻⁴ | 0.167 | 0.343 | 0.22 |
| RoboCasa | x/(1 + x) | 2.2·10⁻⁴ | 0.167 | 0.371 | 0.40 |

The deviations lie below the held-out extrapolation errors reported in [1] (0.6·10⁻³ and 1.4·10⁻³). The fitted
ceilings E + S, between 0.34 and 0.37 in the ℓ1 units of [1], are the errors these laws assign to an untrained
predictor; they are predictions, since [1] reports no such baseline.

**A linear-Gaussian latent world.** State z ∈ ℝ⁴⁸ with z' = A z + B u + w, eigenvalues of A from 0.97 to 0.3, driving
noise with spectrum i^(−1.2), actions u ∈ ℝ⁴ with standard normal law. The predictor ẑ' = P Q z + V u has width K
(P is 48 × K), starts near zero and is trained by minibatch SGD on the one-step squared error (batch 32, step size 0.02,
iterates averaged over the last tenth of the steps), for K ∈ {1, …, 48} and up to 10⁵ steps, with compute counted as
6 × parameters × samples. The ℓ1 rollout error over horizons 1 to h, under the recorded actions, is computed exactly
from the Gaussian law. On the compute frontier, each law is fitted on all but the last decades and scored by the mean
absolute error on the held-out last 0.6 decades (bias of the fitted E against the true irreducible error in brackets):

| Horizons | E + A C^(−α) | Second-order law | (1 − e^(−x))² | x/(1 + x) |
|---|---|---|---|---|
| 1 to 9 | 1.9·10⁻² (−0.025) | 3.4·10⁻³ (+0.004) | 1.1·10⁻³ (+0.001) | 1.3·10⁻³ (+0.001) |
| 1 to 3 | 2.3·10⁻² (−0.035) | 5.9·10⁻³ (+0.006) | 3.1·10⁻³ (+0.003) | 3.3·10⁻³ (+0.003) |
| 1 | 2.2·10⁻² (−0.036) | 8.3·10⁻³ (+0.009) | 5.2·10⁻³ (+0.005) | 5.0·10⁻³ (+0.005) |

With one decade held out, the ranking is the same. As in [1], the second-order law extrapolates far better than the
standard power law; the ceiling laws, with the same number of parameters, extrapolate better again, and their
estimate of the irreducible error has the smallest bias. The second-order law overestimates the irreducible error
here, the standard power law underestimates it.

## Scope

| Statement | Status |
|---|---|
| Proposition 1 | Lean (`powerSum_logConvex`, with the derivatives `powerSum_hasDerivAt`, `powerSum_deriv_hasDerivAt`) |
| Proposition 2: derivative, elasticity formula, monotonicity in y (shrunk and overshooting mode) | Lean (`shrink_hasDerivAt`, `shrink_elasticity`, `over_hasDerivAt`, `over_elasticity`, `ratio_inv`, `ratio_strictMono`) |
| Long-horizon limit (1 − e^(−x))² | Claim (a standard limit) |
| Fits to the published laws of [1] | numerical, `sim/ceiling_fit.py`; uses the fitted parameters of [1], not its data points |
| Linear world | numerical, `sim/wm_scaling.py`, `sim/fit_forms.py`; one world, two seeds per run, widths up to 48 |

The linear world tests the mechanism, not the networks of [1]; whether the ceiling laws also extrapolate better on
the checkpoints of [1] needs their frontier points. In [1] the broken power law with one break and free first-segment
slope extrapolated less well than the second-order law.

## Lean

`lean/WMScale/Ceiling.lean` (library `WMScale`, Lean 4 with the Mathlib revision in `lean/lake-manifest.json`):

- `powerSum_logConvex`: F'² ≤ F F'' for a sum of power laws with nonnegative coefficients; `powerSum_hasDerivAt` and
  `powerSum_deriv_hasDerivAt` show that the two sums in the statement are the first and second derivatives.
- `shrink_hasDerivAt`, `shrink_elasticity`: g'(y) = t(1 − y)ᵗ⁻¹, and y g'(y)/g(y) = t wᵗ⁻¹ / Σ_{j<t} wʲ for w ∈ (0, 1).
- `over_hasDerivAt`, `over_elasticity`: the same for (1 + y)ᵗ − 1 with v = 1 + y > 1.
- `ratio_inv`, `ratio_strictMono`: Σ_{j<t} wʲ / wᵗ⁻¹ = Σ_{k<t} w⁻ᵏ, and wᵗ⁻¹ / Σ_{j<t} wʲ is strictly increasing in
  w > 0 for t ≥ 2.
- Non-vacuity: `powerSum_logConvex_content` (for F(s) = 1 + e^(−s) at s = 0 the inequality is strict, 1 < 2) and
  `ratio_content` (the ratio is 1/3 at w = 1/2 and 3/7 at w = 3/4, and the elasticity of a shrunk mode at y = 1/2 for
  t = 2 is 2/3).

`lean/axioms.txt` lists the axioms of every theorem: only `propext`, `Classical.choice` and `Quot.sound`.

Not formalized: the long-horizon limit, the fits and the simulations.

## Simulations

- `sim/ceiling_fit.py`: random checks of Proposition 1 and of the elasticity formula and monotonicity of
  Proposition 2, and the fits of the ceiling laws to the published laws of [1] (asserts a maximum deviation below
  2.5·10⁻⁴).
- `sim/wm_scaling.py`: the linear world, SGD training and exact rollout errors; `python wm_scaling.py 100000` writes
  `wm_rows.npy` (about 2 minutes on one core).
- `sim/fit_forms.py`: `python fit_forms.py h` fits the four laws on the frontier of the error over horizons 1 to h
  and asserts the ranking first-order > second-order > ceiling laws for the held-out error.

## References

1. A. Zholus et al. RoboJEPA: Scaling robotic latent world models. arXiv:2610.10515, 2026.
2. E. Caballero, K. Gupta, I. Rish, D. Krueger. Broken neural scaling laws. arXiv:2210.14891, 2022.
