# Batch complexity of fixed-confidence pure exploration: larger phase growth

_24 December 2026_

In fixed-confidence pure exploration (best arm identification, Top-k, thresholding bandits), an algorithm may change its sampling only at the start of a batch, and the goal is to use few batches and few samples. The algorithm Phased Explore then Track of [644] uses phases of doubling complexity T_r = 2^r T0 and reaches the batch count log₂(T*(μ)/T0) + O(1), which does not depend on the confidence δ, while its sample complexity stays within a constant factor of T*(μ) ln(1/δ) plus lower-order terms. The lower bound of [644] (Theorem 2.3) has ln ln(1/δ) in the denominator. This folder shows that phases growing by a factor ρ up to about ln(1/δ) / (K ln(K T* ln(1/δ))) keep the sample complexity at O(T*(μ) ln(1/δ)) and bring the batch count down to ln(T*/T0) / ln ρ + O(1).

## Results

| Quantity | Previous best bound | This folder |
|---|---|---|
| Expected number of batches of a δ-correct algorithm with sample complexity O(T*(μ) ln(1/δ)), best arm identification, Top-k and thresholding bandits, Gaussian rewards | log₂(T*(μ)/T0) + O(1) [644], no dependence on δ; lower bound ln(T*/Tmin) / (2 ln ln(T*/Tmin) + ln C_δ) with C_δ of order ln(1/δ) [644] | **ln(T*/T0) / ln ρ + 2 ln 18 / ln ρ + 4.4** with ρ ≈ ln(1/δ) / (16 K ln(144 K ln²(1/δ) Tmax)), at sample complexity O(T* ln(1/δ)); in the regime ln(T*/Tmin) ≥ c ln ln(1/δ) both bounds are of order ln(T*/Tmin) / ln ln(1/δ) |
| Sample complexity of the algorithm with growth factor ρ | O(T* ln(1/δ) + K T* ln T*) for the doubling algorithm [644] | 80 T* ln(1/δ) + O(ρ K T* ln(K ρ² T*)): the leading term has no factor ρ |

Scope: Gaussian rewards, σ = 1, problems that satisfy Assumption 3.8 of [644] with b(μ) = 1/√(8 T*(μ)) (best arm identification, Top-k, thresholding), T0 ≤ T*(μ), ρ ≥ 2. The match with the lower bound is up to constants in the regime ln(T*/Tmin) ≥ c ln ln(1/δ) and ln(1/δ) ≥ c K ln(K Tmax ln(1/δ)); for fixed T*, Tmin and δ → 0 the lower bound tends to 0 and the statement is an additive constant.

## The algorithm

The algorithm is that of [644] with phase complexities T_r = ρ^r T0, n_r = 16 T_r ln(8 K ρ T_r) samples per arm in the uniform part, confidence ball of radius 2 ε_r, and the second batch of size γ_r T(B_r) per arm exactly as there. The ball radius 2 ε_r (instead of ε_r) makes the empirical means after the second batch lie in the ball; it changes only constants. For ρ = 2 the algorithm is that of [644] up to these constants.

## Proof

See [proof.md](proof.md). The three points that differ from the doubling case are the counting identity for the phases with T_r ≥ T* (which gives log_ρ instead of log₂), the choice p_r = T_{r+1}^(−2), and a bound on the sample complexity that uses the actual size of the second batch, γ_r T(B_r) with T(B_r) ≤ 18 T*, instead of γ_r T_r with T_r up to 18 ρ T*.

## Simulation

[sim/pet_sim.py](sim/pet_sim.py) runs a simplified two-arm version (Gaussian, σ = 1, constants of [644], threshold L + 3 ln(1 + ln t) in place of the exact threshold, seed 1; output in [sim/pet_sim_1.txt](sim/pet_sim_1.txt)). For Δ = 0.005 (T* = 3.2 · 10⁵) and ln(1/δ) = 10⁶ the mean number of batches is 22.0, 12.0, 7.0, 6.0 and 4.0 for ρ = 2, 4, 16, 64 and 1233, with the ratio E[τ] / (T* ln(1/δ)) between 1.1 and 1.6 throughout and no wrong answer in 30 runs per setting. These runs are an illustration, not part of the proof.

## Status and checks

Proof.paper: complete written proof of the batch and sample bounds for the algorithm above (proof.md). No part is formalized in Lean. The exact threshold β(t, δ) of [644] is used through its properties (monotone in t, the bound of Lemma B.6 of [644]); the proof does not recompute it.
