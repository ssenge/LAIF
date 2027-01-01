# Incremental gradient descent with few epochs: the exact order for strongly convex components

1 January 2027. Status: written proofs, with a numerical check.

## Question

Incremental gradient descent minimizes the average F of n functions. In each epoch it goes through them in a fixed order and takes one gradient step of size η for each. Let all components be μ-strongly convex and L-smooth, κ = L/μ, and let their gradients at the minimizer x* of F have norm at most G. How small can F - F* be made after K epochs with the best constant step size, if K is smaller than κ?

In [1] the lower bound (LG²/μ²)·min(1, κ²/K⁴) is proved for K ≤ κ/(16π), and an upper bound of order L²G²/(μ³K²), up to logarithms, is taken from [2]. The two agree only for K of order √κ.

## Results

Let D be the distance of the start from x*.

1. **Upper bound.** Let √κ ≤ K ≤ κ, Λ = max(1, ln((1 + μD/G)·K²/κ)) and nK ≥ κΛ. With the step size η = Λ/(μnK), for every fixed order, every dimension and every start, the last iterate satisfies

   F - F* ≤ (4Λ⁴ + 1) · (LG²/μ²) · κ²/K⁴.

   So the lower bound of [1] is the exact worst-case order up to logarithms, for starts that are allowed to lie at distance √κ·G/μ or more, and the previous upper bound improves by the factor K²/κ up to logarithms.
2. **Orders that change between epochs.** For even K and nK ≥ κΛ' with Λ' = max(1, 2·ln((μD/G)²·K²/κ)), and with the step size Λ'/(μnK), the same order holds, up to logarithms, for the average of F - F* over the starting points of the epochs in the second half, and so for the best of them and for their mean.
3. **The logarithm for distant starts.** If μD/G ≥ max(κ, e⁴), the fourth power of the logarithm is necessary: with Λ₀ = ln(μD/G)/4, κ ≥ 4, n ≥ 79 and Λ₀√κ ≤ K ≤ κ there are components and a start at distance √2·D for which every constant step size leaves at least 5·10⁻⁷·Λ₀⁴·(LG²/μ²)·κ²/K⁴.

Together with known bounds this gives the worst-case error for a fixed order of the components and the best constant step size, over all such components and all starts at distance at most D. Here K ≥ 2, κ ≥ 2, μD/G is at least a constant times √κ, and nK ≥ κ·max(1, ln((1 + μD/G)·max(1, K²/κ))). Logarithms of κ, K and μD/G are left out:

| epochs | worst-case F - F* |
|---|---|
| K ≤ √κ | LG²/μ² |
| √κ ≤ K ≤ κ | (LG²/μ²)·κ²/K⁴ |
| K ≥ κ | LG²/(μ²K²) |

## Idea

With a constant step size the iterates approach a periodic orbit. The previous proof bounds the distance of this orbit from x* and multiplies its square by L/2. This loses a factor, since the distant part of the orbit lies in directions in which F is flat. Here a term is kept that is dropped in the previous proof: the Bregman divergences of the components. Their average over one period is at most L(nη)²G²/2. At a common point this average would be F - F*; on the orbit each component is evaluated at a different point. These points are close to each other, compared with their possible distance from x*. No products of matrices appear.

## Scope

- The step size in result 1 needs nK ≥ κΛ, as in [1]. Without such a condition no constant step size forgets a distant start.
- Results are for the function value. The squared distance from x* is not improved.
- For the last iterate with orders that change between epochs the previous bound is not improved for √κ < K < κ.
- For starts near x* the power of the logarithm is open.
- The script checks the lemmas and the bound of result 2 on families with quadratic and piecewise quadratic components. Nothing on this page is formalized in Lean.

For random reshuffling with a constant step size, the square of a logarithm in the error of the last iterate is shown to be necessary in [3], for starts at a given distance and sufficiently many epochs. Result 3 concerns a fixed order and Λ₀√κ ≤ K ≤ κ, with the fourth power.

For varying step sizes see [incremental-gradient-varying-steps](../incremental-gradient-varying-steps).

To our knowledge results 1 to 3 are new.

## Use of AI

Claude Opus 5.6 was used to find and write the proofs and scripts.

## Files

- [proofs/PROOFS.md](proofs/PROOFS.md): all statements with proofs
- [sim/check.py](sim/check.py): numerical checks

## References

1. Y. Kim, J. Cha, C. Yun. Incremental Gradient Descent with Small Epoch Counts is Surprisingly Slow on Ill-Conditioned Problems. ICML 2025. arXiv:2506.04126
2. K. Mishchenko, A. Khaled, P. Richtárik. Random Reshuffling: Simple Analysis with Vast Improvements. NeurIPS 2020. arXiv:2006.05988
3. Y. Shmalo. The logarithmic factor in the tuned constant-step rate of random reshuffling. 2026. doi:10.5281/zenodo.24143483
