# Dense associative memories with exponentially many patterns: capacity and basins of attraction

29 December 2026. Status: written proofs, with numerical checks.

## Question

A dense associative memory stores P = e^{αN} patterns ξ^1, ..., ξ^P in R^N in the energy

E(x) = |x|²/2 - (1/λ) ln Σ_μ e^{λ x·ξ^μ}.

Gradient descent with step size 1 is the map x → Σ_μ softmax(λ x·ξ)_μ ξ^μ, the attention update of [2]. In [1] exact thresholds are derived for the retrieval of a typical pattern, and two points are left open:

1. **Capacity.** Let α_c(λ) be the largest α for which *all* patterns are retrieved. A union bound gives α_c^lb(λ) ≤ α_c(λ). For patterns uniform on the sphere the two agree. For Gaussian patterns "it remains an open question whether we have α_c^lb = α_c or not" (Appendix F of [1]).
2. **Basins.** A random start with norm ρ√N and angle θ to a pattern reaches it in one step if θ < θ_c(α, ρ, λ). For Gaussian patterns cos θ_c = α/(λρ) + λρ/2 if λρ < √(2α), and √(2α) otherwise; a value above 1 means that no angle works. In [1] θ_c is conjectured to be the size of the basin of attraction (Section IV).

## Results

**1. Capacity for Gaussian patterns: the lower bound is the capacity.** For every fixed λ in (0, ∞], α_c(λ) = α_c^lb(λ). With probability tending to 1 as N → ∞:

- for α < α_c(λ), each pattern has exactly one fixed point nearby, at distance at most e^{-cN} for some c > 0, and gradient descent (every step size in (0, 1]) and gradient flow converge to it;
- for α > α_c(λ), some pattern has no fixed point nearby, and its trajectory leaves the neighbourhood and does not end in it.

"Nearby" means within ε√N for any small enough ε, which may depend on α and λ.

**2. Closed form.** With the principal Lambert function W and λ_c = 0.70091...,

- α_c(λ) = ln(2)/4 for λ ≥ λ_c (this value of α_c^lb is from [1]),
- α_c(λ) = -λ(2-λ)/(2(1-λ)²) · W(-(1-λ)²/e) for λ < λ_c.

This is always smaller than the threshold for a typical pattern, which is λ(1-λ/2) for λ < 1 and 1/2 for λ ≥ 1.

**3. How retrieval fails.** For λ ≥ λ_c and α just above α_c, some pattern b of squared norm about N/2 has a large overlap with a longer pattern of squared norm about 3N/2, and the descent from b ends at that pattern. For λ < λ_c and α just above α_c, many short patterns have a signal below the typical noise of all others.

**4. Finite N at λ = ∞.** For P = √c (πN)^{1/4} 2^{N/4}, the probability that all patterns are retrieved tends to e^{-c}. An explicit error bound is in the proofs.

**5. Basins: a condition on the norm of the start.** Take step size 1, 0 < cos θ < 1 and α below the threshold for a typical pattern, and exclude finitely or countably many boundary values listed in the proofs.

- *Gaussian patterns, λ < 1:* θ_c is the size of the basin for every ρ.
- *Gaussian patterns, λ = 1:* as for λ < 1, but for ρ < √(2α) non-retrieval is proved for exponentially many steps only.
- *Gaussian patterns, λ > 1:* for every ρ the pattern is reached if cos θ > √(2α), and not if cos θ < √(2α). So θ_c is the size of the basin for ρ > √(2α)/λ, and the basin is larger for ρ < √(2α)/λ.
- *Spherical patterns:* θ_c is tight for all ρ if λ ≤ 1 and for ρ ≥ √(1-1/λ) if λ > 1. For λ > 1 and smaller ρ the basin can be larger; the exact condition is in the proofs. For λ > 1 non-retrieval is proved for exponentially many steps. For every λ, at angles beyond the nearest other pattern, it is proved for almost every angle.

At ρ = 1, the case plotted and simulated in [1] (spherical patterns, simulations with step size 1/2), this confirms the conjecture for step size 1, with non-retrieval for the numbers of steps and the angles stated above. For λ > 1 and small ρ, a condition on ρ has to be added.

*Example.* For Gaussian patterns with α = 0.1, λ = 1.5, ρ = 0.05 and cos θ = 0.75, no start wins in one step, and the pattern is reached after a few.

**6. The enlarged basin does not come from the step size.** The positive statements of result 5 hold for every step size in (0, 1] and for gradient flow.

## Idea

*Capacity.* For λ ≥ λ_c and α just above α_c, a failure comes from a short pattern b and a second pattern with b·ν > |b|². Given all norms, the angles between the pairs are pairwise independent, so the number of such pairs has a small variance and is positive as soon as its mean is large. Convexity of the log-sum then shows that a pattern below the noise has no fixed point nearby.

*Basins.* If the first step fails and the noise is spread over exponentially many patterns, the noise part of the update points along the start x itself, up to an exponentially small error. The state keeps its direction and only its norm changes, by the factor λ for Gaussian patterns. For λ > 1 a small norm grows, the threshold for the angle falls, and a later step can succeed.

## Related work

In [3] the threshold for a typical pattern is computed for further ensembles, among them binary patterns and patterns from a hidden manifold model. In [4] the retrieval dynamics and the size of the attraction basins are analysed by generating functionals for the model with binary patterns and a power as interaction function. The results here concern the threshold for all patterns at once and the set of starts from which a pattern is reached, for the exponential model and the two ensembles of [1].

## Files

- [proofs/CAPACITY.md](proofs/CAPACITY.md): results 1 to 4
- [proofs/BASINS.md](proofs/BASINS.md): results 5 and 6
- `sim/capacity.py`: closed form against direct minimization of the rate, the finite N formula against simulation, descent from a planted pair
- `sim/basins.py`: formulas and trajectories at N = 100 with 22026 patterns

## Scope

The proofs are written proofs; nothing on this page is formalized in Lean. All statements are asymptotic for fixed λ, α and ρ, except the explicit bound behind result 4. The value α = α_c(λ) is open for finite λ. For small λ it is shown that the trajectory of a failing pattern leaves, not where it ends. Starts in result 5 are random with given norm and angle; adverse starts are not covered. For step sizes below 1 and for gradient flow, non-retrieval is proved only in part. The proofs use the convergence of the largest weights in the random energy model [5] and, for result 4, a Poisson approximation theorem [6].

## Importance

To our knowledge, results 1 and 5 answer the two points of [1] for Gaussian patterns, the second one for step size 1, within the limits named above.

## Use of AI

Claude Opus 5.6 was used to find and write the proofs and scripts.

## References

1. C. Lucibello, M. Mézard. The Exponential Capacity of Dense Associative Memories. Physical Review Letters 132, 2024. arXiv:2304.14964
2. H. Ramsauer et al. Hopfield Networks is All You Need. ICLR 2021. arXiv:2008.02217
3. B. Achilli, L. Ambrogioni, C. Lucibello, M. Mézard, E. Ventura. The Capacity of Modern Hopfield Networks under the Data Manifold Hypothesis. 2025. arXiv:2503.09518
4. K. Mimura, J. Takeuchi, Y. Sumikawa, Y. Kabashima, A. C. C. Coolen. Dynamical Properties of Dense Associative Memory. 2025. arXiv:2506.00851
5. A. Bovier. Statistical Mechanics of Disordered Systems: A Mathematical Perspective. Cambridge University Press, 2006
6. R. Arratia, L. Goldstein, L. Gordon. Two moments suffice for Poisson approximations: the Chen-Stein method. Annals of Probability 17, 1989
