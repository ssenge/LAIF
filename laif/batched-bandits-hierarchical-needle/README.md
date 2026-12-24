# Gap-dependent regret of stochastic bandits with a batch structure fixed in advance: a lower bound with two hidden levels

_24 December 2026_

Limits: two hidden levels only, large m₀, constants not optimized.

In stochastic N-armed bandits with a batch structure b₁, …, b_B fixed in advance, the learner uses one distribution over arms inside each batch and sees the feedback only at the end of the batch. Let α = max_j b_j / t_{j−1} with t_j = b₁ + … + b_j and t₀ = 1, and Σ = Σ_{i: Δᵢ > 0} 1/Δᵢ. For this model [645] gives the gap-dependent regret upper bound O(min{T, α² log(NT) Σ}) and the lower bounds Ω(α Σ) and, for a hard instance with α = Θ(N), Ω(α^(3/2) Σ), and states the gap between the exponents 3/2 and 2 as an open question. This folder gives a hard family with two hidden levels and the lower bound Ω(α^(5/3) Σ / √(ln α)).

## Results

| Quantity | Previous best bound | This folder |
|---|---|---|
| Worst-case expected regret of any algorithm for a given fixed batch structure of hardness α, in terms of Σ = Σ 1/Δᵢ | Ω(α^(3/2) Σ) [645]; upper bound O(α² log(NT) Σ) [645] | **Ω(α^(5/3) Σ / √(ln α))**, on a family of N = α + α^(2/3) + 2 arms and four batches |

## The instance family

Let m be a large integer, α = m³, N = m³ + m² + 2, ε = 1/4, κ = ε / (m √(ln m)) and δ = c₂ m⁻³ for a small absolute constant c₂. The batch lengths are (m², m⁵, m⁸, m¹¹); then α = max_j b_j / t_{j−1} = m³. Arms are labelled by a uniformly random partition into a haystack H of m³ arms with deterministic reward 0, a set M of m² arms with Bernoulli(1/2 − κ) rewards, and an ordered pair (u, v) with Bernoulli(1/2 + Sδ) and Bernoulli(1/2 − Sδ) rewards, with a uniform sign S. Every instance has Σ ≤ C₀ m³ √(ln m).

**Theorem.** There are absolute constants m₀, c and C₀ such that for every m ≥ m₀ every algorithm with this batch structure has expected regret at least c m⁸ on this random instance. Hence for every algorithm some instance of the family has regret at least c′ α^(5/3) Σ / √(ln α).

The reason for the exponent 5/3: after the second batch the arms of M are only borderline separated from the pair, and after the third batch the pair itself is only borderline resolved. The last batch has length m¹¹ = α t₃, so a wrong guess of the sign costs b₄ δ = c₂ m⁸, while Σ = Θ(m³ √(ln m)).

## Proof

See [proof.md](proof.md). It follows the one-level argument of [645] (the case without the set M gives its lower bound Ω(α^(3/2) Σ), see the last section of the proof) with two additional steps: the allocation of batch 3 is controlled through a likelihood-ratio comparison with the measure in which all arms of M ∪ {u, v} look alike (this is where κ has the factor 1/√(ln m)), and heavily sampled arms of batch 2 are excluded by a separate event.

## Status and checks

Proof.paper: complete written proof for two hidden levels. No part is formalized in Lean. The constants are not optimized, and m₀ is large.
