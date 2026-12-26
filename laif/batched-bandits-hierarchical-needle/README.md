# Gap-dependent regret of stochastic bandits with a batch structure fixed in advance: lower bounds with exponent 2 − 2^(−L)(1 + θ) in α, and α² up to a power of log α, on a family of batch structures

_25 December 2026_

Limits: in Theorem 1 and Corollary 1 the bounds are for α of the form m^q with m ≥ m₀, and the constants q, m₀, c and C₀ depend on the number L of hidden levels and on θ ∈ (0, 1/2]. Theorem 2, Theorem 2′ and Corollary 2 let L grow with α; Corollary 2 gives, for each large real α, one batch structure of hardness in [α/2, α] and a family of instances on which every randomized algorithm has regret at least c α² Σ (log₂ ln α)^(−3) on some instance, which is the upper bound of [645] divided by (log α)(log log α)^(O(1)). All bounds are for a family of batch structures, with N and T polynomial in α for fixed L and at most α^(O(log log α)) in Corollary 2 (so log(NT) = O(log α · log log α)); the bounds are not minimax statements over all batch structures or all instances.

Here [645] is arXiv:2611.17500. In stochastic N-armed bandits with a batch structure b₁, …, b_B fixed in advance, the learner commits, inside each batch, to a (possibly randomized) allocation of the pulls to arms that depends only on the feedback of earlier batches, and sees the feedback only at the end of the batch; Δᵢ is the gap of arm i, T the total number of pulls, and the regret is measured against the best arm. Let α = max_j b_j / t_{j−1} with t_j = b₁ + … + b_j and t₀ = 1 (we call α the hardness of the batch structure), and Σ = Σ_{i: Δᵢ > 0} 1/Δᵢ. For this model [645] gives the gap-dependent regret upper bound O(min{T, α² log(NT) Σ}) and the lower bounds Ω(α Σ) (if t_{j*−1} ≥ CN for a batch j* of maximal ratio) and, for a hard instance with α = Θ(N), Ω(α^(3/2) Σ), and states the gap between the exponents 3/2 and 2 as an open question. This folder gives hard families with L hidden levels and a prelude of thin batches, with lower bounds of exponent 2 − 2^(−L)(1 + θ).

## Results

| Hidden levels L | Exponent e of the lower bound Ω(α^e Σ) | Reference |
|---|---|---|
| 2 | 7/4 − θ/4 | this folder |
| 3 | 15/8 − θ/8 | this folder |
| 4 | 31/16 − θ/16 | this folder |
| general L ≥ 2 | 2 − 2^(−L)(1 + θ) | this folder |

Previous best bound: Ω(α^(3/2) Σ) [645], on a hard instance with α = Θ(N) (the families here have N polynomial in α, not α = Θ(N)); the upper bound O(α² log(NT) Σ) of [645] has exponent 2.

**Theorem 1.** For every integer L ≥ 2 and every rational θ ∈ (0, 1/2] there are an integer q and constants m₀, c and C₀ (all depending on L and θ only) such that for every integer m ≥ m₀ the following holds with α = m^q. There is a batch structure with hardness exactly α, with N = α^σ ≤ α^L and T ≤ 2α^(2L+1) (so log(NT) = O(log α)), and a probability distribution over Bernoulli instances, supported on instances with Σ ≤ C₀ m^(qσ), where σ = L − 1 + 2^(−L) − θ (1 − 2^(−L)), such that every randomized algorithm has expected regret at least c m^(q (L + 1 − θ)) on the random instance (c is the constant of the regret bound). Consequently, for every randomized algorithm there is an instance in the support whose regret is at least c′ α^e Σ, with e = 2 − 2^(−L)(1 + θ) and c′ depending on L and θ only.

**Corollary 1.** For every η > 0 take an integer L ≥ 2 with (3/2)·2^(−L) ≤ η and θ = 1/2. Then there are q and constants m₀, c′ > 0 depending on η only such that for every m ≥ m₀ and α = m^q, for every randomized algorithm some instance of the family has regret at least c′ α^(2−η) Σ. For every algorithm some instance of the family therefore has regret at least c′ α^(2−η) Σ, while the upper bound of [645] is O(α² log(NT) Σ) with log(NT) = O(log α); the exponents differ by at most η and the remaining factor is O(log α). This is a statement about the family, not about the minimax regret over all instances. For each L the exponents 2 − 2^(−L)(1 + θ) with θ ∈ (0, 1/2] approach 2 − 2^(−L) (7/4, 15/8, …) as θ → 0.

Example (L = 2, θ = 1/16, q = 64, α = m^64): batches m^64, m^73, m^137, m^201, m^265; n₀ = m^77 arms with reward 0, n₁ = m^47 arms with mean 1/2 − κ₁ (here n_l = |K_l|), κ₁ = γ m^(−30), and a pair with means 1/2 ± γ′ m^(−77) (γ, γ′ > 0 constants depending on L only); Σ = Θ(m^77), regret at least c m^188 (c depending on L only), exponent 111/64.

**Theorem 2 (L growing with α).** There are absolute constants c₁, C₂ > 0 such that for every integer L ≥ 4 and every integer m ≥ 3, with q = 2^(L+1), θ = 1/2 and α = m^q: there is a batch structure with hardness exactly α, with N ≤ α^L and T ≤ 2α^(2L), and a probability distribution over Bernoulli instances, supported on instances with Σ ≤ C₂ L^(5/2) m^(qσ), where σ = L − 3/2 + (3/2)2^(−L), such that every randomized algorithm has expected regret at least c₁ L^(−1/2) m^(q(L+1/2)) on the random instance. Hence for every randomized algorithm there is an instance in the support with regret at least c₁′ L^(−3) α^(2 − (3/2)2^(−L)) Σ.

**Theorem 2′ (real base).** The statement of Theorem 2 holds for every real m ≥ 3 when the batch lengths and the arm counts are rounded down to integers; the hardness is then in [m^q − 1, m^q(1 + 2η_L)] with η_L = 2/⌊3^(q−3)⌋ ≤ 10^(−13).

**Corollary 2.** There is an absolute constant α₀ such that for every real α ≥ α₀ there is a batch structure with hardness in [α/2, α], with N ≤ α^L and T ≤ 2α^(2L) for some L ≤ log₂ ln α, such that every randomized algorithm has regret at least c α² Σ (log₂ ln α)^(−3) on some instance of the family (c > 0 absolute). Against the upper bound O(α² log(NT) Σ) of [645], with log(NT) = O(log α · log log α), the two bounds on this family differ by a factor of order (log α)(log log α)^(O(1)). In particular the exponent 2 of α in [645] cannot be lowered to 2 − c for any c > 0 in a bound that depends on N and T only through polylog(N, T). This is a statement about the family, not about the minimax regret over all instances; the constant α₀ is very large.

## The instance family

Arms are labelled by a uniformly random chain of nested subsets K₀ ⊃ K₁ ⊃ … ⊃ K_L, with K_L an ordered pair, and a uniform sign. The arms outside K₁ have reward 0; the arms of K_l ∖ K_{l+1} (1 ≤ l ≤ L − 1) have Bernoulli(1/2 − κ_l) rewards with gaps κ_l of decreasing size (κ_l = γ_l m^(−qδ_l) with δ_l = l − 1 + 2^(−l) − θ(1 − 2^(−l)), δ_L = σ, and γ_l a constant depending on L); the pair has means 1/2 ± c m^(−qσ). The batch lengths grow by the factor α from batch to batch, so that after each batch one more level is only borderline separated from the deeper ones and the pair itself is resolved only by the last batch. A prelude of batches shorter than the number of arms raises the batch scale before the first batch that covers all arms; since each prelude batch is at most α times the previous one, the hardness stays α, and since the prelude pulls only a fraction m^(−qθ) of the arms, the pair is not found in it, also not by strategies that re-pull promising arms.

## Proof

See [proof.md](proof.md). The key points: untouched arms are exchangeable given any history; the allocation of every batch puts at most a bounded multiple of its per-level average on the pair, except on an event of small probability, by a swap argument between an arm of the pair and an arm of one level, in which only two likelihood factors change; arms pulled much more than the scale of their batch are few, by a union bound over the batches; and the last batch is analysed with the Bretagnolle-Huber inequality on the history stopped before the pair has received more than a constant multiple of the borderline number of pulls.

## Status and checks

Proof.paper: complete written proof for every integer L ≥ 2 and every rational θ ∈ (0, 1/2] (Theorem 1 and Corollary 1), and for L growing with α as in Theorem 2, Theorem 2′ and Corollary 2 (Section 9 of the proof). No part is formalized in Lean. The constants are not optimized and m₀ is large.
