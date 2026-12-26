# Bandits with switching costs: the factor K in the stochastically constrained lower bound

_26 December 2026_

Limits: all gaps are equal (Δ) in the Theorem, one gap a and the rest b in Theorem 2; the agreement with the upper bound is up to a factor of order log⁴ T, for λ = 1, and the range of Δ in which it holds is nonempty if and only if T ≥ 2.16·10⁸ (log₂ T)⁶/√K and T ≥ 216 K (log₂ T)^(3/2). Unequal gaps: Theorem 2 (one gap a, all others b) and Theorem 3 (every profile, with logarithmic factors).

In K-armed bandits over T rounds with a switching cost λ per change of arm (λ = 1 below unless stated), [653] gives best-of-both-worlds regret O(min{(λ log T/Δ_min + log T) · Σ_i 1/Δ_i, (λK)^(1/3) T^(2/3)}) in the stochastically constrained adversarial regime (every suboptimal arm i has expected loss exceeding that of the best arm i* by Δ_i in every round; Δ_min = min Δ_i, and the sum runs over the suboptimal arms), and a lower bound of order min{1/Δ², K^(1/3) T^(2/3)} for algorithms with an O(K^(1/3) T^(2/3)) worst-case guarantee, which has no factor K. For equal gaps the upper bound is of order λ K log T/Δ², and [653] asks (Open Question 2 there) whether the term λK log T/Δ² can be improved to o(λK log T/Δ²).

## Result

| Quantity | Value |
|---|---|
| Previous best bound | Ω~(min{1/Δ², K^(1/3) T^(2/3)}) [653], for algorithms with an O(K^(1/3) T^(2/3)) worst-case guarantee (the bound here is larger when K exceeds about (log₂ T)³) |
| This folder | Ω(min{λK/(Δ² log³ T), ΔT}) for every algorithm, on a stochastically constrained sequence with all gaps Δ |

**Theorem.** Let K ≥ 2, T ≥ max{K, 6}, 0 < ε ≤ 1/6, λ ≥ 0 and C = ⌊K/(2916 ε² (log₂ T)³)⌋ ≥ 1. For every randomized player there is a deterministic loss sequence with L_t(i) − L_t(i*) = ε for all t and all suboptimal arms i, on which the expected loss regret plus λ times the number of switches is at least (1/12) min{λC, εT} − (2λ + ε).

Consequence. For λ = 1 and Δ = ε, every algorithm has regret plus switching cost Ω(min{K/(Δ² log³ T), ΔT}) on some such sequence. Against the upper bound O(min{K log T/Δ² + K log T/Δ, K^(1/3) T^(2/3)}) of [653] for equal gaps, the two bounds agree up to a factor of order log⁴ T when (K/T)^(1/3) √(log₂ T) ≤ Δ ≤ min{1/6, √K/(600 (log₂ T)^(3/2))}: the factor K in the term λK log T/Δ² is needed, up to logarithmic factors. Only a polylogarithmic saving in that term remains possible; the exact form of Open Question 2 of [653] is not decided.

**Theorem 2 (one near-optimal arm).** Let K ≥ 4, T ≥ max{K, 6}, L = log₂ T, 0 < a ≤ b ≤ 1/6 and C = ⌊(K − 1)/(2916 b² L³)⌋ ≥ 1. For every randomized player there is a deterministic loss sequence with one suboptimal arm of gap a and K − 2 suboptimal arms of gap b, on which the expected loss regret plus λ times the number of switches is at least (1/4) min{aT, λC} − (2λ + b). The factor K/b² is thus necessary for every player even when one arm is near-optimal; the case of players with the adversarial guarantee of [653] (their Open Question 1) is not decided here.

**Theorem 3 (every gap profile).** Let T ≥ max{K, 6}, L = log₂ T, gaps Δ_1, …, Δ_(K−1) ∈ (0, 1/6] (any multiset), D = min Δ_i, Δ_max = max Δ_i, H = Σ_i 1/Δ_i². For every randomized player there is a deterministic sequence with a unique best arm and gaps exactly (Δ_i) in every round, on which E[loss regret + λ · switches] ≥ (1/9) min{DT, λH/(233280 L³ (1 + ⌈½ log₂(K − 1)⌉))} − (2λ + Δ_max). It is informative when DT > 18λ + 9Δ_max and H exceeds about 4.2·10⁶ L³ (1 + ⌈½ log₂(K − 1)⌉), that is for many arms or small gaps. The proof (Section 7 of [proof.md](proof.md)) uses a family in which the best arm is hidden among k + 1 arms and its gap is passed down a binary-tree path, so that every hypothesis has the exact profile while the squared shift of each arm, averaged over the hidden arm, is at most 20g²/k. The statement for players with the adversarial guarantee of [653] (Open Question 1 there) is not decided here.

The loss sequence is the multi-scale random walk of [654] (a common random drift W_t added to all arms) with the best arm hidden by a shift of ε. The proof caps the number of switches of the player at C; a capped player cannot tell which arm is better, by the total variation bound of [654], and the capped and the original player coincide unless the original one pays λC for its switches.

## Proof

See [proof.md](proof.md).

## Status and checks

Proof.paper: complete written proof, resting on Lemmas 2 to 5 and Corollary 1 of [654] (not reproved here). No part is formalized in Lean. The constants are not optimized.
