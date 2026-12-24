# Proof of the lower bound with two hidden levels

Notation as in the README. m is a large integer, N = m³ + m² + 2, ε = 1/4, κ = ε / (m √(ln m)), δ = c₂ m⁻³, λ = 4, and C₀ = 3 + 1/ε + 1/(2c₂). The batch structure is b = (m², m⁵, m⁸, m¹¹), so t₁ = m², t₂ = m² + m⁵, t₃ = m² + m⁵ + m⁸.

## 0. Hardness and Σ

b₂/t₁ = m³, b₃/t₂ = m⁸/(m⁵ + m²) < m³, b₄/t₃ < m³ and b₁/t₀ = m² (t₀ = 1), so α = m³.
The best arm has mean 1/2 + δ. A haystack arm has gap 1/2 + δ, so its 1/Δ is below 2; a mid arm has gap κ + δ ≥ κ, so 1/Δ ≤ 1/κ = m √(ln m) / ε; the second arm of the pair has gap 2δ. Hence Σ ≤ 2m³ + m² · m √(ln m) / ε + m³ / (2c₂) ≤ C₀ m³ √(ln m) on every instance of the family.

## 1. Reduction to deterministic algorithms

The within-batch draws are part of the internal randomness w. For fixed w the allocation of batch j (the number of pulls of every arm, with total b_j) is a function of the feedback of the batches before j, and the only remaining randomness are the rewards. By averaging over w it suffices to prove the bound for deterministic algorithms (as in the proof of Theorem 4 of [645]).

## 2. Batch 1

The allocation of batch 1 is fixed. Let Q₁ be the set of arms it pulls (|Q₁| ≤ m²) and U₁ its complement, |U₁| ≥ N − m² ≥ m³. Let G₁ be the event that the pair {U, V} is contained in U₁, and let j = |M ∩ Q₁|.

(1) P(G₁ᶜ) ≤ 2m²/N ≤ 2/m.
(2) E j ≤ m² · m²/N ≤ m, so P(j > m²/2) ≤ 2/m.
(3) Given G₁, the labels of the arms of Q₁ and the batch-1 data h₁ (which depends only on these labels and on reward noise), the set K = (M ∩ U₁) ∪ {U, V} is a uniformly random subset of U₁ of size k + 2, where k = m² − j ≥ m²/2, the pair (U, V) is a uniform ordered pair in K, and the sign S is uniform and independent of h₁.

## 3. Batch 2 and heavy arms

Given h₁ the allocation q of batch 2 is fixed with Σ qᵢ = m⁵. Let Hv = {i : qᵢ > 2λ m²}, so |Hv| < m³/(2λ). The pair is a uniform ordered pair of U₁, hence the event G₂ = {U, V ∉ Hv} satisfies P(G₂ᶜ | G₁, h₁) ≤ 2|Hv|/|U₁| ≤ 1/λ. On G₂ both pair arms have qᵤ, q_v ≤ 2λ m² = 8m². (The arms of Hv are not controlled by the likelihood bound below; the bound is proved on G₂ only.)

## 4. Likelihood ratio and exchangeability (batch 3)

Fix h₁, K, and a pair (u, v) in K with u, v ∉ Hv. Let H₂ = (h₁, rewards of batch 2). Let P⁺ be the law of H₂ for the instance with partition (K, u, v) and sign S = +, and P⁰ the law in which all arms of K have mean 1/2 − κ. Arms outside {u, v} have the same law under both, and the arms u, v had no pull in batch 1, so dP⁺/dP⁰ = L_u L_v, the product of the likelihood ratios of the batch-2 rewards of u and v. Each reward of u contributes ln((1 + 2δ)/(1 − 2κ)) if it is 1 and ln((1 − 2δ)/(1 + 2κ)) if it is 0, and similarly for v with the roles of the signs exchanged. The increments have range at most 5(κ + δ) ≤ 6κ, and under P⁺ the mean of ln(L_u L_v) is at most (qᵤ + q_v) · 5(κ + δ)² ≤ 100 ε²/ln m. Hoeffding's inequality over the at most 16m² independent increments gives P⁺(ln(L_u L_v) > C) ≤ m⁻² for a constant C = C(ε) (for ε = 1/4 one can take C = 6).

The allocation g of batch 3 is a function of H₂ with Σ gᵢ = m⁸. For every (u, v) as above,

E⁺[g_u + g_v] = E⁰[L_u L_v (g_u + g_v)] ≤ e^C E⁰[g_u + g_v] + m⁸ P⁺(L_u L_v > e^C) ≤ e^C E⁰[g_u + g_v] + m⁶.

Under P⁰ the law of H₂ does not depend on which pair of K is hidden, and the pair is a uniform ordered pair of K. Averaging over the pair,

E[(g_U + g_V) 1{U, V ∉ Hv} | K, h₁] ≤ 2 E⁰[Σ_{i ∈ K} gᵢ] / |K| + (m⁶ terms) ≤ 2m⁸ / (m²/2) · e^C + m⁶ = (4e^C + 1) m⁶.

## 5. Batch 4

Fix h₁, K, and a pair (u, v) with u, v ∉ Hv. Let H₃ be the data of batches 2 and 3, P^± their laws under the sign S = ±. The counts q (batch 2) are fixed and g (batch 3) are functions of the past, so by the chain rule

KL(P⁺ ‖ P⁻) = kl_δ · E⁺[qᵤ + q_v + g_u + g_v], kl_δ = 2δ ln((1 + 2δ)/(1 − 2δ)) ≤ 9δ².

Let c⁽⁴⁾ be the allocation of batch 4 (a function of h₁ and H₃) and φ = + if c⁽⁴⁾_u ≥ c⁽⁴⁾_v, and − otherwise. If S = − (so v is the best arm) and φ = +, then c⁽⁴⁾_v ≤ b₄/2, and every other arm has gap at least 2δ (a mid arm has gap κ + δ ≥ 2δ for large m, a haystack arm 1/2), so the regret of batch 4 is at least (b₄/2) · 2δ = δ b₄; symmetrically for S = + and φ = −. Since S is uniform and independent of h₁, the Bretagnolle–Huber inequality gives

E[Regret₄ | h₁, K, u, v] ≥ δ b₄ · (1/2) (P⁺(φ = −) + P⁻(φ = +)) ≥ (δ b₄ / 4) exp(−KL(P⁺ ‖ P⁻)).

Averaging over (h₁, K, u, v) on G₁ ∩ {j ≤ m²/2} ∩ G₂ and using Jensen's inequality for exp(−x),

E[exp(−KL)] ≥ exp(−9δ² (16 m² + (4/3)(4e^C + 1) m⁶)) ≥ e⁻¹

for c₂ ≤ (12 (4e^C + 1) + 1)^(−1/2) and m large, since δ² m⁶ = c₂².

## 6. Conclusion

P(G₁ ∩ {j ≤ m²/2} ∩ G₂) ≥ (1 − 4/m)(1 − 1/λ) ≥ 1/2 for m ≥ 16, and the regret of batches 1 to 3 is non-negative, so

E[Regret] ≥ (1/2) (δ b₄ / 4) e⁻¹ = (c₂ / (8e)) m⁸.

Together with Σ ≤ C₀ m³ √(ln m) this gives, for every algorithm, a regret of at least (c₂ / (8e C₀)) · m⁵ / √(ln m) · Σ = c · α^(5/3) Σ / √(ln α) on at least one instance of the family. ∎

## 7. The case of one hidden level

Remove the mid arms. For N arms, batch structure (N, N², N³) (hardness N), all but two arms with mean 0 and a pair with means 1/2 ± δ, δ = 1 / (16 √N), the same argument with the following changes gives the lower bound Ω(N^{5/2}) = Ω(α^{3/2} Σ) of Theorem 4 of [645]. Batch 1 may pull every arm, so the event G₁ is replaced by the event that the pair has at most two pulls and all rewards zero in batch 1 (probability at least 4⁻⁴ conditional on both arms being in the set of arms with at most two pulls). Given this event the allocation of batch 2 is a fixed vector, and the expected number of its pulls on the pair is O(N) by exchangeability. There is no likelihood-ratio step, and the final step is the Bretagnolle–Huber and Jensen step of Section 5.
