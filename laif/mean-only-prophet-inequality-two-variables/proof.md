# Proof: two i.i.d. offers when only the expected maximum is known

Numbers in brackets refer to the reference list of the root README. [739] is the source of the model.

## 1. Model and statements

Let X₁, X₂ be independent nonnegative random variables with the same unknown law F, scaled so that E max(X₁, X₂) = 1. The player knows n = 2 and this normalization, and nothing else about F. The player sees X₁ and either accepts it, or rejects it and receives X₂. Taking X₂ after a rejection loses nothing, because X₂ ≥ 0. Randomization is allowed. The only decision is made after the first offer, so every randomized, history-dependent rule is described by a measurable function a from [0, ∞) to [0, 1], where a(x) is the probability of accepting X₁ = x. (If the rule also uses random arrival times or other private randomness independent of the values, average over them.) The rule is deterministic if a takes only the values 0 and 1. A rule may not depend on F. Define

  V₂ = sup over rules a of inf over laws F with E max(X₁, X₂) = 1 of E ALG_a(F).

By scaling, V₂ is the best competitive ratio for n = 2 when only n and the expected maximum are known.

**Theorem 1.** 0.8526 ≤ V₂ ≤ 0.8526984.

**Theorem 2.** Among deterministic rules the best guarantee is exactly 5/6. The rule "accept X₁ when X₁ ≥ 2/3" attains it, and so does the rule "accept X₁ when X₁ > 2/3".

When F is known, the optimal ratio for two i.i.d. offers is (2 + √2)/4 = 0.85355... ([701], Theorem 6; the sharp ratios for finite n and known F are credited in [739] to [740]). So at n = 2 knowing only the expected maximum costs between 0.00085 and 0.00096, and randomization gains more than 0.019 over the best deterministic rule.

Theorem 1 uses two finite certificates that are checked in rational arithmetic. Theorem 2 is proved by hand.

## 2. A formula for the reward

Write G(s) = P(X₁ > s) and μ = E X₁. Since E max(X₁, X₂) is the integral of 1 − (1 − G)² = 2G − G² over [0, ∞),

  μ = (1 + ∫₀^∞ G(s)² ds)/2.   (1)

Also μ ≤ 1. The reward of a rule a is

  E ALG = E[X₁ a(X₁)] + (1 − E a(X₁)) μ.   (2)

**Rare values** (compare Lemma C.1 of [739]). Let a base law have atoms x_i ≥ 0 with probabilities p_i, and let M < 1 be the expected maximum of two independent base values. Put h = 1 − M and m = Σ p_i x_i. For small ε > 0 replace each offer independently, with probability ε, by the value H given by (2ε − ε²) H + (1 − ε)² M = 1. For small ε, H exceeds all base values, so the new law has expected maximum 1. As ε → 0, εH → h/2, and the mean of one offer tends to μ = m + h/2. If X₁ is the rare value, the reward is at most H when X₁ is accepted, and otherwise it is X₂, whose mean is bounded. So for every rule a

  E ALG ≤ h/2 + Σ p_i [a(x_i) x_i + (1 − a(x_i)) μ] + o(1) = μ + h/2 + Σ p_i a(x_i)(x_i − μ) + o(1),   (3)

and the error is uniform over all rules a, because ε, εH and the mean of an offer do not depend on a, and all values of a lie in [0, 1].

## 3. Upper bound in Theorem 1

The file [cert_n2_upper.json](certificates/cert_n2_upper.json) lists 66 base laws on a common finite set {x_i} in [0, 1], with rational probabilities p_{k,i}, and rational weights w_k ≥ 0 with sum 1. Let M_k, h_k and μ_k be the quantities of Section 2 for law k. The script confirms M_k < 1 for all k and computes

  U = Σ_k w_k (μ_k + h_k/2) + Σ_i max(0, Σ_k w_k p_{k,i} (x_i − μ_k)).

Average (3) over k with the weights w_k. Every a(x_i) lies in [0, 1], so the weighted average reward of any rule is at most U + o(1), uniformly in the rule. Hence for each δ > 0 there are 66 laws, independent of the rule, such that every rule has reward at most U + δ on at least one of them. So V₂ ≤ U. Exact evaluation gives U = 0.85269830... ≤ 0.8526984.

Moreover U < (2 + √2)/4, which is checked exactly through 4U − 2 > 0 and (4U − 2)² < 2.

## 4. Lower bound in Theorem 1

**The rule.** Let 0 = t₀ < t₁ < ... < t_N, and let a be continuous, nondecreasing, linear on every cell [t_i, t_{i+1}], with a(t₀) = 0, a(t_N) = 1, and a = 1 beyond t_N. The file [cert_n2_lower.json](certificates/cert_n2_lower.json) lists rational nodes and values with N = 145. Let f be the slope of a on the open cells, and T = t_N.

**Reward.** For x ≥ 0, x a(x) is the integral of a(s) + s f(s) over [0, x], where f = 0 beyond T. Hence E[X₁ a(X₁)] = ∫ (a + s f) G ds, E a(X₁) = ∫ f G ds =: α, which lies in [0, 1], and μ = ∫ G ds. Since a = 1 and f = 0 beyond T, (2) becomes

  E ALG = ∫₀^T (a − 1 + s f) G ds + (2 − α) μ.

Put c = 1 − α/2 > 0. By (1), μ ≥ (1 + ∫₀^T G² ds)/2. For every real number λ, adding λ (∫ f G ds − α) = 0 gives

  E ALG ≥ c − λα + ∫₀^T [c G² + (a − 1 + (s + λ) f) G] ds.   (4)

**Monotonicity.** Let u ≥ 0 be constant on each cell, with value u_i on cell i, and put m(t) = ∫₀^t [u + a − 1 + (s + λ) f] ds. If m ≥ 0 on [0, T], then

  ∫₀^T [u + a − 1 + (s + λ) f] G ds ≥ 0.   (5)

Indeed, G is nonincreasing and right-continuous, so G(s) = G(T) + η((s, T]) for a nonnegative measure η, and the left side of (5) equals m(T) G(T) + ∫ m(r) dη(r).

Combine (4) and (5) and use 0 ≤ G ≤ 1. With d_i the length of cell i,

  E ALG ≥ Φ(α) := c − λα − Σ_i d_i ψ(u_i, c),  where ψ(u, c) = max over g in [0, 1] of (u g − c g²).   (6)

Here ψ(u, c) = u²/(4c) if u ≤ 2c, and ψ(u, c) = u − c otherwise.

**Only endpoints matter.** For fixed λ and u, ψ(u, c) is a maximum of functions affine in c, so it is convex in c. As c is affine in α, Φ is concave in α. On an interval of values of α, Φ is therefore at least its smaller endpoint value.

**Certificate.** The file divides [0, 1] into 27 intervals of α. For each interval it lists rational λ and u_i ≥ 0. The script confirms m ≥ 0 on [0, T] and Φ ≥ 0.8526 at both endpoints. On cell i, at distance s from t_i, the function m is the quadratic m(t_i) + b s + f_i s², with b = u_i − 1 + a(t_i) + (t_i + λ) f_i and f_i ≥ 0. So it is enough to test the right end and, if it lies inside the cell, the vertex.

Every admissible law has some α in [0, 1], and λ and u only serve the proof: the rule a is the same for all intervals. So E ALG ≥ 0.8526 for every F. This proves Theorem 1. ∎

**Checking.** In the folder `certificates`, `python verify_n2.py cert_n2_lower.json cert_n2_upper.json` checks both files with exact fractions and the standard library only.

## 5. Proof of Theorem 2

**Guarantee.** Let t = 2/3 and g = P(X₁ ≥ t). Then E[X₁; X₁ ≥ t] = t g + ∫_t^∞ G ds, and (2) gives

  E ALG = t g + ∫_t^∞ G ds + (1 − g) μ = (2 − g) μ − ∫₀^t G ds + t g.

By (1), μ ≥ (1 + ∫₀^t G² ds)/2. For every real number y, (1 − g/2) y² − y ≥ −1/(2(2 − g)). Therefore

  E ALG ≥ 1 − g/2 − t/(2(2 − g)) + t g =: B(g).

B is concave on [0, 1], with B(0) = 1 − t/4 and B(1) = 1/2 + t/2. At t = 2/3 both are 5/6, so E ALG ≥ 5/6.

For the strict rule "accept X₁ when X₁ > t", which is the form of threshold used in [739], put g = P(X₁ > t) instead. Then E[X₁; X₁ > t] = t g + ∫_t^∞ G ds as well, and the rest of the argument is unchanged. So the strict rule has the same guarantee.

**No deterministic rule does better.** Let a be any function from [0, ∞) to {0, 1}, and look at its decision at the value 2/3.

- *The rule accepts 2/3.* Let the base law be the constant 2/3. Then M = 2/3, h = 1/3 and μ = 2/3 + 1/6. By (3) the reward is at most h/2 + 2/3 + o(1) = 5/6 + o(1).
- *The rule rejects 2/3.* Let the base law put mass 1/2 at 2/3 and mass 1/2 at 0. Then M = (3/4)(2/3) = 1/2, h = 1/2 and μ = 1/3 + 1/4 = 7/12. In (3) the atom 2/3 contributes nothing to the last sum, and the atom 0 contributes −a(0) μ/2 ≤ 0. So the reward is at most μ + h/2 + o(1) = 5/6 + o(1).

In both cases ε → 0 shows that the rule guarantees at most 5/6. This proves Theorem 2, for thresholds of either form and for all other deterministic rules. ∎

## 6. Scope

Both theorems concern n = 2 only. The bounds of [739] for larger n are unchanged: the guarantee 0.7419 for every n, the asymptotic upper bound 0.74197 for precommitted continuous thresholds, and the upper bound β* − ε, with an unspecified ε > 0, for all randomized, history-dependent rules and all n ≥ n₀, with an unspecified n₀ (Theorem C.2 of [739]). Here β* = 0.7454403... is the optimal asymptotic constant for a known law.
