# One-round quantum best-arm identification

Written 10 Dec 2026.

**Setting.** There are n arms, and arm i has mean p_i ∈ [0, 1]. As in [1], arm i is given by the oracle O_i = R_y(2θ_i), with O_i|0⟩ = √(1 − p_i)|0⟩ + √p_i|1⟩ and p_i = sin²θ_i, and an algorithm may apply O_i, its inverse and controlled versions. Δ is the gap between the best and the second best mean. A *one-round* algorithm fixes the numbers of queries q_1, …, q_n to the arms in advance, runs one quantum circuit with q_i queries to O_i, measures, and outputs an arm [1, Definition 1]. Q = Σ_i q_i is its number of queries.

| | Problem | Previous best bound | This folder | Status |
|---|---|---|---|---|
| Thm 1 | one-round best-arm identification with success probability 1/2 + Ω(1) | Ω(min{n^{4/3}, n/Δ + n log n/√Δ}) [1, Theorem 1]; O(n log n/Δ) [1, Lemma 6.1] | Ω(min{n^{2−η}, n log n/Δ}) for every fixed η > 0, hence Θ(n log n/Δ) for Δ ≥ n^{−1+η} | Claim; constants and degree scaling checked by script; scalar and degree steps in Lean |

The hard distribution of [1, Section B.2] is used unchanged: the best arm i* is uniform in [n] with p_{i*} = 1/2 + Δ, and every other arm has a mean drawn independently and uniformly from L = [1/4, 1/2], for 2 ln n/n ≤ Δ ≤ 1/4. On it Δ ≤ Δ_[2] ≤ 2Δ with probability at least 1 − 1/n² [1, Lemma B.5], so the bound holds with Δ_[2] in place of Δ. The bound answers the question of [1, Section 7] whether the square root of Δ in the one-round bound is needed: it is not.

## 1. Output probabilities are trigonometric polynomials

The entries of O_i, of its inverse and of their controlled versions are 0, 1, ±cos θ_i and ±sin θ_i. After q_i queries to arm i, every amplitude of the final state is therefore a trigonometric polynomial of degree at most q_i in θ_i, and every output probability is a real trigonometric polynomial of degree at most 2q_i in θ_i. In terms of p_i it is a polynomial in √p_i and √(1 − p_i), not always in p_i: one query followed by a Hadamard gate outputs 0 with probability 1/2 + √(p(1 − p)). This hints at a possible gap in [1, Proposition B.7], which states a polynomial of degree 2q_i in p_i; the proof below works with θ throughout.

For an arm i, let T_i(θ) be the probability that the algorithm outputs i when θ_i = θ, averaged over the means of the other arms drawn from U(L). Then T_i is a real trigonometric polynomial of degree D_i ≤ 2q_i with 0 ≤ T_i(θ) ≤ 1 for every real θ, since the circuit is a valid circuit for every rotation angle.

## 2. The bound

Let A = [π/6, π/4] be the interval of angles θ with sin²θ ∈ L, λ = π/12 its length, and θ* = π/4 + (1/2) arcsin(2Δ) the angle of the best arm, so that h = θ* − π/4 lies in [Δ, 1.05 Δ].

**Lemma 1** [1, Lemma B.8]. By Yao's principle it suffices to consider a deterministic one-round algorithm with success probability at least 0.99 on the distribution. For at least 0.8n arms, E_{p∼U(L)} T_i ≤ 10/n and T_i(θ*) ≥ 0.9.

The proof is the averaging argument of [1]: the averages E_{p∼U(L)} T_i sum to 1, and (1/n) Σ_i T_i(θ*) is the success probability.

**Lemma 2.** Let T be a real trigonometric polynomial of degree D ≥ 1 with 0 ≤ T ≤ 1, and E_{p∼U(L)} T(θ(p)) ≤ 10/n. Then M = max_A T ≤ max{√(12D/n), 46/n}.

*Proof.* By the inequality of Bernstein for trigonometric polynomials, |T′| ≤ D. If T(θ₀) = M with θ₀ ∈ A, then T ≥ M/2 on an interval of length min{M/(2D), λ/2} inside A, so ∫_A T dθ ≥ (M/2) min{M/(2D), λ/2}. Since dp = sin 2θ dθ and sin 2θ ≥ √3/2 on A, E_{p∼U(L)} T = 4 ∫_A T(θ) sin 2θ dθ ≥ 2√3 ∫_A T dθ, so ∫_A T dθ ≤ 3/n. The two cases give M² ≤ 12D/n or M ≤ 12/(λn) < 46/n. ∎

**Lemma 3.** There is an absolute constant c₀ > 0 such that for every real trigonometric polynomial T of degree D with 0 ≤ T ≤ 1 everywhere and T ≤ M on A, and for every h ∈ (0, π/12],

log T(π/4 + h) ≤ 2D log(1 + 2h) − c₀ log(1/M).

*Proof.* Write T(θ) = Σ_{|k|≤D} c_k e^{ikθ} and P(z) = Σ_k c_k z^{k+D}, a polynomial of degree at most 2D with |P(e^{iθ})| = T(θ). Let ω(z) be the harmonic measure of the arc {e^{iθ} : θ ∈ A} in the unit disk. Since log|P| is subharmonic, log|P| ≤ log M on the arc and log|P| ≤ 0 on the rest of the circle, the Poisson integral gives log|P(z)| ≤ ω(z) log M for |z| < 1 (the two-constant theorem). The polynomial w^{2D} P(1/w) has the same modulus as P on the circle, and the same argument applied to it gives log|P(z)| ≤ 2D log|z| + ω(1/z̄) log M for |z| > 1. Let ζ = e^{i(π/4 + h)}. By the sub-mean value property of log|P| on the circle |z − ζ| = 2h, on which |z| ≤ 1 + 2h,

log T(π/4 + h) = log|P(ζ)| ≤ 2D log(1 + 2h) + a(h) log M,

where a(h) is the average over that circle of ω(z) for |z| < 1 and of ω(1/z̄) for |z| > 1. The function a is continuous and positive on (0, π/12], since ω > 0 in the disk, and as h → 0 it tends to the corresponding positive average for a half-plane and a half-line, so c₀ = inf a > 0. The Poisson kernel satisfies (1 − ρ²)/|e^{it} − ρe^{iφ}|² ≥ s/(s² + (t − φ)²) with s = 1 − ρ, which gives an explicit lower bound for a(h); the script `sim/hmeasure.py` evaluates it and the exact average: the exact average is at least 0.14 for h ∈ (0, π/12] and the explicit bound at least 0.074, so c₀ ≥ 0.074. ∎

**Theorem 1.** For every fixed η ∈ (0, 1) there is n₀ such that for n ≥ n₀ and 2 ln n/n ≤ Δ ≤ 1/4, every one-round quantum algorithm that outputs the best arm with probability at least 1/2 + Ω(1) makes Ω(min{n^{2−η}, n log n/Δ}) queries in expectation.

*Proof.* Amplification by parallel copies costs a constant factor and no round, so we may assume success probability at least 0.99. By Yao's principle and Markov's inequality applied to the number of queries, a deterministic algorithm with success probability at least 0.98 on the distribution and at most three times the expected number of queries exists; Lemma 1 then holds with 0.7n arms in place of 0.8n. Take an arm i from Lemma 1 and let D = D_i. If D ≥ n^{1−η}, then q_i ≥ n^{1−η}/2. Otherwise Lemma 2 gives log(1/M) ≥ (η/2) log n − 2 for the maximum M of T_i on A, and Lemma 3 with T_i(θ*) ≥ 0.9 and log(1 + 2h) ≤ 2h gives 4Dh ≥ c₀ log(1/M) − log(1/0.9). Since h ≤ 1.05 Δ, D = Ω(η log n/Δ) for n ≥ n₀. Summing q_i ≥ D_i/2 over these arms gives the bound. Each query goes to one arm, as in [1, Definition 1], which is what makes the number of queries at least half the sum of the degrees. ∎

The bound is tight: amplitude estimation of every arm with error Δ/3 and failure probability 1/(100n) is a one-round algorithm with O(n log n/Δ) queries [1, Lemma 6.1], since the error bound separates 1/2 + Δ from L. For Δ ≥ n^{−1+η} the minimum in Theorem 1 is n log n/Δ, so one round needs Θ(n log n/Δ) queries, a factor Θ(log n) more than O(n/Δ) with ⌈log* n⌉ + 1 rounds [1, Theorem 2].

## Scripts

`sim/hmeasure.py` computes the average a(h) of Lemma 3, exactly by numerical integration of the Poisson kernel and through the explicit lower bound, for h from 10⁻⁴ to π/12, and asserts that the lower bound is at most the exact value and at least 0.074.

`sim/lp_degree.py` solves, for degrees D ∈ {20, 40, 60} and h ∈ {0.02, 0.04, 0.08}, the linear program for the smallest maximum M on A of a trigonometric polynomial of degree D with 0 ≤ T ≤ 1 on a grid of the circle and T(π/4 + h) ≥ 0.9. It asserts the inequality of Lemma 3 with c₀ = 0.074, and prints log(1/M)/(Dh), which stays between 0.68 and 1.32.

`sim/not_poly_in_p.py` checks the example of Section 1.

## Lean

`lean/BestArmOne` (Lean 4, Mathlib revision pinned in `lean/lakefile.toml`) checks the scalar steps and the degree step. `lean/axioms.txt` lists the axioms of every theorem: only `propext`, `Classical.choice` and `Quot.sound`.

- `output_prob_mem`: for a circuit given as a product of matrix-valued functions of the angle, in which the query steps have entries in `TP 1` and the other steps have constant entries, the probability of any set of outcomes lies in `TP (2q)`, where q is the number of query steps and `TP d` is the span of θ ↦ exp(ikθ), |k| ≤ d (Section 1). It rests on `TP_mul` (degrees add), `conj_mem`, `normSq_mem` and `circuit_entries`. `rotation_entries` shows that R_y(2θ) is a query step, through `cos_mem` and `sin_mem`.
- `integral_mem`: averaging over the other arms, with integrable coefficients, keeps the degree.
- `good_arms`: the counting of Lemma 1 with success probability 0.98 and at least 0.7n good arms.
- `sin_two_mul_ge` and `avg_to_integral`: sin 2θ ≥ √3/2 on A and the resulting bound 3/n on the integral over A; `pointwise_bound` and `twelve_div_arc`: the case analysis of Lemma 2 and 12/(λn) ≤ 46/n.
- `offset_bounds`: Δ ≤ arcsin(2Δ)/2 ≤ 1.05 Δ for 0 ≤ Δ ≤ 1/4, through `le_arcsin_self` and `arcsin_le_pi_div_three_mul`.
- `degree_of_key` and `log_inv_bound`: the arithmetic of the proof of Theorem 1.
- Non-vacuity: `one_query_example` shows that the probability 1/2 + sin θ cos θ of Section 1 lies in `TP 2` but not in `TP 0`, using `TP_zero_const` (degree 0 means constant); `good_arms_content`, `pointwise_bound_content` and `offset_content` show that the hypotheses of the scalar lemmas can hold and that the offset bound is attained at Δ = 1/4 with value π/12.

Not formalized: the inequality of Bernstein for trigonometric polynomials, which is classical and enters Lemma 2 as a stated step, and Lemma 3, whose proof uses the two-constant theorem and the sub-mean value property of subharmonic functions.

## Use of AI

The results, proofs and scripts were produced with Claude Opus 5.5.

## References

[1] H. Li, C. Wang, X. Wang. Quantum best arm identification with limited round of adaptivity: lower bounds and algorithms. NeurIPS 2026, arXiv:2612.05168.
