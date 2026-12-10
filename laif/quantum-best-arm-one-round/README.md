# Quantum best-arm identification with few rounds of adaptivity

Written 10 Dec 2026.

**Setting.** There are n arms, and arm i has mean p_i ∈ [0, 1]. As in [1], arm i is given by the oracle O_i = R_y(2θ_i), with O_i|0⟩ = √(1 − p_i)|0⟩ + √p_i|1⟩ and p_i = sin²θ_i, and an algorithm may apply O_i, its inverse and controlled versions. Δ is the gap between the best and the second best mean. An *r-round* algorithm works in r rounds [1, Definition 1]: in round j it computes the numbers of queries to the arms from the outcomes of the earlier rounds, runs one quantum circuit with that many queries to each O_i, and measures; after round r it outputs an arm. A one-round algorithm thus fixes the numbers of queries q_1, …, q_n in advance. Q is the expected total number of queries, in the worst case over the inputs, and Δ is known to the algorithm, as in [1, Theorem 2].

| | Problem | Previous best bound | This folder | Status |
|---|---|---|---|---|
| Thm 1 | one-round best-arm identification with success probability 1/2 + Ω(1) | Ω(min{n^{4/3}, n/Δ + n log n/√Δ}) [1, Theorem 1]; O(n log n/Δ) [1, Lemma 6.1] | Ω(min{n^{2−η}, n log n/Δ}) for every fixed η > 0, hence Θ(n log n/Δ) for Δ ≥ n^{−1+η} | Claim; constants and degree scaling checked by script; scalar and degree steps in Lean |
| Thm 2 | r-round best-arm identification, r fixed | no lower bound for r ≥ 2; O(n/Δ) with ⌈log* n⌉ + 1 rounds [1, Theorem 2] | Ω_r(n · log^{(r)} n/Δ) for n ≥ n₀(r), where log^{(r)} is the r-fold iterated logarithm; for r = 1 this is Ω(n log n/Δ) for every Δ ≤ 1/4 | Claim; constants checked by script; degree and truncation steps in Lean |
| Thm 3 | the same | | O_r(n · log^{(r)} n/Δ), so Theorems 2 and 3 give Θ_r(n · log^{(r)} n/Δ) | Claim |

The hard distribution of [1, Section B.2] is used unchanged: the best arm i* is uniform in [n] with p_{i*} = 1/2 + Δ, and every other arm has a mean drawn independently and uniformly from L = [1/4, 1/2], for 2 ln n/n ≤ Δ ≤ 1/4. On it Δ ≤ Δ_[2] ≤ 2Δ with probability at least 1 − 1/n² [1, Lemma B.5], so the bound holds with Δ_[2] in place of Δ. The bound answers the question of [1, Section 7] whether the square root of Δ in the one-round bound is needed: it is not. Theorems 2 and 3 give the whole trade-off between rounds and queries, the multi-round lower bound that [1, Section 7 and Remark 1] leaves open, in the same form as the classical trade-off of [2] with Δ in place of Δ².

## 1. Output probabilities are trigonometric polynomials

The entries of O_i, of its inverse and of their controlled versions are 0, 1, ±cos θ_i and ±sin θ_i. After q_i queries to arm i, every amplitude of the final state is therefore a trigonometric polynomial of degree at most q_i in θ_i, and every output probability is a real trigonometric polynomial of degree at most 2q_i in θ_i. The same description of acceptance probabilities is used in [3] for a lower bound of Ω(log(1/δ)) on testing a single arm with error δ. In terms of p_i it is a polynomial in √p_i and √(1 − p_i), not always in p_i: one query followed by a Hadamard gate outputs 0 with probability 1/2 + √(p(1 − p)). This hints at a possible gap in [1, Proposition B.7], which states a polynomial of degree 2q_i in p_i; the proof below works with θ throughout.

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

## 3. Several rounds

The multi-round bound uses a scaled family B_Δ: i* is uniform in [n] with p_{i*} = 1/2 + Δ, and every other mean is drawn independently and uniformly from [1/2 − Δ, 1/2], for 0 < Δ ≤ 1/4. Then Δ ≤ Δ_[2] ≤ 2Δ always. The background angles form A_Δ = [π/4 − h, π/4], an interval of length exactly h, since sin²(π/4 − h) = 1/2 − Δ.

**Lemma 4.** Let T be a real trigonometric polynomial of degree D with 0 ≤ T ≤ 1 and E_{p∼U[1/2−Δ, 1/2]} T(θ(p)) ≤ a. Then M = max_{A_Δ} T ≤ max{√(4.62 DΔa), 4.62a}, and log T(π/4 + h) ≤ 4.2 DΔ − c₁ log(1/M) with an absolute constant c₁ ≥ 0.072.

*Proof.* As in Lemma 2, ∫_{A_Δ} T dθ ≤ (2/√3) Δa since sin 2θ ≥ √3/2, and ∫_{A_Δ} T dθ ≥ (M/2) min{M/(2D), h/2} with h ≥ Δ. The second bound is the proof of Lemma 3 for the arc A_Δ, with log(1 + 2h) ≤ 2h ≤ 2.1Δ; the average of the harmonic measure over the circle of radius 2h is invariant under scaling as h → 0, and `sim/hmeasure_scaled.py` shows that its explicit lower bound is at least 0.072 for all h ∈ (0, π/12]. ∎

For one round, Lemma 4 with D = 2q_i and a = 10/n gives q_i = Ω(log n/Δ) for every good arm and every Δ ≤ 1/4, so Θ(n log n/Δ) holds without a lower limit on Δ.

**Theorem 2.** For every fixed r ≥ 1 there is n₀(r) such that for n ≥ n₀(r) and 0 < Δ ≤ 1/4, every r-round quantum algorithm that outputs the best arm with probability at least 0.99 makes Ω(n · log^{(r)} n/Δ) queries, with a constant depending on r.

*Proof.* Capping the cost. Stop the algorithm before any round in which its total number of queries would pass 100Q, with an arbitrary output. By Markov's inequality this costs success probability at most 0.01 on every valid input, and the capped algorithm makes at most 100Q queries on every angle vector, including vectors in which no arm is better than the others.

Reduction. Let μ be the mixture of B_Δ and the all-background distribution, with all means drawn from U[1/2 − Δ, 1/2], each with weight 1/2. A random choice of the algorithm's randomness fails on B_Δ with probability at most 0.02 on average, so with probability at least 1/2 it fails with probability at most 0.04. Fix such a choice; the algorithm is then deterministic, its success probability on B_Δ is at least 0.96, and its expected cost Q_bg on the all-background distribution is at most 100Q. As in Lemma 1, at least 0.4n arms i are *good*: T_i(θ*) ≥ 0.9, E_bg T_i ≤ 10/n, and E_bg q_i ≤ 10 Q_bg/n, where T_i(θ) is the probability of output i when θ_i = θ and the other arms are background, and q_i is the total number of queries to arm i.

Truncation. Fix a good arm i and thresholds K_1, …, K_r, and let L_j be the event that the queries to arm i in rounds 1 to j number at most K_j. The probability of a full transcript of outcomes is the product of the outcome probabilities of the rounds, and the circuit of each round is fixed by the earlier outcomes, so by Section 1 it is a trigonometric polynomial in θ_i of degree at most twice the number of queries to arm i along that transcript. Hence S(θ) = Pr[output i and L_r] has degree at most 2K_r, and E_bg S ≤ 10/n. For j ≥ 2 the numbers of queries in rounds 1 to j are fixed by the outcomes of rounds 1 to j − 1, so the event that L_{j−1} holds and L_j fails depends only on those outcomes; its probability G_j(θ) has degree at most 2K_{j−1}, and by Markov's inequality E_bg G_j ≤ E_bg q_i/K_j. Whether L_1 holds is fixed in advance. On L_1, either L_r holds or there is a first j ≥ 2 at which L_j fails, so

T_i(θ*) ≤ S(θ*) + Σ_{j=2}^{r} G_j(θ*) + [L_1 fails].

Recursion. Write x_j = K_jΔ, e = Δ E_bg q_i and β = 0.9/(r + 1). By Lemma 4 there is an absolute c > 0 such that x_r = c log n gives S(θ*) ≤ β, and x_{j−1} = c log(x_j/e) gives G_j(θ*) ≤ β whenever x_j/e ≥ u₀(r). Then L_1 fails, so the first round already makes more than K_1 queries to arm i, and e > x_1. If e ≤ ε log^{(r)} n with ε < c, the recursion gives x_j = (c − o(1)) log^{(r−j+1)} n, all ratios x_j/e tend to infinity, and x_1 > e, a contradiction. So e ≥ ε log^{(r)} n for n ≥ n₀(r), and summing over the good arms, 100Q ≥ Q_bg ≥ 0.4n · ε log^{(r)} n/Δ. ∎

The proof gets around the obstacle of [1, Remark 1], namely that the degree bounds only the worst-case number of queries to an arm: the probability of the event that an arm receives many queries in a later round is itself a polynomial whose degree is set by the earlier rounds. The constants are small and n₀(r) is very large, so Theorem 2 is an asymptotic statement for fixed r.

**Theorem 3.** For fixed r ≥ 1 there is an r-round algorithm with O(n · log^{(r)} n/Δ) queries that outputs the best arm with probability at least 0.9.

*Proof.* Let s_1 = n, δ_j = 1/log^{(r−j)} n for j < r, and s_{j+1} = ⌈10r s_j δ_j⌉. In round j < r, estimate every surviving arm by amplitude estimation with error Δ/4 and failure probability δ_j [1, Lemma 6.1], at cost O(s_j log(1/δ_j)/Δ) in one round, and keep the s_{j+1} arms with the largest estimates. If the best arm's estimate is correct, a suboptimal arm beats it only if its own error exceeds 3Δ/4, which has probability at most δ_j, so by Markov's inequality the best arm survives with probability at least 1 − δ_j − 1/(10r). In round r, estimate the s_r survivors with failure probability 1/(10 r s_r) and output the largest estimate. Round 1 costs O(n log^{(r)} n/Δ), round j with 2 ≤ j < r costs O(s_j log^{(r−j+1)} n/Δ) = O(r^{j} n/Δ) since s_j = O(r^{j} n/log^{(r−j+1)} n), and round r costs O(s_r log(r s_r)/Δ) = O(r^{r} n/Δ). The failure probabilities add up to at most 0.1 + o(1). ∎

## Scripts

`sim/hmeasure.py` computes the average a(h) of Lemma 3, exactly by numerical integration of the Poisson kernel and through the explicit lower bound, for h from 10⁻⁴ to π/12, and asserts that the lower bound is at most the exact value and at least 0.074.

`sim/lp_degree.py` solves, for degrees D ∈ {20, 40, 60} and h ∈ {0.02, 0.04, 0.08}, the linear program for the smallest maximum M on A of a trigonometric polynomial of degree D with 0 ≤ T ≤ 1 on a grid of the circle and T(π/4 + h) ≥ 0.9. It asserts the inequality of Lemma 3 with c₀ = 0.074, and prints log(1/M)/(Dh), which stays between 0.68 and 1.32.

`sim/not_poly_in_p.py` checks the example of Section 1.

`sim/hmeasure_scaled.py` evaluates the average of Lemma 4 for h from 10⁻⁵ to π/12 and asserts the lower bound 0.072.

`sim/recursion.py` solves the recursion in the proof of Theorem 2 with the explicit constants of Lemma 4 for r = 1, 2, and asserts that the resulting lower bound on e approaches a positive multiple of log^{(r)} n (about 0.004 log^{(r)} n).

## Lean

`lean/BestArmOne` (Lean 4, Mathlib revision pinned in `lean/lakefile.toml`) checks the scalar steps, the degree step and the truncation steps of Theorem 2. `lean/axioms.txt` lists the axioms of every theorem: only `propext`, `Classical.choice` and `Quot.sound`.

- `output_prob_mem`: for a circuit given as a product of matrix-valued functions of the angle, in which the query steps have entries in `TP 1` and the other steps have constant entries, the probability of any set of outcomes lies in `TP (2q)`, where q is the number of query steps and `TP d` is the span of θ ↦ exp(ikθ), |k| ≤ d (Section 1). It rests on `TP_mul` (degrees add), `conj_mem`, `normSq_mem` and `circuit_entries`. `rotation_entries` shows that R_y(2θ) is a query step, through `cos_mem` and `sin_mem`.
- `integral_mem`: averaging over the other arms, with integrable coefficients, keeps the degree.
- `good_arms`: the counting of Lemma 1 with success probability 0.98 and at least 0.7n good arms.
- `sin_two_mul_ge` and `avg_to_integral`: sin 2θ ≥ √3/2 on A and the resulting bound 3/n on the integral over A; `pointwise_bound` and `twelve_div_arc`: the case analysis of Lemma 2 and 12/(λn) ≤ 46/n.
- `offset_bounds`: Δ ≤ arcsin(2Δ)/2 ≤ 1.05 Δ for 0 ≤ Δ ≤ 1/4, through `le_arcsin_self` and `arcsin_le_pi_div_three_mul`.
- `degree_of_key` and `log_inv_bound`: the arithmetic of the proof of Theorem 1.
- `prod_mem` and `sum_light_mem` (Theorem 2): the probability of a transcript, a product of round probabilities, has degree at most the sum of their degrees, and the sum over the transcripts with at most K queries to the arm has degree at most 2K.
- `light_or_first_heavy` and `indicator_split` (Theorem 2): along every transcript, if the first round is light, then either the transcript is light at the end or there is a first heavy round j ≥ 2, which gives T_i(θ*) ≤ S(θ*) + Σ_j G_j(θ*) + [L_1 fails] after summing with the transcript probabilities.
- `markov_heavy` (Theorem 2): the weight of the transcripts with more than K queries is at most the expected number of queries over K.
- `pointwise_bound_scaled` (Lemma 4): the case analysis for the scaled family, M ≤ max{√(4.62 DΔa), 4.62a}.
- Non-vacuity: `indicator_split_content` gives two rounds, light then heavy, in which only the middle term of `indicator_split` is nonzero, and `one_query_example` shows that the probability 1/2 + sin θ cos θ of Section 1 lies in `TP 2` but not in `TP 0`, using `TP_zero_const` (degree 0 means constant); `good_arms_content`, `pointwise_bound_content` and `offset_content` show that the hypotheses of the scalar lemmas can hold and that the offset bound is attained at Δ = 1/4 with value π/12.

Not formalized: the inequality of Bernstein for trigonometric polynomials, which is classical and enters Lemmas 2 and 4 as a stated step; Lemmas 3 and 4, whose proofs use the two-constant theorem and the sub-mean value property of subharmonic functions; the recursion over the rounds in Theorem 2, which is checked by `sim/recursion.py`; and Theorem 3.

## Use of AI

The results, proofs and scripts were produced with Claude Opus 5.5.

## References

[1] H. Li, C. Wang, X. Wang. Quantum best arm identification with limited round of adaptivity: lower bounds and algorithms. NeurIPS 2026, arXiv:2612.05168.

[2] A. Agarwal, S. Agarwal, S. Assadi, S. Khanna. Learning with limited rounds of adaptivity: coin tossing, multi-armed bandits, and ranking from pairwise comparisons. COLT 2017.

[3] M. Liu, Z. Li, J. C. S. Lui. Quantum multi-armed bandits and linear bandits: lower bounds and algorithms. arXiv:2608.14319, 2026.
