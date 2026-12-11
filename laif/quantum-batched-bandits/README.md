# Quantum bandits with few rounds of adaptivity: regret

Written 10 Dec 2026.

**Setting.** There are K arms, and arm a has mean μ_a ∈ [0, 1]. As in [1, 2], arm a is given by the oracle O_a = R_y(2θ_a) with μ_a = sin²θ_a, and an algorithm may apply O_a, its inverse and controlled versions. Every call is to one fixed arm. The horizon T is the total number of calls, and a call to arm a costs regret Δ_a = max_b μ_b − μ_a. An *r-round* algorithm works as in [2, Definition 1]: at the start of round j it fixes, from the outcomes of the earlier rounds, how many calls it makes to each arm in round j; it then runs quantum circuits with exactly these calls and measures them at the end of the round.

| | Problem | Previous best bound | This folder | Status |
|---|---|---|---|---|
| Thm 1 | minimax regret with r rounds | Θ(K log(1 + T/K)) with full adaptivity [1] | Ω(K^{1−1/r} T^{1/r}/r^{3/2}) for K ≥ 64 and T ≥ 2^r K | Claim; constants checked by script; counting and arithmetic steps in Lean |
| Thm 2 | the same | | O(r K^{1−1/r} T^{1/r} log(TK)), so the r-round minimax regret is K^{1−1/r} T^{1/r} up to factors polynomial in r and log(TK) | Claim; simulated |
| Thm 3 | minimax regret of d-dimensional quantum linear bandits with r rounds | Ω(d log(1 + T/d)) with full adaptivity [1] | Ω(d^{1−1/r} T^{1/r}/r^{3/2}) for d ≥ 64 and T ≥ 2^r d, on the d unit vectors | Claim; follows from Thm 1 |
| Thm 4 | the same, K actions | O(d log T log(dT) min{√log(KT), √d}) with full adaptivity [4] | O(r A^{1−1/r} T^{1/r}) with A = d log(dT) min{√log(KT), √d}, for T ≥ 2^r A | Claim; simulated |

With full adaptivity the minimax regret is Θ(K log(1 + T/K)) [1], logarithmic in T. With r rounds it grows as T^{1/r}, so a constant number of rounds costs a polynomial factor in T, and about log(T/K) rounds bring the regret back to K · polylog(T). The classical analogue, minimax regret Θ̃(√K T^{1/(2−2^{1−r})}) with r batches, is in [3]; the quantum exponent 1/r comes from the quadratically smaller number of calls needed to detect a gap. Limited adaptivity for quantum bandits is studied for best-arm identification in [2].

For linear bandits with K actions in dimension d, Theorems 3 and 4 give the same picture with K replaced by d: the r-round minimax regret is d^{1−1/r} T^{1/r} up to factors polynomial in r and log(dKT), for K polynomial in d. For larger K the bounds differ by at most a factor (log K)^{(1−1/r)/2}, and by at most d^{(1−1/r)/2} for every K.

## 1. Lower bound

**Theorem 1.** Let r ≥ 1, K ≥ 64 and T ≥ 2^r K. For every r-round algorithm there is an instance on which its expected regret is at least K^{1−1/r} T^{1/r}/(365 r^{3/2}).

*Proof.* Put s_j = K (T/K)^{j/r} for j = 0, …, r, so s_0 = K, s_r = T and s_j = x s_{j−1} with x = (T/K)^{1/r} ≥ 2. Let I_0 be the instance with every mean equal to 1/2, let t_j be the number of calls made in rounds 1 to j (t_0 = 0), and let j* be the first j with t_j ≥ s_j. It exists since t_r = T. Fix j with P_{I_0}(j* = j) ≥ 1/r, and write E = {j* = j} and P = P_{I_0}(E). The event E and the allocation of round j depend only on the outcomes of rounds 1 to j − 1, and on E we have t_{j−1} < s_{j−1}.

*Choice of the arm.* Run the algorithm only while its total number of calls stays at most s_{j−1}, and stop before the first round that would pass it. Let q_b be the number of calls of this run to arm b, so Σ_b E_{I_0}[q_b 1_E] ≤ s_{j−1} P. By Markov's inequality at most K/2 arms have E_{I_0}[q_b 1_E] > 2 s_{j−1} P/K. At most one arm receives more than half of the calls of round j, so at most K/4 arms have P_{I_0}(E and b receives more than half of round j) > 4P/K. Fix an arm a outside both sets, put ε = 0.37 and Q = 2 s_{j−1}/(Kε); then P_{I_0}(E and q_a > Q) ≤ εP.

*Truncation.* Stop the run also before the first round that would bring the calls to a above Q. Both stopping rules are decided at the start of a round, so every path of the truncated run makes at most Q calls to a, and its transcript determines the event E′ that E holds, the run was not stopped by the second rule before round j, and a receives at most half of the calls of round j. On E, rounds 1 to j − 1 are not stopped by the first rule, and a stop by the second rule before round j means q_a > Q. Hence P_{I_0}(E′) ≥ P(1 − ε − 4/K) ≥ p_0 := (0.63 − 4/K)/r.

*Indistinguishability.* Let I_a be I_0 with μ_a = 1/2 + Δ, where Δ = cK/s_{j−1} and c = ε√p_0/6.3, so Δ ≤ 1/4. The angle of arm a changes by δθ = (1/2) arcsin(2Δ) ≤ 1.05 Δ. Each round starts from a fixed state given the earlier outcomes, its circuit applies the oracle of a (or its inverse, or a controlled version) q times, and each such call changes the final pure state by an angle of at most δθ, so the two final states have overlap at least cos(q δθ). The Bhattacharyya coefficient of the measurement outcomes is at least this overlap. Over the rounds, the coefficient of the whole transcripts is at least the product of these cosines along every path, and cos(u) cos(v) ≥ cos(u + v) for u, v ≥ 0 with u + v ≤ π/2; since every path calls a at most Q times, the coefficient is at least cos(Q δθ). Coarse graining to the event E′, with P_{I_0}(E′) = sin²α and P_{I_a}(E′) = sin²β, gives cos(α − β) ≥ cos(Q δθ), so |α − β| ≤ Q δθ and √P_{I_a}(E′) ≥ √P_{I_0}(E′) − Q δθ. Here Q δθ ≤ 2.1c/ε = √p_0/3, so P_{I_a}(E′) ≥ (4/9) p_0.

*Regret.* On E′ under I_a, round j makes t_j − t_{j−1} ≥ s_j − s_{j−1} calls, at least half of them to arms other than a, each costing Δ. The expected regret on I_a is at least

Δ (s_j − s_{j−1})/2 · (4/9) p_0 = (cK/2)(x − 1)(4/9) p_0 ≥ K^{1−1/r} T^{1/r}/(365 r^{3/2}),

using x − 1 ≥ x/2, √p_0 ≥ 0.75/√r for K ≥ 64, and K x = K^{1−1/r} T^{1/r}. ∎

With the total variation distance in place of the Bhattacharyya coefficient, thresholds 4S/K and 4/K in the choice of the arm, no second truncation and c = 1/(40r), the same argument gives the bound K^{1−1/r} T^{1/r}/(302 r²) for K ≥ 16r.

## 2. Upper bound

**Theorem 2.** There is an r-round algorithm with expected regret O(r K^{1−1/r} T^{1/r} log(TK)) on every instance, for T ≥ 2^r K.

*Algorithm.* Quantum mean estimation (amplitude estimation with a median of independent runs) returns an estimate within ε of μ_a with probability at least 1 − δ using C ε^{−1} log(1/δ) calls, for an absolute constant C. Put δ = 1/(TK), L = C log(TK) and ε_j = KL/s_j. In each round j ≤ r − 1, estimate every surviving arm with precision ε_j, which takes s_j/K calls per arm, and keep the arms whose estimate is at least the largest estimate minus 2ε_j. In round r, spend the remaining calls on the surviving arms. Rounds 1 to r − 1 use at most Σ_{j<r} s_j ≤ 2s_{r−1} ≤ T calls.

*Analysis.* With probability at least 1 − r/T all estimates are within their precision; otherwise the regret is at most T, which adds at most r. On this event the best arm survives every round, and every arm that survives round j has gap at most 4ε_j. Round 1 costs at most s_1 = K(T/K)^{1/r}. Round j with 2 ≤ j ≤ r − 1 costs at most s_j · 4ε_{j−1} = 4KL(T/K)^{1/r}, and round r costs at most T · 4ε_{r−1} = 4KL(T/K)^{1/r}. Summing over the rounds gives O(r K^{1−1/r} T^{1/r} log(TK)). ∎

## 3. Linear bandits

**Setting.** As in [4], an action is a vector x in a known finite set A ⊂ ℝ^d of size K, with mean reward x^⊤θ ∈ [0, 1] for an unknown θ ∈ ℝ^d, and its reward oracle O_x prepares a superposition over outcomes whose reward has mean x^⊤θ. A call to x costs regret max_{y∈A} y^⊤θ − x^⊤θ. Rounds are defined as above, with actions in place of arms.

**Theorem 3.** Let r ≥ 1, d ≥ 64 and T ≥ 2^r d, and let A be the set of the d unit vectors. For every r-round algorithm there is a θ on which its expected regret is at least d^{1−1/r} T^{1/r}/(365 r^{3/2}).

*Proof.* The mean of the unit vector e_a is θ_a, so the instances with θ_a = sin²(angle of arm a) and the Bernoulli reward oracles that apply R_y to a reward qubit and copy it to an outcome register are exactly the K-armed instances of Theorem 1 with K = d. A change of the rotation angle by δθ changes such an oracle by an angle of at most δθ, so the proof of Theorem 1 applies unchanged. ∎

**Theorem 4.** For every finite A ⊂ ℝ^d of size K ≥ 2 there is an r-round algorithm with expected regret at most 4r A^{1−1/r} T^{1/r} + r for T ≥ 2^r A, where A = C d log(dT) min{√log(KT), √d} for an absolute constant C.

*Algorithm.* For a set X of surviving actions and a precision ε, the design estimate of [4] (Lemma 4.3 and the choice between the two estimators made there by the smaller budget) computes a small-support approximate G-optimal design of X, calls only actions of its support, and returns estimates of every mean in X within ε, with failure probability at most δ = 1/T. Its number of calls is fixed in advance and is at most A/ε for a suitable C; its runs are independent phase estimation or amplitude estimation circuits, measured at the end. Put s_j = A(T/A)^{j/r} and ε_j = A/s_j. In round j ≤ r − 1, run the design estimate on the surviving set with precision ε_j, which takes at most s_j calls, and keep the actions whose estimate is at least the largest estimate minus 2ε_j. In round r, spend the remaining calls on surviving actions. Rounds 1 to r − 1 use at most Σ_{j<r} s_j ≤ 2s_{r−1} ≤ T calls, since (T/A)^{1/r} ≥ 2.

*Analysis.* With probability at least 1 − r/T all estimates are within their precision; otherwise the regret is at most T, which adds at most r. On this event a best action survives every round, every action that survives round j has gap at most 4ε_j, and every call of round j ≥ 2 goes to an action that survived round j − 1, since the design support lies in the surviving set. Round 1 costs at most s_1 = A(T/A)^{1/r}, round j with 2 ≤ j ≤ r − 1 costs at most s_j · 4ε_{j−1} = 4A(T/A)^{1/r}, and round r costs at most T · 4ε_{r−1} = 4A(T/A)^{1/r}. Since A(T/A)^{1/r} = A^{1−1/r} T^{1/r}, the regret is at most 4r A^{1−1/r} T^{1/r} + r. ∎

## Scripts

- `sim/lb_constants.py` checks the constants of the total variation version for r ≤ 30: the success factor 1/r − 4/K − 8.8c ≥ 0.53/r, Δ ≤ 1/40, δθ ≤ 1.1Δ, and the bound K x/(302 r²).
- `sim/lb_fidelity.py` checks the constants of Theorem 1 for r ≤ 200 and a grid of K ≥ 64 and x ≥ 2: the bounds Δ ≤ 1/4 and δθ ≤ 1.05Δ, Q δθ = √p_0/3 ≤ arcsin √p_0, the event bound (4/9) p_0, and the final regret bound.
- `sim/linear.py` runs the algorithm of Theorem 4 with an idealized design estimate (all surviving means within ε with probability 1 − 1/T, arbitrary otherwise, at a cost of A/ε calls spread over d survivors) on 300 random, near-tie and small-gap instances with d < 20, K < 200, r ≤ 6 and T up to 10⁶ · 2^r A, and asserts regret at most 5r A^{1−1/r} T^{1/r} + r.
- `sim/upper.py` runs the algorithm of Theorem 2 with an idealized mean estimator (error at most ε with probability 1 − δ, arbitrary otherwise) on 300 random and hard instances with K ≤ 50, T ≤ 10⁹ and r ≤ 6, and asserts regret at most 10 K^{1−1/r} T^{1/r} log(TK).

## Lean

`lean/BatchBandits` (Lean 4, Mathlib revision pinned in `lean/lakefile.toml`) checks the counting and arithmetic steps of Theorem 1, of its total variation version, and of Theorem 4. It reuses `offset_bounds` from `lean/BestArmOne/Scalar.lean`, a copy of the module of the folder [quantum-best-arm-one-round](../quantum-best-arm-one-round/). `lean/axioms.txt` lists the axioms of every theorem; all are `propext`, `Classical.choice` and `Quot.sound`.

`BatchBandits/Refined.lean`, Theorem 1 and Theorem 4:

- `card_bad_le_two` and `exists_good_arm_two`: the choice of the planted arm. If the counts sum to at most S and the probabilities to at most P, some arm has count at most 2S/K and probability at most 4P/K.
- `angle_shift_wide`: sin²(π/4 + δ) = 1/2 + Δ for δ = (1/2) arcsin(2Δ), and δ ≤ 1.05Δ for 0 ≤ Δ ≤ 1/4.
- `cos_add_le_mul`: cos(u + v) ≤ cos u · cos v for u, v ≥ 0 with u + v ≤ π/2, the composition of the overlap angles over the rounds.
- `binary_affinity` and `sin_drop`: for P(E′) = sin²α and P′(E′) = sin²β the binary Bhattacharyya coefficient is cos(α − β), and |α − β| ≤ γ gives sin β ≥ sin α − γ.
- `regret_arith_fid`: the final inequality (cK/2)(x − 1)(4/9) p_0 ≥ K x/(365 r^{3/2}) for K ≥ 64, x ≥ 2, p_0 = (0.63 − 4/K)/r and c = 0.37 √p_0/6.3.
- `budget_fits`, `round_cost` and `regret_total` (Theorem 4): the budgets A x^j of rounds 1 to r − 1 sum to at most A x^r for x ≥ 2, round j ≥ 2 costs A x^j · 4A/(A x^{j−1}) = 4Ax, and A x + (r − 1) 4Ax + r ≤ 4rAx + r.
- Non-vacuity: `exists_good_arm_two_content` gives counts for which one arm violates the count condition, `regret_arith_fid_content` shows that the bound is positive for r = 1, K = 64, x = 2, `budget_fits_content` shows that the budgets do not fit for x = 1, and `regret_total_content` shows that the bound of Theorem 4 is below T = A x^r for A = 1, x = 16, r = 2.

`BatchBandits/Steps.lean`, the total variation version:

- `card_mul_le`, `card_bad_le` and `exists_good_arm`: some arm has count at most 4S/K and probability at most 4/K.
- `angle_shift`: as above, with δ ≤ 1.1Δ for 0 ≤ Δ ≤ 1/40.
- `factor_bound`: 1/r − 4/K − 8.8c ≥ 0.53/r for K ≥ 16r and c = 1/(40r).
- `regret_arith` and `grid_identity`: Δ_j (s_j − s_{j−1})/2 · 0.53/r ≥ K x/(302 r²) for x = (T/K)^{1/r} ≥ 2, and K (T/K)^{1/r} = K^{1−1/r} T^{1/r}.
- Non-vacuity: `exists_good_arm_content` and `regret_content` (the bound is positive for r = 1, K = 16, T = 32).

Not formalized: the overlap bound per round and the coarse graining of the Bhattacharyya coefficient to one event in Theorem 1 (and the hybrid bound with its chain rule in the total variation version), the estimators of Theorems 2 and 4, and the elimination analysis of Theorems 2 and 4.

## Use of AI

The results, proofs and scripts were produced with Claude Opus 5.5.

## References

[1] M. Liu, Z. Li, J. C. S. Lui. Quantum multi-armed bandits and linear bandits: lower bounds and algorithms. arXiv:2608.14319, 2026.

[2] H. Li, C. Wang, X. Wang. Quantum best arm identification with limited round of adaptivity: lower bounds and algorithms. NeurIPS 2026, arXiv:2612.05168.

[3] Z. Gao, Y. Han, Z. Ren, Z. Zhou. Batched multi-armed bandits problem. NeurIPS 2019.

[4] M. Liu, Z. Li, J. C. S. Lui. Regret bounds for quantum linear bandits. arXiv:2611.15237, 2026.
