# Quantum bandits with few rounds of adaptivity: regret

Written 10 Dec 2026.

**Setting.** There are K arms, and arm a has mean μ_a ∈ [0, 1]. As in [1, 2], arm a is given by the oracle O_a = R_y(2θ_a) with μ_a = sin²θ_a, and an algorithm may apply O_a, its inverse and controlled versions. Every call is to one fixed arm. The horizon T is the total number of calls, and a call to arm a costs regret Δ_a = max_b μ_b − μ_a. An *r-round* algorithm works as in [2, Definition 1]: at the start of round j it fixes, from the outcomes of the earlier rounds, how many calls it makes to each arm in round j; it then runs quantum circuits with exactly these calls and measures them at the end of the round.

| | Problem | Previous best bound | This folder | Status |
|---|---|---|---|---|
| Thm 1 | minimax regret with r rounds | Θ(K log(1 + T/K)) with full adaptivity [1] | Ω(K^{1−1/r} T^{1/r}/r²) for K ≥ 16r and T ≥ 2^r K | Claim; constants checked by script; counting and arithmetic steps in Lean |
| Thm 2 | the same | | O(r K^{1−1/r} T^{1/r} log(TK)), so the r-round minimax regret is K^{1−1/r} T^{1/r} up to factors polynomial in r and log(TK) | Claim; simulated |
| Thm 3 | minimax regret of d-dimensional quantum linear bandits with r rounds | Ω(d log(1 + T/d)) with full adaptivity [1] | Ω(d^{1−1/r} T^{1/r}/r²) for d ≥ 16r and T ≥ 2^r d, on the d unit vectors | Claim; follows from Thm 1 |
| Thm 4 | the same, K actions | O(d log T log(dT) min{√log(KT), √d}) with full adaptivity [4] | O(r A^{1−1/r} T^{1/r}) with A = d log(dT) min{√log(KT), √d}, for T ≥ 2^r A | Claim; simulated |

With full adaptivity the minimax regret is Θ(K log(1 + T/K)) [1], logarithmic in T. With r rounds it grows as T^{1/r}, so a constant number of rounds costs a polynomial factor in T, and about log(T/K) rounds bring the regret back to K · polylog(T). The classical analogue, minimax regret Θ̃(√K T^{1/(2−2^{1−r})}) with r batches, is in [3]; the quantum exponent 1/r comes from the quadratically smaller number of calls needed to detect a gap. Limited adaptivity for quantum bandits is studied for best-arm identification in [2].

For linear bandits with K actions in dimension d, Theorems 3 and 4 give the same picture with K replaced by d: the r-round minimax regret is d^{1−1/r} T^{1/r} up to factors polynomial in r and log(dKT), for K polynomial in d. For larger K the bounds differ by at most a factor (log K)^{(1−1/r)/2}, and by at most d^{(1−1/r)/2} for every K.

## 1. Lower bound

**Theorem 1.** Let r ≥ 1, K ≥ 16r and T ≥ 2^r K. For every r-round algorithm there is an instance on which its expected regret is at least K^{1−1/r} T^{1/r}/(302 r²).

*Proof.* Put s_j = K (T/K)^{j/r} for j = 0, …, r, so s_0 = K and s_r = T. Let I_0 be the instance with every mean equal to 1/2, let t_j be the number of calls made in rounds 1 to j (t_0 = 0), and let j* be the first j with t_j ≥ s_j. It exists since t_r = T. Fix j with P_{I_0}(j* = j) ≥ 1/r. The event {j* = j} and the allocation of round j depend only on the outcomes of rounds 1 to j − 1, and on this event t_{j−1} < s_{j−1}.

*Truncation.* Run the algorithm only while its total number of calls stays at most s_{j−1}, and stop before the first round that would pass it; this is decided at the start of each round. Record the allocation of the next round in the truncated transcript. Then {j* = j} and the allocation of round j are functions of the truncated transcript, and the truncated run makes at most s_{j−1} calls.

*Choice of the arm.* Let q_a be the number of calls of the truncated run to arm a, so Σ_a q_a ≤ s_{j−1}. By Markov's inequality fewer than K/4 arms have E_{I_0}[q_a] > 4s_{j−1}/K. At most one arm receives more than half of the calls of round j, so fewer than K/4 arms have P_{I_0}(j* = j and a receives more than half of round j) > 4/K. Fix an arm a outside both sets.

*Indistinguishability.* Let I_a be I_0 with μ_a = 1/2 + Δ_j, where Δ_j = cK/s_{j−1} and c = 1/(40r), so Δ_j ≤ 1/40. The angle of arm a changes by δθ = (1/2) arcsin(2Δ_j) ≤ 1.1 Δ_j. For a round whose allocation is fixed, the hybrid argument bounds the change of the final state by 2q δθ in Euclidean norm, where q is the number of calls to a in that round, and the total variation distance of the outcomes by the same quantity. Over the rounds, the total variation distance of the truncated transcripts satisfies TV(P_XY, Q_XY) ≤ TV(P_X, Q_X) + E_{P_X}[TV(P_{Y|X}, Q_{Y|X})], so it is at most 2δθ E_{I_0}[q_a] ≤ 8.8c.

*Regret.* Hence with probability at least 1/r − 4/K − 8.8c ≥ 0.53/r under I_a, the event j* = j holds and at least (s_j − s_{j−1})/2 calls of round j go to arms other than a, each costing Δ_j. The expected regret on I_a is at least

Δ_j (s_j − s_{j−1})/2 · 0.53/r ≥ (cK/2)((T/K)^{1/r} − 1) · 0.53/r ≥ K^{1−1/r} T^{1/r}/(302 r²),

using (T/K)^{1/r} ≥ 2. ∎

## 2. Upper bound

**Theorem 2.** There is an r-round algorithm with expected regret O(r K^{1−1/r} T^{1/r} log(TK)) on every instance, for T ≥ 2^r K.

*Algorithm.* Quantum mean estimation (amplitude estimation with a median of independent runs) returns an estimate within ε of μ_a with probability at least 1 − δ using C ε^{−1} log(1/δ) calls, for an absolute constant C. Put δ = 1/(TK), L = C log(TK) and ε_j = KL/s_j. In each round j ≤ r − 1, estimate every surviving arm with precision ε_j, which takes s_j/K calls per arm, and keep the arms whose estimate is at least the largest estimate minus 2ε_j. In round r, spend the remaining calls on the surviving arms. Rounds 1 to r − 1 use at most Σ_{j<r} s_j ≤ 2s_{r−1} ≤ T calls.

*Analysis.* With probability at least 1 − r/T all estimates are within their precision; otherwise the regret is at most T, which adds at most r. On this event the best arm survives every round, and every arm that survives round j has gap at most 4ε_j. Round 1 costs at most s_1 = K(T/K)^{1/r}. Round j with 2 ≤ j ≤ r − 1 costs at most s_j · 4ε_{j−1} = 4KL(T/K)^{1/r}, and round r costs at most T · 4ε_{r−1} = 4KL(T/K)^{1/r}. Summing over the rounds gives O(r K^{1−1/r} T^{1/r} log(TK)). ∎

## 3. Linear bandits

**Setting.** As in [4], an action is a vector x in a known finite set A ⊂ ℝ^d of size K, with mean reward x^⊤θ ∈ [0, 1] for an unknown θ ∈ ℝ^d, and its reward oracle O_x prepares a superposition over outcomes whose reward has mean x^⊤θ. A call to x costs regret max_{y∈A} y^⊤θ − x^⊤θ. Rounds are defined as above, with actions in place of arms.

**Theorem 3.** Let r ≥ 1, d ≥ 16r and T ≥ 2^r d, and let A be the set of the d unit vectors. For every r-round algorithm there is a θ on which its expected regret is at least d^{1−1/r} T^{1/r}/(302 r²).

*Proof.* The mean of the unit vector e_a is θ_a, so the instances with θ_a = sin²(angle of arm a) and the Bernoulli reward oracles that apply R_y to a reward qubit and copy it to an outcome register are exactly the K-armed instances of Theorem 1 with K = d. The oracle of e_a changes by at most the change of its rotation angle in operator norm, so the proof of Theorem 1 applies unchanged. ∎

**Theorem 4.** For every finite A ⊂ ℝ^d of size K ≥ 2 there is an r-round algorithm with expected regret at most 4r A^{1−1/r} T^{1/r} + r for T ≥ 2^r A, where A = C d log(dT) min{√log(KT), √d} for an absolute constant C.

*Algorithm.* For a set X of surviving actions and a precision ε, the design estimate of [4] (Lemma 4.3 and the choice between the two estimators made there by the smaller budget) computes a small-support approximate G-optimal design of X, calls only actions of its support, and returns estimates of every mean in X within ε, with failure probability at most δ = 1/T. Its number of calls is fixed in advance and is at most A/ε for a suitable C; its runs are independent phase estimation or amplitude estimation circuits, measured at the end. Put s_j = A(T/A)^{j/r} and ε_j = A/s_j. In round j ≤ r − 1, run the design estimate on the surviving set with precision ε_j, which takes at most s_j calls, and keep the actions whose estimate is at least the largest estimate minus 2ε_j. In round r, spend the remaining calls on surviving actions. Rounds 1 to r − 1 use at most Σ_{j<r} s_j ≤ 2s_{r−1} ≤ T calls, since (T/A)^{1/r} ≥ 2.

*Analysis.* With probability at least 1 − r/T all estimates are within their precision; otherwise the regret is at most T, which adds at most r. On this event a best action survives every round, every action that survives round j has gap at most 4ε_j, and every call of round j ≥ 2 goes to an action that survived round j − 1, since the design support lies in the surviving set. Round 1 costs at most s_1 = A(T/A)^{1/r}, round j with 2 ≤ j ≤ r − 1 costs at most s_j · 4ε_{j−1} = 4A(T/A)^{1/r}, and round r costs at most T · 4ε_{r−1} = 4A(T/A)^{1/r}. Since A(T/A)^{1/r} = A^{1−1/r} T^{1/r}, the regret is at most 4r A^{1−1/r} T^{1/r} + r. ∎

## Scripts

- `sim/lb_constants.py` checks the constants of Theorem 1 for r ≤ 30 and a grid of K and T: the success factor 1/r − 4/K − 8.8c ≥ 0.53/r, the bound Δ_j ≤ 1/40, the angle shift δθ ≤ 1.1Δ_j, and the final regret bound for every j.
- `sim/linear.py` runs the algorithm of Theorem 4 with an idealized design estimate (all surviving means within ε with probability 1 − 1/T, arbitrary otherwise, at a cost of A/ε calls spread over d survivors) on 300 random, near-tie and small-gap instances with d < 20, K < 200, r ≤ 6 and T up to 10⁶ · 2^r A, and asserts regret at most 5r A^{1−1/r} T^{1/r} + r.
- `sim/upper.py` runs the algorithm of Theorem 2 with an idealized mean estimator (error at most ε with probability 1 − δ, arbitrary otherwise) on 300 random and hard instances with K ≤ 50, T ≤ 10⁹ and r ≤ 6, and asserts regret at most 10 K^{1−1/r} T^{1/r} log(TK).

## Lean

`lean/BatchBandits` (Lean 4, Mathlib revision pinned in `lean/lakefile.toml`) checks the counting and arithmetic steps of Theorem 1. It reuses `offset_bounds` from `lean/BestArmOne/Scalar.lean`, a copy of the module of the folder [quantum-best-arm-one-round](../quantum-best-arm-one-round/). `lean/axioms.txt` lists the axioms of every theorem; all are `propext`, `Classical.choice` and `Quot.sound`.

- `card_mul_le`, `card_bad_le` and `exists_good_arm`: the choice of the planted arm. If the counts sum to at most S and the probabilities to at most 1, some arm has count at most 4S/K and probability at most 4/K.
- `angle_shift`: sin²(π/4 + δ) = 1/2 + Δ for δ = (1/2) arcsin(2Δ), and δ ≤ 1.1Δ for 0 ≤ Δ ≤ 1/40.
- `factor_bound`: 1/r − 4/K − 8.8c ≥ 0.53/r for K ≥ 16r and c = 1/(40r).
- `regret_arith` and `grid_identity`: the final inequality Δ_j (s_j − s_{j−1})/2 · 0.53/r ≥ K x/(302 r²) for x = (T/K)^{1/r} ≥ 2, and K (T/K)^{1/r} = K^{1−1/r} T^{1/r}.
- Non-vacuity: `exists_good_arm_content` gives counts for which one arm violates the count condition, so the choice of the arm is not automatic, and `regret_content` shows that the bound is positive for r = 1, K = 16, T = 32.

Not formalized: the hybrid bound on the total variation distance and its chain rule over the rounds in Theorem 1, and Theorems 2 to 4.

## Use of AI

The results, proofs and scripts were produced with Claude Opus 5.5.

## References

[1] M. Liu, Z. Li, J. C. S. Lui. Quantum multi-armed bandits and linear bandits: lower bounds and algorithms. arXiv:2608.14319, 2026.

[2] H. Li, C. Wang, X. Wang. Quantum best arm identification with limited round of adaptivity: lower bounds and algorithms. NeurIPS 2026, arXiv:2612.05168.

[3] Z. Gao, Y. Han, Z. Ren, Z. Zhou. Batched multi-armed bandits problem. NeurIPS 2019.

[4] M. Liu, Z. Li, J. C. S. Lui. Regret bounds for quantum linear bandits. arXiv:2611.15237, 2026.
