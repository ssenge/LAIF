# Quantum bandits with few rounds of adaptivity: regret

Written 10 Dec 2026.

**Setting.** There are K arms, and arm a has mean μ_a ∈ [0, 1]. As in [1, 2], arm a is given by the oracle O_a = R_y(2θ_a) with μ_a = sin²θ_a, and an algorithm may apply O_a, its inverse and controlled versions. Every call is to one fixed arm. The horizon T is the total number of calls, and a call to arm a costs regret Δ_a = max_b μ_b − μ_a. An *r-round* algorithm works as in [2, Definition 1]: at the start of round j it fixes, from the outcomes of the earlier rounds, how many calls it makes to each arm in round j; it then runs quantum circuits with exactly these calls and measures them at the end of the round.

| | Problem | Previous best bound | This folder | Status |
|---|---|---|---|---|
| Thm 1 | minimax regret with r rounds | Θ(K log(1 + T/K)) with full adaptivity [1] | Ω(K^{1−1/r} T^{1/r}/r²) for K ≥ 16r and T ≥ 2^r K | Claim; constants checked by script; counting and arithmetic steps in Lean |
| Thm 2 | the same | | O(r K^{1−1/r} T^{1/r} log(TK)), so the r-round minimax regret is K^{1−1/r} T^{1/r} up to factors polynomial in r and log(TK) | Claim; simulated |

With full adaptivity the minimax regret is Θ(K log(1 + T/K)) [1], logarithmic in T. With r rounds it grows as T^{1/r}, so a constant number of rounds costs a polynomial factor in T, and about log(T/K) rounds bring the regret back to K · polylog(T). The classical analogue, minimax regret Θ̃(√K T^{1/(2−2^{1−r})}) with r batches, is in [3]; the quantum exponent 1/r comes from the quadratically smaller number of calls needed to detect a gap. Limited adaptivity for quantum bandits is studied for best-arm identification in [2].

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

## Scripts

- `sim/lb_constants.py` checks the constants of Theorem 1 for r ≤ 30 and a grid of K and T: the success factor 1/r − 4/K − 8.8c ≥ 0.53/r, the bound Δ_j ≤ 1/40, the angle shift δθ ≤ 1.1Δ_j, and the final regret bound for every j.
- `sim/upper.py` runs the algorithm of Theorem 2 with an idealized mean estimator (error at most ε with probability 1 − δ, arbitrary otherwise) on 300 random and hard instances with K ≤ 50, T ≤ 10⁹ and r ≤ 6, and asserts regret at most 10 K^{1−1/r} T^{1/r} log(TK).

## Lean

`lean/BatchBandits` (Lean 4, Mathlib revision pinned in `lean/lakefile.toml`) checks the counting and arithmetic steps of Theorem 1. It reuses `offset_bounds` from `lean/BestArmOne/Scalar.lean`, a copy of the module of the folder [quantum-best-arm-one-round](../quantum-best-arm-one-round/). `lean/axioms.txt` lists the axioms of every theorem; all are `propext`, `Classical.choice` and `Quot.sound`.

- `card_mul_le`, `card_bad_le` and `exists_good_arm`: the choice of the planted arm. If the counts sum to at most S and the probabilities to at most 1, some arm has count at most 4S/K and probability at most 4/K.
- `angle_shift`: sin²(π/4 + δ) = 1/2 + Δ for δ = (1/2) arcsin(2Δ), and δ ≤ 1.1Δ for 0 ≤ Δ ≤ 1/40.
- `factor_bound`: 1/r − 4/K − 8.8c ≥ 0.53/r for K ≥ 16r and c = 1/(40r).
- `regret_arith` and `grid_identity`: the final inequality Δ_j (s_j − s_{j−1})/2 · 0.53/r ≥ K x/(302 r²) for x = (T/K)^{1/r} ≥ 2, and K (T/K)^{1/r} = K^{1−1/r} T^{1/r}.
- Non-vacuity: `exists_good_arm_content` gives counts for which one arm violates the count condition, so the choice of the arm is not automatic, and `regret_content` shows that the bound is positive for r = 1, K = 16, T = 32.

Not formalized: the hybrid bound on the total variation distance and its chain rule over the rounds in Theorem 1, and Theorem 2.

## Use of AI

The results, proofs and scripts were produced with Claude Opus 5.5.

## References

[1] M. Liu, Z. Li, J. C. S. Lui. Quantum multi-armed bandits and linear bandits: lower bounds and algorithms. arXiv:2608.14319, 2026.

[2] H. Li, C. Wang, X. Wang. Quantum best arm identification with limited round of adaptivity: lower bounds and algorithms. NeurIPS 2026, arXiv:2612.05168.

[3] Z. Gao, Y. Han, Z. Ren, Z. Zhou. Batched multi-armed bandits problem. NeurIPS 2019.
