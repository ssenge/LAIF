# Quantum bandits with few rounds of adaptivity: regret

Written 10 Dec 2026.

**Setting.** There are K arms, and arm a has mean μ_a ∈ [0, 1]. As in [1, 2], arm a is given by the oracle O_a = R_y(2θ_a) with μ_a = sin²θ_a, and an algorithm may apply O_a, its inverse and controlled versions. Every call is to one fixed arm. The horizon T is the total number of calls, and a call to arm a costs regret Δ_a = max_b μ_b − μ_a. An *r-round* algorithm works as in [2, Definition 1]: at the start of round j it fixes, from the outcomes of the earlier rounds, how many calls it makes to each arm in round j; it then runs quantum circuits with exactly these calls and measures them at the end of the round.

| | Problem | Previous best bound | This folder | Status |
|---|---|---|---|---|
| Thm 1 | minimax regret with r rounds | Θ(K log(1 + T/K)) with full adaptivity [1] | Ω(K^{1−1/r} T^{1/r}/r^{3/2}) for K ≥ 64 and T ≥ 2^r K | Claim; constants checked by script; counting and arithmetic steps in Lean |
| Thm 2 | the same | | O(r K^{1−1/r} T^{1/r} log(TK)), so the r-round minimax regret is K^{1−1/r} T^{1/r} up to factors polynomial in r and log(TK) | Claim; simulated |
| Thm 3 | minimax regret of d-dimensional quantum linear bandits with r rounds | Ω(d log(1 + T/d)) with full adaptivity [1] | Ω(d^{1−1/r} T^{1/r}/r^{3/2}) for d ≥ 64 and T ≥ 2^r d, on the d unit vectors | Claim; follows from Thm 1 |
| Thm 4 | the same, K actions | O(d log T log(dT) min{√log(KT), √d}) with full adaptivity [4] | O(r A^{1−1/r} T^{1/r}) with A = d log(dT) min{√log(KT), √d}, for T ≥ 2^r A | Claim; simulated |
| Thm 5 | the same, compact action sets in the unit ball | Ω(d^{3/2} log(1 + T/d^{3/2})) with full adaptivity [4] | Ω(d^{3(r−1)/(2r−1)} T^{1/(2r−1)}/r^{3/2}) on the spherical cap of [4], for T ≥ (C r)^{3r} d^{3/2} | Claim, using the information bounds of [4]; algebra checked by script and in Lean |
| Cor 6 | the same | O(d^{3/2} log^{3/2} T log(dT)) with full adaptivity [4] | O(r (d^{3/2} log(dT))^{1−1/r} T^{1/r}) | Claim |
| Thm 7 | the same, round sizes fixed in advance | | Ω(d^{3(r−1)/(2r−1)} T^{1/(2r−1)}/r) on the spherical cap of [4], for T ≥ (C r)^r d^{3/2} | Claim, using the information bounds of [4]; algebra checked by script |
| Thm 8 | the same | | O(r (d^{3/2} log(dTr))^{(2r−2)/(2r−1)} T^{1/(2r−1)}) on the spherical cap, with round sizes fixed in advance, for every θ within 20° of e_1 with 3/8 ≤ ‖θ‖ ≤ 5/8, so Thms 5 and 7 are tight on the cap up to factors polynomial in r and logarithmic in dTr | Claim; simulated |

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

## 4. General action sets

**Setting.** A is a compact subset of the unit ball of ℝ^d, ‖θ‖ ≤ 1, and the means x^⊤θ lie in [0, 1], as in [4].

**Theorem 5.** There is an absolute constant c > 0 such that for every d ≥ 2, r ≥ 1 and T ≥ 2^r d^{3/2} the following holds, with D = d^{3/2} and R* = D (T/D)^{1/(2r−1)} = D^{(2r−2)/(2r−1)} T^{1/(2r−1)}. Let A be the spherical cap {x : ‖x‖ = 1, x_1 ≥ √3/2}. For every r-round algorithm there is a θ on which its expected regret is at least

c · min{R*/r^{3/2}, R*²/(D r³)}.

The first term is the smaller one once (T/D)^{1/(2r−1)} ≥ r^{3/2}, and then the bound is c d^{3(r−1)/(2r−1)} T^{1/(2r−1)}/r^{3/2}. Theorem 8 below shows that this rate is attained on the cap up to factors polynomial in r and logarithmic in dTr.

Up to constants and powers of r, d^{3(r−1)/(2r−1)} T^{1/(2r−1)} is larger than the bound d^{1−1/r} T^{1/r} of Theorem 3 exactly when T ≤ d^{r+1}; this range is not empty for d ≥ 4. For example, at T = d^r it is larger by a factor d^{(r−1)/(r(2r−1))}. On general action sets both lower bounds hold.

*Proof.* We use the hard instances of [4, Theorem 3.1]: θ = e_1/2 + wZ with w = 1/(8√d) and Z with independent coordinates of density cos²(πz/2) on [−1, 1], Bernoulli reward oracles, and the gap Δ_θ(x) = (‖θ‖/2)‖x − θ/‖θ‖‖². Put q = (T/D)^{1/(2r−1)}, s_j = R* q^{2(j−1)}, so that s_1 = R*, s_r = T and s_j/s_{j−1} = q² ≥ 2, let t_j be the number of calls in rounds 1 to j and j* the first j with t_j ≥ s_j, and fix j with P(j* = j) ≥ 1/r, where P includes the prior. Write E = {j* = j}. If j = 1, the allocation of round 1 depends only on the internal randomness, which is independent of θ, and on E round 1 makes at least s_1 = R* calls; each call has expected gap at least an absolute c₀ > 0 under the prior, so R ≥ c₀ R*/r. Let j ≥ 2 and s = s_{j−1} ≥ R* ≥ D.

Run the algorithm only while its total number of calls stays at most ⌊s⌋, stopping before a round that would pass it, with the allocation of the next round (and the internal randomness used for it) as its final classical output, and let Y be the refined record of this run from [4, Lemma 3.2]. The lemma is stated for calls to O_x and O_x^†; its proof uses only the operator norm of the derivative of the called gate, which is the same for controlled calls, so it applies to our model. Then E and, on E, the whole allocation of round j are functions of Y, and on E round j makes at least ⌊s_j − s⌋ calls. Add the auxiliary observation W = θ + N of [4] with N ~ N(0, ρ² I/d) and ρ = √(D/s) ≤ 1, and let S be the projected posterior information S_{B(W)}(p_{W,Y}) of [4]. For each of the first ⌊s_j − s⌋ calls of round j, with action x, the matrix Cramér-Rao bound of [4, (3.7)] gives E[Δ_θ(x) | W, Y] ≥ c₁ d³/S² on E, and Hölder's inequality gives E[1_E Δ_θ(x)] ≥ c₁ d³ P(E)³/(E S)². The posterior information bound [4, Lemma 3.2] with [4, (3.4), (3.5)] gives E S ≤ C₁(D/ρ + Σ_{q ≤ s} √(r_q) + sρ), where r_q is the expected gap of call q; by Cauchy-Schwarz the sum is at most √(sR), with R the expected regret. Hence (E S)² ≤ 8C₁² s (D + R), and summing over the calls of round j,

R ≥ (s_j − s) c₁ d³ /(8 C₁² r³ s (D + R)), that is, R (D + R) ≥ κ D² (x − 1)/r³ with x = s_j/s

with an absolute κ ≤ 1, using ⌊s_j − s⌋ ≥ (s_j − s)/2 and x − 1 ≥ x/2 for x = q² = s_j/s ≥ 2, so R(D + R) ≥ κ R*²/(2r³). If R ≥ D this gives R ≥ (√κ/2) R*/r^{3/2}, and otherwise R ≥ κ R*²/(4 D r³). The average over the prior is attained by some θ. ∎

**Corollary 6.** For every such A there is an r-round algorithm with expected regret O(r (d^{3/2} log(dT))^{1−1/r} T^{1/r}) for T ≥ 2^r A, with A as in Theorem 4 for K = (3T)^d.

*Proof.* A net N ⊂ A with |N| ≤ (3T)^d and distance at most 1/T from every point of A changes every best value by at most 1/T. Theorem 4 on N, with min{√log(KT), √d} ≤ √d, plus T · (1/T) for the discretization. ∎

### Round sizes fixed in advance

For the spherical cap the exponent of T can be pinned down when the number n_j of calls in round j is fixed before the start (the allocation inside a round stays adaptive), as in the static grids of [3]. Put D = d^{3/2}.

**Theorem 7.** There are absolute constants c, C > 0 such that for every d ≥ 2, r ≥ 1 and T ≥ (rD/c)(2r/c)^{r−1}, every r-round algorithm with round sizes fixed in advance has, on the cap of Theorem 5, expected regret at least (c/(2r)) D^{(2r−2)/(2r−1)} T^{1/(2r−1)} on some θ.

*Proof.* Same instance as for Theorem 5, R the expected regret, R_j that of round j, t_j = n_1 + ... + n_j and m_j = max_{i ≤ j} n_i. The actions of round j are functions of the record Y_{j−1} of rounds 1 to j − 1 (the run of rounds 1 to j − 1 with the allocation of round j as final output). Take a fresh auxiliary observation W_j of [4] with ρ_j = min{1, √(D/t_{j−1})} and S_{j−1} the projected posterior information. By the matrix Cramér-Rao bound [4, (3.7)] and Jensen's inequality, every call of round j has expected gap at least c₁ d³/(E S_{j−1})². By [4, Lemma 3.2, (3.4), (3.5)] and the Cauchy-Schwarz inequality inside each round, E S_{j−1} ≤ C₁(2D + 2√(D t_{j−1}) + Σ_{i<j} √(n_i R_i)), so (E S_{j−1})² ≤ 12C₁²(D² + r m_{j−1}(D + R)). Hence n_j ≤ (R/c′) max{1, r m_{j−1}(D + R)/D²} with c′ = c₁/(24C₁²) ≤ 1, and n_1 ≤ R/c′. If R ≥ D, induction gives m_j ≤ (R/c′)λ^{j−1} with λ = 2rR²/(c′D²) ≥ 1, and T/r ≤ m_r ≤ (R/c′)(2rR²/(c′D²))^{r−1} solves to R ≥ (c′/(2r)) D^{(2r−2)/(2r−1)} T^{1/(2r−1)}. If R < D, then n_j ≤ (R/c′) max{1, 2r m_{j−1}/D} gives m_r < (D/c′)(2r/c′)^{r−1}, which contradicts T/r ≤ m_r in the stated range. The average over the prior is attained by some θ. ∎

**Theorem 8.** For every d ≥ 2, r ≥ 2 and T ≥ D L C^{2r−1} with L = log(4dTr) and an absolute C, there is an r-round algorithm with round sizes fixed in advance whose expected regret on the cap is O(r (DL)^{(2r−2)/(2r−1)} T^{1/(2r−1)}) for every θ with angle(θ, e_1) ≤ 20° and 3/8 ≤ ‖θ‖ ≤ 5/8. This class contains the support of the prior of Theorem 7.

*Proof.* Put q = (T/(DL))^{1/(2r−1)}, η_j = 0.35 q^{−j}, g = θ/‖θ‖ and ĝ_0 = e_1, so ‖ĝ_0 − g‖ ≤ 0.35. In round j ≤ r − 1 let a = min{0.08, η_{j−1}}, ε = η_j/(6√d) and e_2, ..., e_d an orthonormal basis of ĝ_{j−1}^⊥. Estimate the means of ĝ_{j−1} and of cos a ĝ_{j−1} ± sin a e_i to precision aε, each with failure probability at most 1/(4dTr), by amplitude estimation runs padded to a fixed number O(L/(aε)) of calls. The means are linear, so μ(x_{i,+}) − μ(x_{i,−}) = 2 sin a e_i^⊤θ, and θ̂ = μ̂(ĝ) ĝ + Σ_i (μ̂_{i,+} − μ̂_{i,−})/(2 sin a) e_i has ‖θ̂ − θ‖ ≤ 1.01√d ε. Let ĝ_j be θ̂/‖θ̂‖ projected onto the cone of angle 20° around e_1; this projection does not increase the distance to g, so ‖ĝ_j − g‖ ≤ (16/3) · 1.01 √d ε ≤ η_j. Every action is within 20° + 9.2° of e_1, so it lies in the cap, also after a failed estimate. A call to x costs (‖θ‖/2)‖x − g‖² ≤ (5/16)(a + η_{j−1})², so round j costs O(d · L/(aε) · (a + η_{j−1})²) = O(DLq), and the last round, which plays ĝ_{r−1}, costs at most T (5/16)(2η_{r−1})² = O(DLq). The round sizes depend only on d, T and r, and they sum to O(DL q^{2r−3}) ≤ T for q ≥ C. Failures add O(1). ∎

So on the cap the r-round minimax regret is d^{3(r−1)/(2r−1)} T^{1/(2r−1)} up to factors polynomial in r and logarithmic in dTr, both with round sizes fixed in advance and with adaptive round sizes. Theorem 7 has a better dependence on r for round sizes fixed in advance.

## Scripts

- `sim/lb_constants.py` checks the constants of the total variation version for r ≤ 30: the success factor 1/r − 4/K − 8.8c ≥ 0.53/r, Δ ≤ 1/40, δθ ≤ 1.1Δ, and the bound K x/(302 r²).
- `sim/lb_fidelity.py` checks the constants of Theorem 1 for r ≤ 200 and a grid of K ≥ 64 and x ≥ 2: the bounds Δ ≤ 1/4 and δθ ≤ 1.05Δ, Q δθ = √p_0/3 ≤ arcsin √p_0, the event bound (4/9) p_0, and the final regret bound.
- `sim/linear.py` runs the algorithm of Theorem 4 with an idealized design estimate (all surviving means within ε with probability 1 − 1/T, arbitrary otherwise, at a cost of A/ε calls spread over d survivors) on 300 random, near-tie and small-gap instances with d < 20, K < 200, r ≤ 6 and T up to 10⁶ · 2^r A, and asserts regret at most 5r A^{1−1/r} T^{1/r} + r.
- `sim/cap_algebra.py` checks the algebra of Theorem 5 on random parameters: s_r = T, s_j/s_{j−1} ≥ 2 for T ≥ 2^r D, and R(D + R) ≥ κD²(q² − 1)/r³ ⇒ R ≥ min{√κ/2, κ/4} R*/r³; and the threshold T = d^{r+1} of the comparison with Theorem 3 (up to constants).
- `sim/cap_static_algebra.py` checks the last step of Theorem 7 on random parameters: T/r ≤ (R/c)(2rR²/(cD²))^{r−1} with c ≤ 1 and R ≥ D gives R ≥ (c/(2r)) D^{(2r−2)/(2r−1)} T^{1/(2r−1)}.
- `sim/cap_upper.py` runs the algorithm of Theorem 8 with estimates off by the full precision with random signs, on 400 random instances of the class with d < 25, r ≤ 5 and T up to 10^{16}; in a third of the runs one estimate per round fails and takes an arbitrary value. It asserts that every action lies in the cap, that the round sizes fit into T, and regret at most 40 r (DL)^{(2r−2)/(2r−1)} T^{1/(2r−1)}.
- `sim/upper.py` runs the algorithm of Theorem 2 with an idealized mean estimator (error at most ε with probability 1 − δ, arbitrary otherwise) on 300 random and hard instances with K ≤ 50, T ≤ 10⁹ and r ≤ 6, and asserts regret at most 10 K^{1−1/r} T^{1/r} log(TK).

## Lean

`lean/BatchBandits` (Lean 4, Mathlib revision pinned in `lean/lakefile.toml`) checks the counting and arithmetic steps of Theorem 1, of its total variation version, and of Theorems 4 and 5. It reuses `offset_bounds` from `lean/BestArmOne/Scalar.lean`, a copy of the module of the folder [quantum-best-arm-one-round](../quantum-best-arm-one-round/). `lean/axioms.txt` lists the axioms of every theorem; all are `propext`, `Classical.choice` and `Quot.sound`.

`BatchBandits/Refined.lean`, Theorems 1, 4 and 5:

- `card_bad_le_two` and `exists_good_arm_two`: the choice of the planted arm. If the counts sum to at most S and the probabilities to at most P, some arm has count at most 2S/K and probability at most 4P/K.
- `angle_shift_wide`: sin²(π/4 + δ) = 1/2 + Δ for δ = (1/2) arcsin(2Δ), and δ ≤ 1.05Δ for 0 ≤ Δ ≤ 1/4.
- `cos_add_le_mul`: cos(u + v) ≤ cos u · cos v for u, v ≥ 0 with u + v ≤ π/2, the composition of the overlap angles over the rounds.
- `binary_affinity` and `sin_drop`: for P(E′) = sin²α and P′(E′) = sin²β the binary Bhattacharyya coefficient is cos(α − β), and |α − β| ≤ γ gives sin β ≥ sin α − γ.
- `regret_arith_fid`: the final inequality (cK/2)(x − 1)(4/9) p_0 ≥ K x/(365 r^{3/2}) for K ≥ 64, x ≥ 2, p_0 = (0.63 − 4/K)/r and c = 0.37 √p_0/6.3.
- `budget_fits`, `round_cost` and `regret_total` (Theorem 4): the budgets A x^j of rounds 1 to r − 1 sum to at most A x^r for x ≥ 2, round j ≥ 2 costs A x^j · 4A/(A x^{j−1}) = 4Ax, and A x + (r − 1) 4Ax + r ≤ 4rAx + r.
- `cap_quadratic`, `cap_rate` and `cap_grid_end` (Theorem 5): R(D + R) ≥ K with D > 0 and R, K ≥ 0 gives R ≥ min{√(K/2), K/(2D)}; R(D + R) ≥ κR*²/(2r³) with 0 < D ≤ R*, 0 < κ ≤ 1 and r ≥ 1 gives R ≥ κR*/(4r³); and (D (T/D)^{1/n})^n = D^n (T/D), so the last grid point is T. `cap_exponent` is the identity D √((T/D)^{1/r}) = D^{1−1/(2r)} T^{1/(2r)} for the geometric grid.
- Non-vacuity: `exists_good_arm_two_content` gives counts for which one arm violates the count condition, `regret_arith_fid_content` shows that the bound is positive for r = 1, K = 64, x = 2, `budget_fits_content` shows that the budgets do not fit for x = 1, `regret_total_content` shows that the bound of Theorem 4 is below T = A x^r for A = 1, x = 16, r = 2, `cap_quadratic_content` and `cap_rate_content` show that the hypotheses of `cap_quadratic` and `cap_rate` can fail.

`BatchBandits/Steps.lean`, the total variation version:

- `card_mul_le`, `card_bad_le` and `exists_good_arm`: some arm has count at most 4S/K and probability at most 4/K.
- `angle_shift`: as above, with δ ≤ 1.1Δ for 0 ≤ Δ ≤ 1/40.
- `factor_bound`: 1/r − 4/K − 8.8c ≥ 0.53/r for K ≥ 16r and c = 1/(40r).
- `regret_arith` and `grid_identity`: Δ_j (s_j − s_{j−1})/2 · 0.53/r ≥ K x/(302 r²) for x = (T/K)^{1/r} ≥ 2, and K (T/K)^{1/r} = K^{1−1/r} T^{1/r}.
- Non-vacuity: `exists_good_arm_content` and `regret_content` (the bound is positive for r = 1, K = 16, T = 32).

Not formalized: the overlap bound per round and the coarse graining of the Bhattacharyya coefficient to one event in Theorem 1 (and the hybrid bound with its chain rule in the total variation version), the estimators of Theorems 2 and 4, the elimination analysis of Theorems 2 and 4, the information bounds of Theorems 5 and 7, Corollary 6, and the estimator of Theorem 8.

## Use of AI

The results, proofs and scripts were produced with Claude Opus 5.5.

## References

[1] M. Liu, Z. Li, J. C. S. Lui. Quantum multi-armed bandits and linear bandits: lower bounds and algorithms. arXiv:2608.14319, 2026.

[2] H. Li, C. Wang, X. Wang. Quantum best arm identification with limited round of adaptivity: lower bounds and algorithms. NeurIPS 2026, arXiv:2612.05168.

[3] Z. Gao, Y. Han, Z. Ren, Z. Zhou. Batched multi-armed bandits problem. NeurIPS 2019.

[4] M. Liu, Z. Li, J. C. S. Lui. Regret bounds for quantum linear bandits. arXiv:2611.15237, 2026.
