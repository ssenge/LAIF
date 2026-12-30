# Proofs

## 0. Model

A synapse has a finite set of states with weights w_i in [-1, 1] (w_i = ±1 in [1]). Plasticity events arrive at rate r. Each event is a potentiation (s = +1) with probability p and a depression (s = -1) with probability q = 1 - p, independently. An event moves the state with the stochastic matrix P (potentiation) or D (depression). Put T = pP + qD, let π be a stationary distribution of T, and W = T - I. The memory curve of [1, equation (3)] is

SNR(t) = √N · S(t),  S(t) = 2pq · π (P - D) exp(rtW) w.

As in [1], the correction of the noise term for unbalanced events is left out. Time is measured in units of 1/r, so r = 1. Put c_k = e^{-t} t^k / k!, k ≥ 0, and μ = p - q.

## 1. The bound for every number of states

**Theorem 1.** Let s_0, s_1, ... be independent, +1 with probability p and -1 with probability q. For every synapse with any number of states, S(t) ≤ B(t, p) := E |Σ_k c_k (s_k - μ)|.

*Proof.* Let X_0 have distribution π, let the event e_0 with sign s move X_0 to X_1, and let further independent events lead to X_2, X_3, ... All X_k have distribution π. Then

Cov(s, w(X_{k+1})) = p πPT^k w - q πDT^k w - (p - q) π T^{k+1} w, and πT^{k+1}w = p πPT^k w + q πDT^k w,

so the covariance is 2pq π(P - D)T^k w =: a_k. Since exp(tW) = Σ_k c_k T^k, S(t) = Σ_k c_k a_k.

Fix n and run the stationary chain for n + 1 events, with signs s_n, ..., s_1, s_0 in the order of time (s_0 is the last one) and final state Z. By stationarity, Cov(s_k, w(Z)) = a_k for k ≤ n. Hence

Σ_{k≤n} c_k a_k = E[ w(Z) Σ_{k≤n} c_k (s_k - μ) ] ≤ E |Σ_{k≤n} c_k (s_k - μ)|,

because |w| ≤ 1. Let n → ∞. ∎

**Lemma 2 (the bound is the supremum).** For all t and p, B(t, p) is the supremum of S(t) over all synapses with finitely many states and weights ±1.

*Proof.* Let the state be the string of the signs of the last K events, so there are 2^K states, and let the weight be the sign of Y_K = Σ_{k<K} c_k (s_k - μ) (+1 if Y_K = 0). The stationary distribution is the product distribution. Then a_k = 0 for k ≥ K, and S(t) = E|Y_K|, which tends to B(t, p). ∎

## 2. Early times

**Theorem 3 (balanced events).** Let p = 1/2. For 0 ≤ t ≤ ln 2, S(t) ≤ e^{-t} for every synapse, with equality for the synapse with two states in which each event sets the weight to its sign. For every t > ln 2 there is a synapse with finitely many states and S(t) > e^{-t}.

*Proof.* Here c_0 = e^{-t} and Σ_{k≥1} c_k = 1 - e^{-t}. Let R = Σ_{k≥1} c_k s_k, so |R| ≤ 1 - c_0. If c_0 ≥ 1/2, then |R| ≤ c_0, so s_0 (c_0 s_0 + R) ≥ 0 and |c_0 s_0 + R| = c_0 + s_0 R. The expectation is c_0, since s_0 and R are independent and E R = 0. So B(t, 1/2) = e^{-t}, and Theorem 1 gives the bound. For the synapse with two states, a_0 = Var(s_0) = 1 and a_k = 0 for k ≥ 1, so S(t) = e^{-t}. For M > 2 states, let every potentiation lead to state 2 and every depression to state 1, with weights -1 in state 1 and 1 in state 2. The other states have stationary probability 0, so S(t) = e^{-t} again.

If c_0 < 1/2, then |c_0 s_0 + R| ≥ c_0 + s_0 R always, and the inequality is strict with positive probability: if s_0 = 1 and s_k = -1 for 1 ≤ k ≤ K with K large, then c_0 + R < 0. So B(t, 1/2) > e^{-t}, and Lemma 2 gives the synapse. ∎

**Theorem 4 (any balance).** For every p and 0 ≤ t ≤ ln(27/16) = 0.523..., S(t) ≤ e^{-t}. For p = 2/3 there is a synapse with three states and S(t) = (16/27)(1 + t) e^{-t}, which exceeds e^{-t} for every t > 11/16.

*Proof.* By symmetry (exchange the two signs) let q ≤ 1/2. Put σ = 1 - c_0; since 16/27 > 1/2, σ < 1/2. Let D_k = 1 if s_k = -1 and 0 otherwise, so s_k - μ = 2(q - D_k). With V = Σ_{k≥1} c_k D_k, which lies in [0, σ] and has mean qσ, the sum in Theorem 1 is Y = 2(q - c_0 D_0 - V), as Σ c_k = 1. Its mean is 0, so B = E|Y| = 2 E Y⁺ = 4 E(q - c_0 D_0 - V)⁺. If D_0 = 1, then q - c_0 - V ≤ 1/2 - c_0 < 0. If D_0 = 0, which has probability p, then

E(q - V)⁺ = q - qσ + E(V - q)⁺.

If q ≥ σ, the last term is 0 and B = 4pq c_0 ≤ c_0. If q < σ, convexity on [0, σ] gives (V - q)⁺ ≤ (V/σ)(σ - q), with mean at most q(σ - q). Then B ≤ 4pq(1 - σ + σ - q) = 4p²q ≤ 16/27 ≤ e^{-t}.

For the second part, let a potentiation move state 1 to 2, 2 to 3 and 3 to 3, let a depression move every state to 1, and let the weights be (-1, -1, 1). The weight is 2 A_0 A_1 - 1, where A_k = 1 if s_k = 1 and 0 otherwise. So a_0 = a_1 = Cov(s_0, 2A_0A_1) = 4 p²q = 16/27, and a_k = 0 for k ≥ 2. ∎

## 3. All times

**Theorem 5.** For every synapse and every t ≥ 0,

S(t) ≤ ( 4pq Σ_k c_k² )^{1/2} ≤ ( e^{-2t} I_0(2t) )^{1/2},

with the modified Bessel function I_0. The right side is (1 + o(1)) (4πt)^{-1/4} for t → ∞. For p = 1/2, the supremum over all synapses is (1 + o(1)) (2/π)^{1/2} (4πt)^{-1/4}.

*Proof.* By Theorem 1 and the Cauchy-Schwarz inequality, S(t)² ≤ Var(Σ c_k s_k) = 4pq Σ c_k², and Σ_k t^{2k}/(k!)² = I_0(2t). The asymptotic form of I_0 gives the second statement. For p = 1/2, max_k c_k is O(t^{-1/2}), which is o((Σ c_k²)^{1/2}), so the normalized sum converges in distribution to a standard normal variable by the central limit theorem (Lindeberg's condition holds, since the terms are bounded by max c_k). Its second moments are 1, so the first absolute moments converge to (2/π)^{1/2}. Lemma 2 gives the supremum. ∎

**Corollary 6 (comparison with the envelope of [1]).** The envelope E_M(t) of [1] is e^{-t/(M-1)} for t ≤ M - 1 and (M - 1)/(et) for t ≥ M - 1. Let β(t) = (e^{-2t} I_0(2t))^{1/2}. Together with the envelope of [1], the minimum of E_M and β is an upper bound on S(t) for M states. For every M ≥ 6, β(t) < E_M(t) for all 0 < t ≤ M - 1. For every ε > 0 and all large M, β(t) < E_M(t) for all 0 < t ≤ (1 - ε) (4π)^{1/3} e^{-4/3} M^{4/3}.

*Proof.* Since I_0(2t) = (1/π) ∫_0^π e^{2t cos θ} dθ, β(t)² is the average of e^{-2t(1 - cos θ)} over θ, so ln β is strictly convex, with ln β(0) = 0, and β is strictly decreasing. A strictly convex function that is 0 at 0 and at most -1 at t = M - 1 lies strictly below the line -t/(M - 1) for 0 < t < M - 1. So for the first statement it suffices that β(M - 1) < e^{-1}. This holds for M = 6, as β(5) = 0.3575... < 0.3678, and for larger M by monotonicity. For t ≥ M - 1 the inequality β(t) < (M - 1)/(et) says t β(t) < (M - 1)/e. By Theorem 5, t β(t) = (1 + o(1)) (4π)^{-1/4} t^{3/4}, uniformly in t ≥ M - 1 as M → ∞, and the second statement follows. ∎

## 4. A given number of states

**Theorem 7 (upper bound with M states).** For every synapse with M ≥ 2 states and every t > 0,

S(t) ≤ ( 2 ln M · (1 - e^{-t})/t )^{1/2} ≤ (2 ln M / t)^{1/2}.

More precisely, |a_k| ≤ (2 ln M/(k + 1))^{1/2} for all k ≥ 0.

*Proof.* Take the stationary chain of the proof of Theorem 1, with last events ..., s_1, s_0 and final state Z. Let I_k = I(s_k; Z) be the mutual information in nats. It depends only on k: it is the information between an event and the state k + 1 events after the state in which it arrives.

(i) I_{k+1} ≤ I_k. Given the state right after the event s_{k+1} and the k events that follow it, one more event moves the state by a step that is independent of s_{k+1}. So s_{k+1} → (state k events later) → (state k + 1 events later) is a Markov chain, and the data processing inequality applies.

(ii) Σ_{j≤k} I_j ≤ ln M. The events s_0, ..., s_k are independent, so Σ_{j≤k} I(s_j; Z) ≤ I(s_0, ..., s_k; Z) ≤ H(Z) ≤ ln M.

By (i) and (ii), I_k ≤ ln M/(k + 1). Next, a_k = Cov(s_k, w(Z)) = E[ w(Z) (E[s_k | Z] - μ) ], so |a_k| ≤ E|E[s_k | Z] - μ|. This is the L¹ distance between the joint law of (s_k, Z) and the product of its marginals, since for each value z both signs contribute |P(s_k = 1 | z) - p|. By Pinsker's inequality it is at most (2 I_k)^{1/2}. This proves the bound on a_k.

Let K be a Poisson variable with mean t. Then S(t) = E a_K ≤ (2 ln M)^{1/2} E (K + 1)^{-1/2} ≤ (2 ln M)^{1/2} (E 1/(K + 1))^{1/2} by Jensen's inequality, and E 1/(K + 1) = (1 - e^{-t})/t. ∎

**Corollary 8 (envelope and lifetime).** (a) The bound of Theorem 7 is below (M - 1)/(et) for every t < (M - 1)²/(2e² ln M). For M ≥ 62 this range contains times t ≥ M - 1, and there S(t) is at most e(2t ln M)^{1/2}/(M - 1) times the envelope of [1]. So for large M the envelope is not tight up to a constant factor at times M - 1 ≤ t = o(M²/ln M). (b) If SNR(t) ≥ 1, then rt ≤ 2 N ln M.

*Proof.* (a) (2 ln M/t)^{1/2} < (M - 1)/(et) is equivalent to t < (M - 1)²/(2e² ln M), and (M - 1)²/(2e² ln M) > M - 1 is equivalent to M - 1 > 2e² ln M, which holds from M = 62 on. The factor is the quotient of the two bounds. (b) 1 ≤ √N (2 ln M/t)^{1/2}. ∎

**Theorem 9 (random walk).** Let p = 1/2 and t ≥ 1. For every M ≥ 2⌈(32t)^{1/2}⌉ there is a synapse with M states and S(t) ≥ 1/(4(32t)^{1/2} + 4).

*Proof.* Let m = 2⌈(32t)^{1/2}⌉, so m² ≥ 128 t. The states are 1, ..., m; a potentiation moves i to min(i + 1, m), a depression to max(i - 1, 1), and the weight is -1 for i ≤ m/2 and 1 for i > m/2. The uniform distribution is stationary. In the vector π(P - D) the entry of state m is 2/m, that of state 1 is -2/m, and all others are 0. So a_k = (1/2)(2/m)(u_k(m) - u_k(1)) with u_k(i) = E[w(X_k) | X_0 = i], and u_k(1) = -u_k(m) by symmetry. So a_k = (2/m) u_k(m), which is nonnegative, since the walks from m and from 1 driven by the same events keep their order. For k ≤ m²/64, a walk from m that is at or below m/2 after k steps has crossed a distance m/2, so the free walk with the same events has a range of at least m/2, and its absolute value has reached m/4. By Kolmogorov's inequality this has probability at most 16k/m² ≤ 1/4. So u_k(m) ≥ 1/2 and a_k ≥ 1/m. For a Poisson variable K with mean t, P(K > m²/64) ≤ 64t/m² ≤ 1/2. So S(t) = E a_K ≥ 1/(2m) ≥ 1/(4((32t)^{1/2} + 1)). More states can be added with stationary probability 0. ∎

**Theorem 10 (a random walk read out through a delay line).** Let p = 1/2, t ≥ 16 and M ≥ 60 · 2^{3/2} · t^{1/2}. There is a synapse with M states and

S(t) ≥ (1/31) ( min( ln(M/(60 t^{1/2})), t^{1/2}/4 ) / t )^{1/2}.

*Proof.* *Construction.* Let b ≥ 1 be an integer with b + 1 ≤ t^{1/2}/2. Put Λ = t/(b + 1), R = 4b, h = R/Λ = 4b(b + 1)/t and m = 2⌈4(3Λ + 1)^{1/2}⌉. Then h < 4(b + 1)²/t ≤ 1. The state is (X, f, β_1, ..., β_b) with X in {1, ..., m}, f in {0, ..., R - 1} and β_i = ±1. At an event with sign s, X moves to X + s, kept in {1, ..., m}. With probability h, independently of everything else, there is a tick, and f becomes f + 1 mod R. If this brings f back to 0, there is a shift: β_b takes the value of β_{b-1}, ..., β_2 that of β_1, and β_1 becomes v(X), with the new position X, where v(X) = 1 for X > m/2 and -1 otherwise. The weight is β_b. The tick does not depend on the sign, so this is a pair of stochastic matrices. For the stationary law, run the machine on a two-sided sequence of independent signs and ticks, with X and f uniform.

*Step 1.* The newest event has age 0, and s_k is the sign of the event of age k. Let τ be the age of the event with the b-th last shift. Let A_i be the coefficient a_i of the random walk of Theorem 9 with m states, and A_i = 0 for i < 0. Then S(t) = E A_{K-τ}, where K is Poisson with mean t and independent of τ. Indeed the weight is v(X) taken just after the event of age τ, and the ticks and phases are independent of the signs and of X. Given τ = j, the covariance of s_k with the weight is A_{k-j} for k ≥ j, and 0 for k < j, since then the sample was taken before s_k arrived. The conditional mean of s_k is 0, so a_k = E A_{k-τ}.

*Step 2.* By the proof of Theorem 9, A_i ≥ 0 for all i and A_i ≥ 1/m for 0 ≤ i ≤ m²/64, and m²/64 ≥ 3Λ + 1.

*Step 3.* P(1 ≤ K - τ ≤ 3Λ + 1) ≥ 1/2. The phase f is the number of ticks since the last shift, so the b-th last shift is the J-th last tick with J = (b - 1)R + f + 1. The phase n events ago is uniform and independent of the ticks since then, so f is uniform and independent of these ticks, for every n. Hence, given f, τ + 1 is a sum of J independent geometric variables with mean 1/h and variance at most 1/h². Its mean J/h = JΛ/R lies in [(b - 1)Λ, bΛ]. As t = (b + 1)Λ, the mean of K - τ given f is t + 1 - J/h and lies in [Λ + 1, 2Λ + 1]. The variance is at most t + J/h² ≤ t + bRΛ²/R² = t + Λ²/4. By Chebyshev's inequality K - τ differs from its mean by more than Λ with probability at most t/Λ² + 1/4 = (b + 1)²/t + 1/4 ≤ 1/2.

*Step 4.* So S(t) ≥ 1/(2m). Since Λ ≥ 2t^{1/2} ≥ 8, we have 3Λ + 1 ≤ (25/8)Λ and m ≤ 8(3Λ + 1)^{1/2} + 2 ≤ 15Λ^{1/2}. This gives S(t) ≥ (1/30)((b + 1)/t)^{1/2}, with m R 2^b ≤ 15(t/(b + 1))^{1/2} · 4b · 2^b ≤ 60 t^{1/2} 2^{3b/2} states.

*Choice of b.* Put A = M/(60 t^{1/2}) ≥ 2^{3/2} and b = min(⌊(2/3) log_2 A⌋, ⌊t^{1/2}/2⌋ - 1). Then b ≥ 1, b + 1 ≤ t^{1/2}/2, and at most M states are used; more states can be added with stationary probability 0. If the first term is the minimum, b + 1 ≥ (2/3) log_2 A ≥ 0.96 ln A. If the second is, b + 1 = ⌊t^{1/2}/2⌋ ≥ t^{1/2}/4. So b + 1 ≥ 0.96 min(ln A, t^{1/2}/4), and 0.96^{1/2}/30 ≥ 1/31. ∎

**Corollary 11 (order of the maximum).** Let S_M(t) be the supremum of S(t) over all synapses with M states and all p. Let ε > 0, t ≥ max(16, 60^{2/ε}) and M ≥ t^{1/2+ε}. Then

(1/31) ( min( (ε/(1 + 2ε)) ln M, t^{1/2}/4 ) / t )^{1/2} ≤ S_M(t) ≤ min( (2 ln M/t)^{1/2}, (e^{-2t} I_0(2t))^{1/2} ).

So for every fixed ε > 0, S_M(t) is min((ln M/t)^{1/2}, t^{-1/4}) up to constant factors that depend only on ε. For t ≥ 1 and all M ≥ 2⌈(32t)^{1/2}⌉, S_M(t) lies between c t^{-1/2} and (2 ln M/t)^{1/2}, with an absolute constant c > 0.

*Proof.* The upper bounds are Theorems 5 and 7, and the last lower bound is Theorem 9. From M ≥ t^{1/2+ε} we get (1/2) ln t ≤ ln M/(1 + 2ε), so ln(M/(60t^{1/2})) ≥ (2ε/(1 + 2ε)) ln M - ln 60. Since ln M ≥ ((1 + 2ε)/2) ln t ≥ ((1 + 2ε)/ε) ln 60, this is at least (ε/(1 + 2ε)) ln M, and it is also at least ln 60 > (3/2) ln 2. So Theorem 10 applies. ∎
