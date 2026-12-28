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

*Proof.* Since I_0(2t) = (1/π) ∫_0^π e^{2t cos θ} dθ, β(t)² is the average of e^{-2t(1 - cos θ)} over θ, so ln β is strictly convex, with ln β(0) = 0, and β is strictly decreasing. A strictly convex function that is 0 at 0 and at most -1 at t = M - 1 lies strictly below the line -t/(M - 1) for 0 < t < M - 1. So for the first statement it suffices that β(M - 1) < e^{-1}. This holds for M = 6, as β(5) = 0.3576 < 0.3678, and for larger M by monotonicity. For t ≥ M - 1 the inequality β(t) < (M - 1)/(et) says t β(t) < (M - 1)/e. By Theorem 5, t β(t) = (1 + o(1)) (4π)^{-1/4} t^{3/4}, uniformly in t ≥ M - 1 as M → ∞, and the second statement follows. ∎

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

**Theorem 10 (many states).** Let p = 1/2, t ≥ 49 and M ≥ 16 t⁴. There is a synapse with M states and

S(t) ≥ (1/8) (b/t)^{1/2},  b = min( ⌊(log_2 M)/2⌋, ⌊t^{1/2}/7⌋ ) ≥ 1.

*Proof.* Let L be odd. The state holds a phase f in {0, ..., L - 1}, the number of potentiations among the last f events, and b bits. Every event advances the phase. When L events are complete, the majority sign of these L events is written into the first bit, the other bits move on by one place, the last one is dropped, and phase and counter are reset. The weight is the sign in the last bit. There are at most L(L + 1)/2 · 2^b ≤ L² 2^b states. In the stationary law the phase is uniform and independent of the signs of the events. Call the newest event the one of age 0. In phase f, the last bit is the majority of the events with ages (b - 1)L + f, ..., bL + f - 1. The covariance of the majority of L signs with one of them is g = 2^{-(L-1)} C(L - 1, (L - 1)/2) ≥ (2L)^{-1/2}. So a_k ≥ 0 for all k, and a_k = g (L - |d|)/L for k = bL - 1 + d with |d| < L. For |d| ≤ L/2 this is at least g/2.

Choose L as an odd integer with |L - (t + 1)/b| ≤ 1. Since b ≤ t^{1/2}/7 and t ≥ 49, L ≥ 7t^{1/2} - 1 ≥ 6t^{1/2}, so L² ≥ 32t and |bL - 1 - t| ≤ b ≤ L/4. By Chebyshev's inequality |K - t| ≤ L/4 has probability at least 1 - 16t/L² ≥ 1/2. So S(t) = E a_K ≥ g/4 ≥ (1/4)(2L)^{-1/2}. Also L ≤ (t + 1)/b + 1 ≤ 2t/b, so S(t) ≥ (1/4)(b/(4t))^{1/2} = (1/8)(b/t)^{1/2}. The number of states is at most L² 2^b ≤ 4t² 2^b ≤ M^{1/2} M^{1/2} = M. More states can be added with stationary probability 0. ∎

**Corollary 11 (order of the maximum).** Let S_M(t) be the supremum of S(t) over all synapses with M states and all p.

- For t ≥ 49 and M ≥ 16t⁴, S_M(t) is min((ln M)^{1/2} t^{-1/2}, t^{-1/4}) up to constant factors.
- For t ≥ 1 and 2⌈(32t)^{1/2}⌉ ≤ M ≤ 16t⁴, S_M(t) lies between c t^{-1/2} and (2 ln M)^{1/2} t^{-1/2}, with an absolute constant c > 0.
- For 1 ≤ t < 49 and M > 16t⁴, S_M(t) lies between positive constants if M ≥ 2⌈(32t)^{1/2}⌉.

*Proof.* Upper bounds: Theorems 5 and 7. Lower bounds: Theorems 9 and 10. In Theorem 10, ⌊(log_2 M)/2⌋ ≥ (log_2 M)/4 and ⌊t^{1/2}/7⌋ ≥ t^{1/2}/14. ∎
