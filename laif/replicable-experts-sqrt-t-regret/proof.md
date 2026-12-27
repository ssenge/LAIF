# Proof: ρ-replicable learning with experts at regret O(√T)

Numbers refer to the reference list of the root README; [665] is the source of the model, [666] of the tournament and the compensating branch.

## 1. Model

Full information, n experts, costs c_t ∈ [0, 1]^n, known T. The action a_t depends on c_1, …, c_(t−1) and a tape R (real-valued, with independent uniform coordinates). Adversarial ρ-replicability: for every product law P = D_1 × … × D_T fixed in advance, with S, S′ ~ P independent and the same R, Pr[for all t: a_t(S, R) = a_t(S′, R)] ≥ 1 − ρ. Regret: worst case over fixed cost sequences, expectation over R. Conventions: ρ ≤ 1; if the width H below exceeds T the learner plays a fixed action and the bound is trivial.

## 2. Two experts

Notation: x_t = c_t(2) − c_t(1) ∈ [−1, 1], S_t = x_1 + … + x_t, A_t = +1 if expert 1 is played, G = Σ_t A_t x_t, so Regret = (|S_T| − E_R G)/2. Pad with zero costs so that T = 2^M (this at most doubles T and does not affect replicability). For a scale a ∈ {0, …, M}, the dyadic windows are I = (kg, (k + 1)g] with g = g_a = T 2^(−a); S_I is the increment of S on I. (·)₊ is the positive part and clip is the projection to [−1, 1].

**Parameters.** β₀ = ρ/4, λ = β₀/(1 − β₀), β = λ/33 (≤ 1/99, with equality at ρ = 1), κ = β², ζ = β/64, L = 8, H = C₁ √T/(ζκρ) with C₁ = 1.3·10⁶, h_j = H(1 + κ)^j, b_j = β h_j (b₀ ≥ 2). For a width h: P_a = ζ h 2^(−a/4), l_a = L 2^(a/8), ν_a(s) = (P_a/l_a) ln(1 + exp(l_a(|s|/P_a − 1))). Then ν_a is convex and 1-Lipschitz, |s| − P_a ≤ ν_a(s) ≤ |s| + ν_a(0), and ν_a′ ≤ (l_a/P_a) ν_a (because x/(1 + x) ≤ ln(1 + x)). Val(I) is the maximum over disjoint dyadic subwindows J of I of Σ ν(S_J).

**Variation clock.** For a start s and width h, c_t = max over disjoint dyadic windows inside (s, t] of Σ ν(S_J) (t > s), c_s = 0. With d_I = Val(I) − Val(left half) − Val(right half) ≥ 0 (d_I = Val(I) for |I| = 1), c_t − c_(t−1) = Σ d_I over windows I ⊂ (s, t] ending at t (c_t is the sum of Val over the maximal dyadic windows in (s, t], and adding t merges them one after the other).

**Relay algorithm.** Epoch j starts at τ_j with width h_j (τ_0 = 0). Its action is +1 iff θ_j < clip(S_(τ_j)/h_j), with θ_j uniform on [−1, 1]; its mean is a_j = clip(S_(τ_j)/h_j). Run the clock from τ_j with width h_j. After each t < T the epoch ends (trigger) if U_t < p_t, where p_t = q(c_t/b_j) · min{1, (c_t − c_(t−1))/b_j} and q(z) = clip(4z − 1) to [0, 1]. All θ_j and U_t are independent and shared by both runs; triggers do not depend on the actions. **Full learner:** with probability β₀ play the compensating rule of 2.3, otherwise the relay.

### 2.1 Facts about the clock (fixed path, one epoch, h = h_j, b = b_j)

(F1) Any (s, t] splits into at most 2 dyadic windows per scale, and 2 Σ_a P_a ≤ 12.6 ζ h ≤ 0.2 b. So |S_t − S_s| ≤ c_t + 0.2b.
(F2) c_t − c_(t−1) ≤ b: in an optimal collection at most one window I contains t, ν(S_I) ≤ |S_I| + ν(0), and by (F1) the clock already has at least |S_I| − 1 − 0.2b from I without t; so the increase is at most 1 + 0.2b + ν(0) ≤ b (b ≥ 2).
(F3) Hence p_t = (c_t − c_(t−1))/b once c_t ≥ b/2. Let X = Σ p over untriggered times: P(X ≥ x) ≤ e^(−x). Before the trigger c ≤ b/2 + bX, and at the end time c_end ≤ b(3/2 + X). So E(c_end/b) ≤ 5/2 and E(c_end/b)² ≤ 29/4, for every fixed path.
(F4) The increment D_j of S over epoch j satisfies |D_j| ≤ b(0.7 + X) + 1 ≤ b(1.2 + X), so E[D_j² | past] ≤ 5.84 b².
(F5) A trigger forces c > b/4. Since ν_a(s) ≤ (|s| − P_a/2)₊ + ν_a(P_a/2) and Σ_a 2^a ν_a(P_a/2) ≤ 0.03 ζ h (a numerical series), the epoch contains disjoint dyadic windows with Σ (|S_J| − P_a/2)₊ ≥ b/8. This holds pathwise.

### 2.2 Reward of the relay on every fixed input

Let w = ζH/(2√T) (large) and π_a = w √T 2^(−a/4) ≤ P_a/2 for all epochs. V_t = max over disjoint dyadic windows in (0, t] of Σ (|S_J| − π_a)₊, F = max{|S_T|, V_T}, Q = F − |S_T|. V is superadditive over adjacent intervals. (R1) For s ≤ t: V_s ≤ |S_t| + Q + 0.1 β H. (Proof: V_T ≥ V_s + |S_T − S_t| − 2 Σ π_a and V_T ≤ |S_T| + Q.)

Let Φ_h(s) = s²/(2h) for |s| ≤ h and |s| − h/2 beyond; it decreases in h, Φ″ ≤ 1/h and Φ_h′ = clip(s/h). So a_j D_j ≥ Φ_(h_j)(S_end) − Φ_(h_j)(S_start) − D_j²/(2h_j). Call epoch j *returning* if |S_t| ≤ h_j for some t ≥ τ_j. For a fixed input this is determined by (τ_j, h_j); epoch 0 is returning. Let j* be the last returning epoch and h* = h_(j*). After epoch j* the walk S never enters [−h_j, h_j], so its sign is fixed (steps are at most 1), a_j equals that sign, and the later reward is exactly |S_T| − |S at the end of j*|. Telescoping over j ≤ j* (Φ decreases when h grows) gives, for the mean over θ, G ≥ |S_T| − h*/2 − Σ_(j≤j*) D_j²/(2h_j). If j ≤ j* is not returning then |S_t| > h_j from τ_j on, Φ_(h_j) is linear along the epoch, and the error term can be dropped, so only returning j count. Although j* looks into the future, "j is returning" is known at τ_j (the input is fixed), so (F4) applies to each such epoch: E Σ ≤ 3β² E Σ_(j returning) h_j ≤ 3β² E Σ_(j≤j*) h_j.

By (F5) and (R1) (with t the return time of j*): Σ_(i<j*) b_i/8 ≤ V_(τ_j*) ≤ h* + Q + 0.1βH. With κ = β²: h* = H + κ Σ_(i<j*) h_i ≤ H + 8β(h* + Q + 0.1βH), so h* ≤ 1.15H + 10βQ. Together,

 E G ≥ |S_T| − 1.1H − 33βQ = |S_T| − λQ − 1.1H. (R2)

### 2.3 The compensating rule

F is coordinatewise convex and 1-Lipschitz. Let Φ_t = E F(x_1, …, x_t, fair signs). Playing with mean p_t = (Φ_t(…, +1) − Φ_t(…, −1))/2 gives, by convexity, G ≥ F(x) − E F(signs) for every input (Cover's rule, as used in [666]). For fair signs E|S_T| ≤ √T, and E V_T ≤ Σ_a 2^a · 2(g_a/π_a) exp(−π_a²/(2g_a)) = √T (2/w) Σ_a 2^(a/4) exp(−w² 2^(a/2)/2) ≤ √T for w ≥ 4. So E G ≥ |S_T| + Q − 2√T. A constant penalty per scale suffices here, and no logarithm appears.

**Regret.** Mixing (1 − β₀)(R2) + β₀(2.3), Q cancels because (1 − β₀)λ = β₀. The regret is at most 0.55H + β₀√T = O(ρ^(−4) √T).

### 2.4 Replication of the relay

Two independent streams x, x′ from one product law, a common tape. Say the runs *agree up to τ_j* if all earlier epochs, triggers and actions coincide; τ_j is then a common stopping time, the clock restarts from fresh data, and given the past the futures are independent copies of a product law and the U_t, t > τ_j, are fresh. We bound the probability that the runs first disagree in epoch j given that they agree up to τ_j. Let K_a = max over windows I of scale a inside (τ_j, T] of |S_I − S′_I|/√g_a, where S, S′ are the increments of the two futures; E K_a ≤ 2√(ln 2 (a + 1)) (sub-Gaussian, 2^a windows). Put ε_a = l_a K_a √g_a/P_a = (L/ζ)(√T/h) K_a 2^(−a/8) and e_a = sup_(a′≥a) ε_(a′).

If e_0 ≤ 1: ν′ ≤ (l/P)ν gives ν(S′_J) = ν(S_J) e^(±ε), and sums and maxima keep this, so Val′(I) = Val(I) e^(±e_a) and c′ = c e^(±e_0). Hence |d_I − d′_I| ≤ 4e_a Val(I) and |c_t − c′_t| ≤ 2e_0 c_t. Windows of one scale are disjoint, so up to the first trigger in either run (c_end denotes the clock value at that time): Σ_t |increment difference| ≤ 4(Σ_a e_a) c_end. As q is 4-Lipschitz, P(triggers differ | streams) ≤ E Σ |p_t − p′_t| ≤ E[4(Σ_a e_a)(c_end/b) + 8 e_0 (c_end/b)²] ≤ 68 Σ_a e_a ≤ 68 Σ_a (a + 1) ε_a. If e_0 > 1 the bound is trivial. Averaging, P(epoch j differs) ≤ 68 · 8 · 1093 √T/(ζ h_j) (the series Σ (a + 1)^(3/2) 2√(ln 2) 2^(−a/8) equals 1093). The new action differs with probability at most E max_t |S_t − S′_t|/(2h_j) ≤ √(2T)/h_j (Doob's inequality). Since h_j is deterministic, Σ_j 1/h_j ≤ (1 + κ)/(κH), so the total is at most 6.1·10⁵ √T/(ζκH) ≤ ρ/2. With the rare branch the failure probability is at most β₀ + (1 − β₀)ρ/2 < ρ. ∎ (Theorem 1)

*Why no logarithm.* (i) The penalties 2^(−a/4) sum to O(1) over the scales, and so does the ratio of noise to penalty 2^(−a/4). (ii) Randomness is spent per unit of realized variation, not per time step or window, so there is no union bound over times. (iii) Each trigger is paid by V, so the widths grow geometrically.

## 3. n experts (Theorem 2)

Let N = 2^⌈log₂ n⌉ ≤ 2n and add experts of cost 1 (never better than the others; when one of them is chosen the learner plays expert 1). Arrange the experts as leaves of a binary tree of depth h = log₂ N. Each internal node v runs the two-expert learner of Section 2 with parameter ρ′ = ρ/N² and its own independent tape R_v; its two "experts" are its children L and R, where a child's cost in round t is the cost c_t(O_child(t)) of the action O_child(t) taken by the child's subtree (a leaf plays its own expert). Node v follows the child that its learner selects, so it outputs a path O_v(t) ∈ {leaves below v}; the learner of v needs only c_s(O_L(s)), c_s(O_R(s)), s < t, which full information provides.

*Regret.* For every fixed cost sequence the costs seen by v's learner do not depend on R_v, so its two-expert regret bound holds: E cost(O_v) ≤ E min{cost(O_L), cost(O_R)} + C ρ′^(−4) √T; by induction E cost(O_root) ≤ min over leaves cost + h · C ρ′^(−4) √T, which is at most C n⁸ log(2n) ρ^(−4) √T up to the constant 2⁸.

*Replicability (modal-path lemma).* Let S, S′ be independent samples of a product law and q_v = Pr[O_v(S) ≠ O_v(S′)] (same tapes). Given the tapes, let m_L, m_R be the modal paths of O_L, O_R. Since Pr[agree] = Σ_p Pr[path = p]² ≤ max_p Pr[path = p], the modal path has probability at least 1 − q_L (on average over the tapes), and similarly for R. On the event E_S = {O_L(S) = m_L, O_R(S) = m_R}, which has probability at least 1 − q_L − q_R, the two cost sequences seen by v's learner equal (c_t(m_L(t)), c_t(m_R(t))), which are functions of the single cost vector c_t of round t; so they form a product law, and the learner of v run on these idealized sequences (the reference runs) agrees in S and S′ with probability at least 1 − ρ′. On E_S ∩ E_(S′) the actual runs equal the reference runs, and equal choices and equal children paths give O_v(S) = O_v(S′). Therefore q_v ≤ ρ′ + 2(q_L + q_R), and by induction on the depth q_root ≤ ρ′(4^h − 1)/3 < ρ′ N² = ρ. ∎ (Theorem 2)
