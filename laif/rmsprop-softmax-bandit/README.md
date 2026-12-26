# RMSProp converges linearly on the softmax bandit problem with exact gradients, for every step size

Written 26 Dec 2026.

A softmax policy over K arms with known rewards is trained with exact gradients. RMSProp reaches the best expected reward at a linear rate, for every fixed step size and every averaging parameter β < 1. The expected reward never decreases and the total probability of the best arms never decreases. For the uniform start the contraction factor is at most max{1 − (1 − e^(−η/3))/K, √((1 + β)/2)}, which depends on the number of arms, the step size and β, and not on the gaps between the rewards; the gaps enter only through f₁ in the step count. This proves the RMSProp half of a conjecture stated in [1]. For Adam, two results show what can and cannot be carried over.

| Steps to suboptimality ε, exact gradients, uniform start | Previous best bound | Here |
|---|---|---|
| Gradient ascent, constant step | O(1/ε) [2] | not treated |
| Normalized gradient ascent, step size 1/6 | 1 + 12K log(f₁/ε) [3] | not treated |
| Sign descent | O(log(1/ε)), step size at most a constant [1] | 1 + K log(f₁/ε)/(1 − e^(−2η)), every step size η |
| RMSProp | none known; linear rate conjectured in [1] | 1 + log(f₁/ε)/min{(1 − e^(−η/3))/K, (1 − β)/4}, every step size η |
| Adam, two arms | none known; linear rate conjectured in [1] | linear rate if β₁ ≤ β₂ and η < √(1−β₂) log(1/β₂)/4 (for β₂ = 0.999: η < 7.9·10⁻⁶) |

## Setting

Let r₁, …, r_K be rewards that are not all equal, r* their maximum, Δ_a = r* − r_a ≥ 0, and B = {a : Δ_a = 0} the set of best arms. For θ in R^K put π = softmax(θ), f(θ) = r* − Σ_a π_a r_a = Σ_a π_a Δ_a and P_B = Σ_{a∈B} π_a. The gradient of f has entries g_a = π_a(Δ_a − f). All methods have the form θ_{t+1} = θ_t − η d_t with a fixed η > 0, coordinate by coordinate.

- **RMSProp:** d_t = g_t/√v_t, v_t = βv_{t−1} + (1 − β)g_t², v₀ = 0, 0 ≤ β < 1. For β = 0 this is sign descent.
- **Adam as in [1]:** d_t = m_t/√v_t with m₁ = g₁, m_t = β₁m_{t−1} + (1 − β₁)g_t for t ≥ 2, and v_t = β₂v_{t−1} + (1 − β₂)g_t², v₀ = 0. There is no bias correction. This is the recursion of [1] with m₀ = g₁. The explicit sum printed next to it in [1] would give m₁ = (1 − β₁)g₁ instead; Theorems 2 and 4 are for m₀ = g₁.

A coordinate whose gradients have all been zero so far has d = 0. Write f_t = f(θ_t), and P_B(t), π_a(t) in the same way.

## Results

**Theorem 1 (RMSProp).** Let η > 0, 0 ≤ β < 1, let θ₁ be any start and p₀ = P_B(1). Then f_t is non-increasing, P_B(t) is non-decreasing, and

f_T ≤ λ^(T−1) f₁ with λ = max{1 − p₀(1 − e^(−η/3)), √((1 + β)/2)} < 1.

For the uniform start, p₀ = |B|/K ≥ 1/K. For sign descent (β = 0) the sharper bound f_{t+1} ≤ (1 − (1 − e^(−2η))P_B(t)) f_t holds.

**Theorem 2 (Adam, two arms).** Let K = 2, Δ > 0 the reward gap and θ₁ = 0. For all η > 0, 0 ≤ β₁ < 1 and 0 < β₂ < 1 the best arm has probability at least 1/2 at all times. If β₁ ≤ β₂ and 4η/√(1 − β₂) < log(1/β₂), then f_T ≤ Δ exp(−2η√q (T − 1)) with q = (1 − β₂e^(4η/√(1−β₂)))/(1 − β₂) > 0. The condition on η is equivalent to η < √(1 − β₂) log(1/β₂)/4.

**Theorem 3 (a constant in the denominator).** If √v_t is replaced by √v_t + δ or √(v_t + δ) with a fixed δ > 0, then for no start, no η > 0 and no β₁, β₂ in [0, 1) do constants C and ρ < 1 exist with f_t ≤ Cρ^t for all t. This includes RMSProp (β₁ = 0).

**Theorem 4 (Adam, four arms; computer-assisted).** Take rewards (1, 0.92, 0.83, 0.55), η = 1, β₁ = 0.99, β₂ = 0.999 and θ₁ = 0. For Adam as in [1] with m₀ = g₁, the probability of the best arm at t = 3 is below 0.00907, for 10 ≤ t ≤ 600 this probability is below 2·10⁻¹⁶, f_{t+1} > f_t for 4 ≤ t < 600, and 0.0799 < f_t < 0.08 for 10 ≤ t ≤ 600.

The step from the general theory to the softmax problem in [1] uses that the probability of the best arm stays at least 1/K. Theorem 1 shows that RMSProp has this property. Theorem 4 shows that this property fails for Adam with m₀ = g₁ on one instance, with η = 1, β₁ = 0.99 and β₂ = 0.999. So a linear rate for Adam needs a condition on the parameters, such as a small step size, or a different argument.

## Proofs

**Lemma 1.** Let θ′ = θ + s with s_a ≥ 0 whenever Δ_a < f(θ) and s_a ≤ 0 whenever Δ_a > f(θ). Then f(θ′) ≤ f(θ).

*Proof.* With Z = Σ_a π_a e^(s_a) we have f(θ′) − f(θ) = Z⁻¹ Σ_a π_a e^(s_a)(Δ_a − f). In each term e^(s_a)(Δ_a − f) ≤ Δ_a − f, by the sign of s_a. The sum Σ_a π_a(Δ_a − f) is zero. ∎

An RMSProp step satisfies the hypothesis, since −d_t has the sign of f_t − Δ_a in coordinate a. So f_t is non-increasing.

**Lemma 2.** Let u_a(t) = η|d_{t,a}|. For RMSProp and all t:

(a) the ratios π_a(t)/π_b(t) of best arms a, b ∈ B do not depend on t, and u_a(t) has a common value u_B(t) for a ∈ B;

(b) u_b(t) ≤ u_B(t) for every arm b with Δ_b < f_t;

(c) π_b(t)/π_a(t) is non-increasing in t for b ∉ B and a ∈ B.

*Proof.* Induction on t. Assume that (a) and (c) hold for the ratios up to time t.

(a) For a, b ∈ B and s ≤ t we have g_a(s) = −π_a(s)f_s and g_b(s) = −π_b(s)f_s, so g_a(s) = κg_b(s) with κ independent of s. Then v_a(t) = κ²v_b(t) and d_{t,a} = d_{t,b}. Both coordinates move by the same amount, and the ratio at time t + 1 is the same.

(b) Let a ∈ B and Δ_b < f_t. If b ∈ B, use (a). Otherwise, for s ≤ t, f_s ≥ f_t > Δ_b and g_b(s)² = c_s g_a(s)² with c_s = (π_b(s)/π_a(s))²(1 − Δ_b/f_s)². The first factor is non-increasing in s by (c). The second factor is non-increasing because f_s is non-increasing and 1 − Δ_b/f_s > 0. So c_s ≥ c_t for s ≤ t, hence v_b(t) ≥ c_t v_a(t) and d_{t,b}² = c_t g_a(t)²/v_b(t) ≤ g_a(t)²/v_a(t) = d_{t,a}².

(c) at time t + 1. The coordinate a ∈ B increases by u_B(t). A coordinate b with Δ_b < f_t increases by u_b(t) ≤ u_B(t). Every other coordinate does not increase. So π_b/π_a does not increase. ∎

By (a) and (c), P_B(t) = 1/(1 + Σ_{b∉B} π_b(t)/P_B(t)) is non-decreasing.

*Proof of Theorem 1.* Consider one step and let u = u_B(t). Each increment satisfies s_a ≤ u by Lemma 2, so Z ≤ e^u. In the sum of Lemma 1 all terms are at most π_a(Δ_a − f_t), and for a ∈ B the term equals −π_a e^u f_t. Therefore

f_{t+1} − f_t ≤ −Z⁻¹ P_B(t) f_t (e^u − 1) ≤ −(1 − e^(−u)) P_B(t) f_t. (1)

Put F_t² = (1 − β)Σ_{s≤t} β^(t−s) f_s². For a ∈ B the share π_a(s)/P_B(s) is constant in s, and P_B(s) ≤ P_B(t) for s ≤ t. Hence v_a(t) ≤ π_a(t)² F_t² and u_B(t) ≥ ηw_t with w_t = f_t/F_t. With P_B(t) ≥ p₀, (1) gives f_{t+1} ≤ (1 − p₀(1 − e^(−ηw_t))) f_t.

Let w₀ = 1/√2, Γ_t = max{f_t, w₀F_t} and λ₀ = √((1 + β)/2) ≥ 1/√2. Since f_{t+1} ≤ f_t, F_{t+1}² ≤ βF_t² + (1 − β)f_t². We show Γ_{t+1} ≤ λΓ_t.

- If w_t ≥ w₀, then Γ_t = f_t and F_t² ≤ 2f_t². So w₀²F_{t+1}² ≤ (β + (1 − β)/2)f_t² = λ₀²Γ_t², and f_{t+1} ≤ (1 − p₀(1 − e^(−η/3)))Γ_t.
- If w₀/2 ≤ w_t < w₀, then Γ_t = w₀F_t > f_t. So F_{t+1}² ≤ (β + (1 − β)/2)F_t², which gives w₀F_{t+1} ≤ λ₀Γ_t. Since w₀/2 > 1/3, f_{t+1} ≤ (1 − p₀(1 − e^(−η/3)))Γ_t.
- If w_t < w₀/2, then again w₀F_{t+1} ≤ λ₀Γ_t, and f_{t+1} ≤ f_t < (w₀/2)F_t = Γ_t/2 ≤ λ₀Γ_t.

Moreover Γ₁ = f₁, because F₁² = (1 − β)f₁². So f_T ≤ Γ_T ≤ λ^(T−1)f₁.

The step count in the table follows from log(1/λ) ≥ min{p₀(1 − e^(−η/3)), (1 − β)/4}, where log(1/λ₀) = −½ log(1 − (1 − β)/2) ≥ (1 − β)/4.

For β = 0 every increment is η, 0 or −η. Let A = Σ_{Δ_a<f} π_a(f − Δ_a) = Σ_{Δ_a>f} π_a(Δ_a − f). Then f_{t+1} − f_t = −(e^η − e^(−η))A/Z with Z ≤ e^η and A ≥ P_B f_t, which is the sharper bound. ∎

*Proof of Theorem 2.* Let arm 1 be the best arm and x_t = θ_{t,1} − θ_{t,2}, so x₁ = 0. The two gradient entries are −Δs(x_t) and Δs(x_t) with s(x) = 1/(4cosh²(x/2)). So the two values of v_t agree, and the entries of m_t are −|m_t| and |m_t|, since m_t is a combination of g₁, …, g_t with non-negative weights. Hence x_{t+1} − x_t = 2ηD_t with D_t = |m_t|/√v_t ≥ 0. So x_t ≥ 0 and the best arm has probability at least 1/2.

Now let β₁ ≤ β₂. The weights of m_t sum to 1 and |g_s| is non-increasing in s, because s(x) decreases for x ≥ 0. So |m_t| ≥ |g_t| and D_t ≥ √q_t with q_t = g_t²/v_t. The weight of g_s in m_t is at most β₁^(t−s) ≤ β₂^(t−s), so by Cauchy–Schwarz, m_t² ≤ Σ_s β₂^(t−s)g_s² = v_t/(1 − β₂) and D_t ≤ D := 1/√(1 − β₂).

For x, h ≥ 0 we have s(x + h) ≥ e^(−h)s(x), since the logarithmic derivative of s is −tanh(x/2) ≥ −1. So R_t = (g_t/g_{t−1})² ≥ e^(−4ηD). From v_t = β₂v_{t−1} + (1 − β₂)g_t² we get q_t = A_t/(1 + (1 − β₂)A_t) with A_t = R_t q_{t−1}/β₂. The right side increases with A_t. With c = e^(−4ηD)/β₂ > 1 the map q ↦ cq/(1 + (1 − β₂)cq) is increasing and has the positive fixed point (c − 1)/((1 − β₂)c) = q. Since q₁ = 1/(1 − β₂) > q, induction gives q_t ≥ q for all t. So x_T ≥ 2η√q (T − 1), and f_T = Δ/(1 + e^(x_T)) ≤ Δe^(−x_T). ∎

*Proof of Theorem 3.* Every gradient entry satisfies |g_a| ≤ π_aΔ_a + π_a f ≤ 2f. Suppose f_t ≤ Cρ^t with ρ < 1. The weights of m_t are at most β₁^(t−s), so |m_t| ≤ C′σ^t for any σ with max{ρ, β₁} < σ < 1. The denominator is at least min{δ, √δ}, so the steps θ_{t+1} − θ_t are summable and θ_t converges to a finite point θ_∞. By continuity f(θ_∞) = 0. But f > 0 at every finite point, because every arm has positive probability and the rewards are not all equal. ∎

*Theorem 4* is checked by [`sim/check.py`](sim/check.py). It runs the recursion in interval arithmetic with 800 digits from exact rational inputs and asserts each inequality for the resulting intervals.

## Scope

- Gradients are exact, the rewards are known and the problem has a single state. The denominator has no added constant in Theorems 1, 2 and 4. Theorem 3 shows that adding a positive constant rules out a linear rate at all times.
- Theorem 4 concerns one instance, a finite number of steps and the start m₁ = g₁ without bias correction. It does not show that Adam fails to converge, and it says nothing about Adam with bias correction.
- For Adam with three or more arms no linear rate is proved here.
- The proofs are written out in full and are not formalized in Lean.

## Use of AI

The proofs and the script were developed with the help of Claude (Anthropic).

## References

[1] Convergence of Steepest Descent and Adam under Non-Uniform Smoothness. ICML 2026, arXiv:2605.30648.

[2] On the Global Convergence Rates of Softmax Policy Gradient Methods. ICML 2020, arXiv:2005.06392.

[3] Leveraging Non-uniformity in First-order Non-convex Optimization. ICML 2021, PMLR 139.
