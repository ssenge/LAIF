# Proofs

Numbers in square brackets refer to the reference list of the [README](../README.md).

## 0. Setting

For v < 1, with noise a > 0, coupling b > 0 and external input h(t),

p_t + ((h(t) − v + bN(t)) p)_v = a p_vv + N(t) δ_0, p(t, 1) = 0, N(t) = −a p_v(t, 1−), p(0, ·) = p0. (1)

The density p0 is as in [1, Assumption 1]: a continuous probability density on (−∞, 1], C¹ on (−∞, 0] and [0, 1], with p0(1) = 0 and p0, p0' → 0 at −∞. The input h is bounded and piecewise continuous, and it is fixed in advance: it may depend on p0, a, b, but it is not a feedback of the observed activity. Solutions are classical in the sense of [1, Definition 1], restarted at the jumps of h. T* denotes the maximal time of existence. **Blow-up** means T* < ∞, and **global** means T* = ∞. "Finite moment" means ∫ |v| p0 < ∞.

Notation: P(t, v) = ∫_v^1 p, P0 = P(0, ·), η(v) = min(1, 1 − v), Rf = −f_v(1−), D_t = a∂_vv + (v − h − bN)∂_v.

**Lemma 0 (local theory).** There is a unique maximal solution. p and N are continuous, p(t) satisfies the assumption on the datum again for every t < T*, and if T* < ∞ then lim sup_{t→T*} N(t) = ∞. A finite first moment stays bounded on compact time intervals.

*Proof.* For constant h this is recalled in [1, Section 1.2 and Lemma 2.3]. For h(t) put τ = a(e^{2t} − 1)/2, α = e^{−t}, x = e^t v − ∫_0^t e^r (h + bN) dr, u = αp and M = α²N/a. Then u_τ = u_xx + M δ_{s1} on x < s, u(s) = 0, M = −u_x(s−), with s1 = s − 1/α and

s(τ) = 1 + ∫_0^τ [α(1 − h)/a − bM/α] dη.

So h enters only through the Lipschitz curve s. With the heat kernel G, the jump relation on s gives the equivalent equation

M(τ)/2 = −∫ G(s(τ), τ; ξ, 0) p0'(ξ) dξ + ∫_0^τ M(η) [G_x(s(τ), τ; s(η), η) − G_x(s(τ), τ; s1(η), η)] dη.

On {|M| ≤ m}, m = 2|p0'|_∞ + 1, the first kernel is at most C(τ − η)^{−1/2}, and the second is bounded for small τ, since then s(τ) − s1(η) ≥ 1/2. The difference of two curves s for two functions M, M' does not contain h and is at most C(τ − η)|M − M'|_∞ in its increments. So the right-hand side is a contraction on a short interval whose length depends only on a, b, |h|_∞ and |p0'|_∞. This gives M. The function u = ∫G p0 − ∫M G(·; s) + ∫M G(·; s1) has u_x(s−) = −M and u_x(s+) = 0; on x > s it solves the heat equation with datum 0, and an energy estimate with the trace inequality gives u = 0 there, so u(s) = 0. Every classical solution satisfies the integral equation by Green's identity, which gives uniqueness. Regularity, the restart property and conservation of mass follow from the formula, and p, N ≥ 0 from the comparison principle [1, Lemma 2.1]. If N is bounded on [0, T*) and T* < ∞, then s is uniformly Lipschitz, u_x is bounded, the length of the local interval is bounded from below, and the solution can be continued. The moment is bounded on compact intervals since the drift grows at most linearly. ∎

The comparison principle [1, Lemma 2.1], the equation of the relaxed flux integral [1, Lemma 3.1] and the equation of A in [1, (3.5)] are pointwise in t. They hold for h(t) on each piece of continuity, and for every sign and size of b.

For g ∈ ℝ let τ_g be the mean passage time from 0 to 1 of dX = −(X + g)dt + √(2a) dW,

τ_g = (1/a) ∫_0^1 e^{(x+g)²/2a} ∫_{−∞}^x e^{−(y+g)²/2a} dy dx.

The linear equation (b = 0) with input −g has a unique stationary density p_g, with rate ν(g) = 1/τ_g. A stationary state of (1) for the constant input −K with rate n is a p_g with g = K − bn and n = ν(g). So it exists if and only if K = φ(g) for some g, where φ(g) = g + bν(g).

Put **K_stat** = inf_g φ(g). For b > 1, φ is continuous and tends to +∞ at both ends (ν(g)/|g| → 1 as g → −∞). So the infimum is attained, and a stationary state exists for the input −K if and only if K ≥ K_stat.

**Lemma 0a (barrier at the threshold).** Let r solve r_t = a r_vv + (v + g(t)) r_v + r on (1/2, 1) for t ∈ [t0, t0 + 1], with |g| ≤ G, r(t, 1) = 0, |r| ≤ B, and r continuous. Then |r(t0 + 1, v)| ≤ C(a, G) B (1 − v).

*Proof.* Let x = 1 − v, D = G + 1, θ = t − t0, and let S(θ, x) be the probability that x + Dt' + √(2a)W_{t'} stays positive for t' ≤ θ. Put z = B e^θ [S(θ, x) + (1 − e^{−Dx/a})/(1 − e^{−D/2a})]. Both terms solve f_θ = a f_xx + D f_x and are nondecreasing in x, and D ≥ −(v + g), so z is a supersolution. It is at least B at x = 1/2 and for θ = 0 < x, and it is 0 at x = 0. At the corner (0, 0), r is continuous with value 0 and z ≥ 0. So ±r ≤ z by the maximum principle, and at θ = 1 both terms are at most C(a, G)x. ∎

**Lemma 0b (linear equation).** Let b = 0 and h = −g constant, g ∈ ℝ. Then N is bounded on [0, ∞) and N(t) → ν(g) as t → ∞.

*Proof.* Let X solve dX = −(X + g)dt + √(2a) dW, absorbed at 1, and S_x(t) the probability that X started at x is not absorbed up to t. Let k be the density of the first passage time from 0 and j the one for the initial density p0. By superposition N = j + N∗k, that is N = j + j∗u with u = Σ_{i≥1} k^{∗i}. One unit of time after any start the slope of the absorbed density at 1 is bounded by a constant C (Gaussian bound after half a unit, then Lemma 0a, rescaled to half a unit). So k(t) ≤ C S_0(t − 1) and j(t) ≤ C ∫p0(x)S_x(t − 1)dx for t ≥ 1. S_0 is nonincreasing with ∫S_0 = τ_g < ∞, and k is continuous, so k is directly Riemann integrable. The key renewal theorem gives u(t) → (1/τ_g)∫k = 1/τ_g. X reaches 1 almost surely, so ∫j = 1, and j is continuous and tends to 0. By dominated convergence j∗u → 1/τ_g. ∎

## 1. When every datum blows up

**Theorem 1.** Let b > 1 and c(K) := ∫_0^1 exp((v + K)_+²/(2a)) dv < b. Then every datum blows up under every input with h(t) ≥ −K for all large t.

*Proof for finite moment.* For ε > 0 let f = 1 on v ≤ −K − ε and a f' = (v + K) f + ε for v > −K − ε. The function u = a f' satisfies u(−K − ε) = 0 and u' = f + (v + K)u/a, so u ≥ 0 and f ≥ 1 is nondecreasing. As ε → 0, f → exp((v + K)_+²/2a) uniformly on [0, 1]. So c_ε = ∫_0^1 f < b for small ε, and we fix such an ε. On all of v < 1

a f' − (v + K) f ≥ ε,

with equality above −K − ε, and by −(v + K) ≥ ε below. Let ψ' = f and ψ(1) = 0, so ψ ≤ 0 and ψ(0) − ψ(1) = −c_ε. Restart at a time t0 from which h ≥ −K. Testing (1) with ψ (cut off at −∞, justified by the first moment) gives

d/dt ∫ψp = ∫ (a f' + (h − v + bN) f) p + N(ψ(0) − ψ(1)) = ∫ (a f' − (v + K) f) p + (h + K)∫ f p + N(b ∫ f p − c_ε) ≥ ε,

because f ≥ 1 and p has mass 1. Since ∫ψp ≤ 0, the lifetime after t0 is at most (1/ε) ∫ |ψ| p(t0) < ∞. ∎

*Proof for infinite moment.* Let R > |K| + ε + 1, f_R = f on v > −R and f_R = (v + R + 1)_+ below, ψ_R' = f_R, ψ_R(1) = 0. Then ψ_R is bounded, a f_R' − (v + K) f_R ≥ ε on v > −R and ≥ 0 below. With m_R(t) = ∫_{−R}^1 p the same computation gives

d/dt ∫ψ_R p ≥ ε m_R + N(b m_R − c_ε).

It remains to show m_R(t) ≥ max(1/2, c_ε/b) for one R and all large t; both numbers are less than 1. Let θ be smooth and nonincreasing, θ = 1 on v ≤ −R and 0 on v ≥ −R + 1, and w(s, x) = E θ(U_s) with U_0 = x, where dU = −(U + K)ds + √(2a) dW is reflected at 0 and stays in U ≤ 0; put w(s, x) = w(s, 0) for x ∈ (0, 1]. Then w_x ≤ 0 and w_x(s, 0) = 0, so w_xx(s, 0−) ≥ 0. On x < 0, w_s = a w_xx − (x + K) w_x, and at x = 0 this gives w_s(s, 0) ≥ 0. Test p on [t0, T] with w(T − t, ·). In x < 0 the terms add up to (h + K + bN)w_x p ≤ 0. In (0, 1) the term is −w_s(T − t, 0) p ≤ 0. The reset term vanishes since w(s, 0) = w(s, 1). So ∫_{v ≤ −R} p(T) ≤ ∫ p(t0) w(T − t0, ·), and the right-hand side tends to ∫θ dπ as T → ∞, where π is the invariant law of U. This is as small as we like for R large. ∎

For fixed h and large b, blow-up of every fast-decaying weak solution was shown in [4], as stated in [2, Theorem 1.13]. That theorem also has a part for a strongly excitatory input, which is h ≥ 1 in our variables, with b ≥ 1. The case b = 1 of that part is not covered here. Theorem 1 gives an explicit condition for b > 1 and allows inputs that depend on time, for classical solutions. For h = 0 the condition is b > ∫_0^1 e^{v²/2a} dv.

## 2. A permanent level that works for every datum

**Theorem 2.** Let a, b > 0, K ≥ 0 and K > K_stat. For every datum with finite moment there are a bounded continuous input h_1 and a time s such that the input h_1 on [0, s], followed by −K for ever, gives a global solution. It converges to a stationary state in L¹, and N converges to its rate.

*Proof.* Choose g with φ(g) < K, and put y = (K − g)/b. Then y > ν(g).

*Step 1 (first phase).* Let (q, n) solve the linear equation (b = 0) with datum p0 and constant input −g. It is global, and n is bounded by Lemma 0b. Put h_1(t) = −g − b n(t). Then (q, n) solves (1) with the input h_1, and by uniqueness it is the solution. The function h_1 is determined by p0, a, b and g in advance.

*Step 2 (state after the first phase).* For the linear equation, n(t) → ν(g) as t → ∞ by Lemma 0b, and then q(t) → p_g in L¹ and L^∞ by [1, Proposition 2.2], whose proof uses b only through |b|. The mean m of q satisfies m' = −m − g − n, so it converges to the mean of p_g. Together with the convergence in L¹ this gives ∫ |w| |q(t, w) − p_g(w)| dw → 0. Near the threshold, |q(t, v) − p_g(v)| ≤ o(1)(1 − v) on (1/2, 1) by Lemma 0a on the last unit of time, since q − p_g solves the equation there. The stationary density satisfies

a p_g(v) + ∫_v^1 (−g − w) p_g(w) dw = ν(g) η(v).

As y > ν(g), there is a time s with

a q(s, v) + ∫_v^1 (−g − w) q(s, w) dw ≤ y η(v) for all v < 1. (2)

*Step 3 (second phase).* From s on let h = −K, and let Y' = N − Y, Y(s) = y. Put

Z(t, v) = a p + ∫_v^1 (−K + bY − w) p dw − Y η.

Since −K + by = −g, (2) says Z(s, ·) ≤ 0. By [1, Lemma 3.1], (∂_t − D_t + 1)Z = (RZ) μ with μ = aδ_0 + (v + K)1_{(0,1)}, and RZ = N − Y. The measure μ is nonnegative because K ≥ 0. The comparison principle [1, Lemma 2.1] with the solution 0 gives Z ≤ 0, hence N − Y = RZ ≤ 0. So Y is nonincreasing and 0 ≤ N ≤ Y ≤ y. The rate N is bounded, and the solution is global.

*Step 4 (convergence).* Y decreases to a limit n* ≥ 0, and ∫_s^∞ (Y − N) dt ≤ y. N is uniformly continuous on [s + 1, ∞) by parabolic regularity with bounded drift. So N → n*, and [1, Proposition 2.2] gives the convergence of p to a stationary density with rate n*. ∎

**Remark (what is and what is not hard).** The first phase shows that a sufficiently detailed input can always cancel the coupling: with h = −g − b n(t) for ever, every datum has a global solution for every b. This needs the exact datum and an input that is matched to it for all times. The question answered here is which constant level is enough from some time on. The input h_1 is a construction for the proof: for data that are steep at the threshold the solution reacted strongly to small errors in h_1 in simulations. On the finite interval [0, s] the solution depends continuously on h_1, and (2) has a margin, so all inputs that are uniformly close enough to h_1 on [0, s] work too. By Theorem 5 a strong constant inhibition can be put before the first phase, which makes the density flat at the threshold.

## 3. The size of the permanent level

Let **K_perm** = K_perm(a, b) be the infimum of all K such that every datum with finite moment has a bounded input that equals −K from some time on and gives a global solution. The level is the same for all data; the earlier input may depend on the datum. Let K_L be the solution of c(K_L) = b (c is continuous and strictly increasing for K > −1, and c(−1) = 1).

**Theorem 3.** Let b > ∫_0^1 e^{v²/2a} dv. Then 0 < K_L ≤ K_perm ≤ K_stat. For fixed a and b → ∞, K_stat − K_L → 0 and

K_perm = √(2a log b) − 1 + o(1).

*Proof.* The condition says c(0) < b, so K_L > 0. For K < K_L Theorem 1 applies, so K_perm ≥ K_L. A stationary state at level K is a global solution with constant input −K; so Theorem 1 also gives K_stat ≥ K_L > 0, and Theorem 2 gives K_perm ≤ K_stat. As K → ∞, by Laplace's method,

c(K) = (a/(1 + K)) e^{(1+K)²/2a}(1 + o(1)), ν(g) = ((1 + g)/√(2πa)) e^{−(1+g)²/2a}(1 + o(1)).

Let r = √(2a log b). The first formula gives 1 + K_L = r + O(log r/r). Insert 1 + g = r + (a/r) log(r²/(a√(2πa))) into φ: there bν(g) = O(1/r), so K_stat ≤ φ(g) = r − 1 + O(log r/r). Both bounds have the same limit after subtracting r − 1. ∎

The convergence for b → ∞ is not uniform in a.

## 4. A constant input from the start

Λ = max{2|p0|_∞, sup_{1/2≤v<1} p0(v)/(1 − v)} measures how steep the datum is at the threshold.

**Lemma 4.** Let g(t) := −h(t) − bN(t) ≥ 0 on [t0, t1], θ = t − t0 and I(t) = ∫_{t0}^t N.
(i) p ≤ W1 + W2, where W1 = ∫Γ(t, t0; v, x) p(t0, x) dx, W2 = ∫_{t0}^t N(s) Γ(t, s; v, 0) ds, and Γ(t, s; ·, x) is the Gaussian density with mean e^{−(t−s)}x − ∫_s^t e^{−(t−u)}g(u) du and variance a(1 − e^{−2(t−s)}). Moreover W1 ≤ e^θ |p(t0)|_∞ and W1 ≤ (2πa(1 − e^{−2θ}))^{−1/2}.
(ii) ∫_s^t N ≤ 3/2 + (a + 1/4)(t − s).
(iii) W2 ≤ U0 I(t) for v ≥ 1/2, with U0 = √(2/(πe)).
(iv) Let S = (1 − w, 1) with 0 < w ≤ 1/2. If p(t0) ≤ L(1 − v) on S and p ≤ B on {v = 1 − w}, then p(t, v) ≤ e^θ max(L, B/w)(1 − v) on S, and N(t) ≤ a e^θ max(L, B/w). If p ≤ B on S × [t0, t], then p(t, v) ≤ e^θ B((1 − v)/w + erf((1 − v)/√(4aθ))) on S, and N(t) ≤ a e^θ B(1/w + 1/√(πaθ)).

*Proof.* (i) The solution without absorption at 1 is an upper bound. (ii) Test with φ, φ' = 0 for v < −1, 1 + v on (−1, 0), 1 on (0, 1), φ(−1) = 0: d/dt ∫φp = ∫(aφ'' − (v + g)φ')p + N(φ(0) − φ(1)) ≤ a + 1/4 − N, and 0 ≤ φ ≤ 3/2. (iii) For v > 0 the mean of Γ(t, s; ·, 0) is at most 0, so the density at v is at most (2πσ²)^{−1/2}e^{−v²/2σ²} ≤ 1/(v√(2πe)), which is at most √(2/(πe)) for v ≥ 1/2. (iv) On S, p_t = a p_vv + (v + g)p_v + p with v + g ≥ 0. If z solves the heat equation z_t = a z_vv and z_v ≤ 0, then e^θ z is a supersolution. Use z = max(L, B/w)(1 − v) and z = B((1 − v)/w + erf((1 − v)/√(4a(θ + ε)))), ε → 0. ∎

None of the bounds contains g. For θ ∈ (0, 1] put C_θ = 3/2 + (a + 1/4)θ, V_θ = (2πa(1 − e^{−θ}))^{−1/2} and

M_θ(p0) = a e^{2θ}Λ + 2aU0 e^θ C_θ + a e^{θ/2}(V_θ + U0C_θ)(2 + √(2/(πaθ))).

**Theorem 5.** Let K > b M_θ(p0) for some θ ∈ (0, 1]. For every input with h(t) ≤ −K for all t the solution is global, and N(t) ≤ M_θ(p0). If h ≤ −K holds on [0, T] only, the solution exists on [0, T] with this bound. In particular K_0(p0) := inf{K : every input h ≤ −K gives a global solution} is at most abΛ(1 + O_a(Λ^{−1/2})) for Λ ≥ 1.

*Proof.* Suppose bN ≤ K on [0, T'], so g ≥ 0 there. For t ≤ θ use Lemma 4 from t0 = 0 with w = 1/2: on v = 1/2, p ≤ e^θ|p0|_∞ + U0C_θ, and N ≤ a e^{2θ}Λ + 2aU0e^θC_θ. For t > θ start at t − θ: for ages in [θ/2, θ], p ≤ V_θ + U0C_θ on v ≥ 1/2, and the second part of (iv) on the last θ/2 bounds N. So N ≤ M_θ < K/b on [0, T']. Initially N(0) ≤ aΛ < K/b. By continuity bN never reaches K. The last statement follows with θ = Λ^{−1/2}. ∎

**Theorem 6 (the bound is sharp, and no level works for all data from the start).** Let φ be smooth and nonincreasing, φ = 1 on [0, 1], supported in [0, 2), ∫yφ(y) dy = 1, and p_Λ(v) = Λ(1 − v)φ(√Λ(1 − v)), Λ ≥ 16. For fixed a, b, K_0(p_Λ)/(abΛ) → 1 as Λ → ∞. For each d ∈ (0, 1) there is Λ_d such that for Λ ≥ Λ_d every input with h ≥ −(1 − d)abΛ on [0, T_Λ] leads to blow-up before T_Λ, where T_Λ → 0. In particular, for every U there is a datum that blows up under every input with |h| ≤ U.

*Proof.* The upper bound is Theorem 5. For the lower bound let E = ∫e^{μ(v−1)}p. As in the known blow-up argument [3], h ≥ −K implies

E' ≥ μ(aμ − K − 1)E + N(bμE − 1 + e^{−μ}).

If bμE(0) ≥ 1 and aμ > K + 1, then bμE ≥ 1 persists and E grows exponentially, while E ≤ 1. So the lifetime is at most log(bμ)/(μ(aμ − K − 1)). With μ = (1 − d/2)bΛ and K = (1 − d)abΛ, for large Λ, E(0) = (Λ/μ²)(1 − o(1)), so bμE(0) → 1/(1 − d/2) > 1 and aμ − K − 1 ≥ (d/2)abΛ − 1 > 0. The last statement is also a consequence of the criterion in [3]. ∎

## 5. Short pulses for 0 < b < 1

In [1, Theorem 2] it is shown that for 0 < b < 1 and constant h ≤ 1 − b the solution is global if

bP0(v) ≤ 1 − v on (0, 1), (3)

and that it converges to the unique stationary state if the moment is finite.

**Lemma 7.** Condition (3) also gives a global solution for every bounded, piecewise continuous input with h(t) ≤ 1 − b.

*Proof.* A = η − bP satisfies (∂_t − D_t + 1)A = aδ_0 + 1 − h(t)1_{(0,1)} − bP ≥ aδ_0, pointwise in t. This is all that is used in [1, Lemmas 5.1 and 5.2], which give ap ≤ C e^{2(t−s)}A and N ≤ C e^{2(t−s)}. At a jump of h the inequality is inherited with the same constant C, since p and A are continuous. ∎

**Theorem 8 (pulse).** Let 0 < b < 1. For every datum, every τ > 0 and every h_0 ≤ 1 − b there is K_τ such that for K ≥ K_τ the input −K on [0, τ], followed by h_0, gives a global solution. With finite moment it converges to the stationary state of h_0.

*Proof.* By Theorem 5, for K large the solution exists on [0, τ] and N ≤ M with M independent of K; so g ≥ G := K − bM. For t ∈ [τ/2, τ] and v > 0 the bound W1 of Lemma 4 is at most C_τ exp(−(G(1 − e^{−τ/2}) − 1)_+²/2a), which tends to 0 as K → ∞. In W2 spikes of age at most z contribute at most C M√z, and older ones tend to 0. Letting first K → ∞ and then z → 0, sup_{(0,1)} p(t) → 0 uniformly for t ∈ [τ/2, τ]. The second part of Lemma 4(iv) gives sup_{1/2≤v<1} p(τ, v)/(1 − v) → 0. So (3) holds at time τ for K large, and [1, Theorem 2] applies from there. ∎

**Theorem 9 (impulse).** Let 0 < b < 1 and h_0 ≤ 1 − b. Consider the pulse −K on [0, s/K], followed by h_0.
(a) If bP0(v + s) < 1 − v for all v ∈ [0, 1), where P0 = 0 above 1, the solution is global for all large K. For s ≥ b this holds for every datum; how large K must be depends on the datum.
(b) If s < b/e and a/s + h_0 > 1, there are data for which the pulse is followed by blow-up for all large K.

*Proof.* On the pulse N ≤ M, its length τ = s/K tends to 0, so the total displacement by the drift tends to −s and all variances are at most 2aτ. So W1(τ) → p0(· + s) uniformly and W2(τ) = O(M√τ), and P(τ, v) ≤ P0(v + s) + o(1) uniformly on [0, 1]. On v ≥ 1 − w with w = min(s, 1)/4 and for times in [τ/2, τ], W1 + W2 is O(e^{−c/τ}) with c > 0, and Lemma 4(iv) gives p(τ, v) ≤ o(1)(1 − v) there. On [0, 1 − w] the strict inequality has a positive margin. So (3) holds at τ. If s ≥ b: for v ≥ 1 − s, P0(v + s) = 0 < 1 − v; for v < 1 − s, bP0 ≤ b ≤ s < 1 − v.
(b) Let μ = 1/s and let p0 be supported in [1 − ε', 1]. The mass absorbed during the pulse is at most Mτ → 0, so E(τ) → ∫e^{μ(v−1)}p0(v + s) dv ≥ e^{−1−ε'/s}. As b/(es) > 1, bμE(τ) > 1 for small ε' and large K. With aμ + h_0 > 1 the argument of Theorem 6 gives blow-up. ∎

So for a > b(1 − h_0)/e the least impulse that works for every datum lies between b/e and b.

## 6. Input to a part of the network

**Proposition 10.** Let the network consist of two groups with densities p_1, p_2 of mass 1 − α and α, α < 1,

∂_t p_i + ((h_i(t) − v + bN)p_i)_v = a∂_vv p_i + N_i δ_0, N_i = −a∂_v p_i(t, 1−), N = N_1 + N_2,

with constant h_1 = h_0. If μ > 0, aμ + h_0 > 1 and bμ∫e^{μ(v−1)}p_1(0) ≥ 1, no global classical solution exists, whatever h_2 is. For every α < 1 there are such data.

*Proof.* For E_1 = ∫e^{μ(v−1)}p_1, E_1' ≥ μ(aμ + h_0 − 1)E_1 + bμNE_1 − N_1(1 − e^{−μ}) ≥ μ(aμ + h_0 − 1)E_1 + N(bμE_1 − 1). So bμE_1 ≥ 1 persists and E_1 grows exponentially, against E_1 ≤ 1 − α. For the data take μ large with bμ(1 − α) > 1 and p_1(0) close to the threshold. ∎
