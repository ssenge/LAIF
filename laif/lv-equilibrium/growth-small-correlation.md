# Growth from typical starts at and above the limit, for weak positive correlation

Quoted: [C] [unbounded-growth-correlated.md](unbounded-growth-correlated.md), [T] [growth-in-bounded-time.md](growth-in-bounded-time.md), [N] [typical-starts-negative.md](typical-starts-negative.md); compared with [P] [growth-positive-correlation.md](growth-positive-correlation.md).
Setting: x_i' = x_i(1-x_i+K(Gx)_i), Var G_ij = 1/S, Cov(G_ij,G_ji) = γ/S, Var G_ii = q/S, q = 1+γ, K_c = √2/q, x(0) ∈ [a,b]^S independent of G, 0 < a ≤ min(1,b).
"e.l.": with probability ≥ 1-C'e^{-c'S}, C', c' free of S and x(0); they may depend on Λ, γ, K, a, b, T, ε. T is *admissible* (level Λ) if x exists on [0,T] and |x|² ≤ ΛS there; then every t ≤ T is admissible.

**Theorem.** There is an absolute constant γ_0 > 0 such that for all γ ∈ (0,γ_0], all K ≥ K_c = √2/(1+γ), and all B ≥ 1 there is T = T(B,γ,K,a,b) such that
e.l. |x(t)|² > BS at some t ≤ T before the end of the interval of existence.

γ_0 is not computed. The range γ ≤ 1/60 is proved in [growth-explicit-range.md](growth-explicit-range.md), with this structure and explicit constants, the range γ ≤ 1/8 in [growth-velocity-comparison.md](growth-velocity-comparison.md), with a different second half, the range γ ≤ 0.163 in [growth-memory-identity.md](growth-memory-identity.md), and the range γ ≤ 0.175 in [growth-discounted-memory.md](growth-discounted-memory.md). With γ ≤ 0 ([C]) the full range K ≥ K_c is then covered for γ ∈ (-1,0.175]. For equal rates and K < K_c solutions from such starts converge to the equilibrium if γ ≤ 0 ([typical-starts-full.md](typical-starts-full.md), Corollary 1).
For K > K_+(γ), in particular K ≥ √2, this is [C, Theorem]. So let K_c ≤ K ≤ √2, and γ ≤ 1/20, so 4K²γ ≤ 2/5.

*Idea.* The memory at time t is a nonnegative combination of the past states X(u), u ≤ t, of total mass ≤ 2K. Testing the inequality X(u) ≥ u+K(Z(u)+γM(u)) at ALL past times u with the one vector Z(t)_+ gives a linear recursion that loses only the overlap m(t) of X(t) with Z(t)_- (abundant in the time mean, now with negative field).
Its gain is the distance e(t) of X(t) from the ray of Z(t)_+. If e is small at all times, the direction of X turns slowly, by O(e^{1/3}) per doubling of |X|, and then m = O(e). The recursion says δ+cρ+c·e ≤ √2γm with δ ≥ 0, where ρ(t) = t/|X(t)| up to normalization. For small γ this forces e, m and ρ to 0. But ρ is bounded below as long as |x|² ≤ ΛS: a contradiction.

## 1. One-species description

X(t) = ∫_0^t x, F(t) = t+K GX(t). Coordinatewise and exactly, X = F-log(x/x(0)) and, since (e^X)' = x e^X = x(0)e^F,
 e^{X(t)} = e^{X(u)}+x(0)∫_u^t e^{F(s)}ds, u ≤ t. (1)
‖·‖ and E are the norm and mean over i uniform in {1..S} (and over a coupling).

**Proposition 1.** Let Λ, T, ε be given. e.l., if T is admissible, there are on one probability space the paths x, X, F above and paths X̂, Z, M on [0,T] with
 (a) X̂(0) = 0, X̂ is nondecreasing in t (coordinatewise) and Lipschitz in L², ‖sup_t|X-X̂|‖ ≤ ε;
 (b) Z is a centred Gaussian process, E Z(t)Z(s) = E X̂(t)X̂(s);
 (c) ‖sup_t|F(t)-t-K(Z(t)+γM(t))|‖ ≤ ε;
 (d) E M(u)X̂(t) = E X̂(u)Z(t) for all u, t;
 (e) ‖sup_t|M(t)-∫_{[0,t]}w(t,dv)X̂(v)|‖ ≤ ε, w(t,·) nonnegative measures on [0,t] with mass ≤ 2K.

*Proof.* Constants C are free of the cap M_0 of [C]; C_M may depend on it.
*Objects.* Let x̂_m = x̂(t_m), t_m = mϑ, be the adapted scheme of [T, Lemma 3], X̂(t) = ∫_0^t x̂_{⌊s/ϑ⌋}ds. x̂ ≥ 0. The proof of [T, Lemma 3] gives e.l. on admissible T: ∫_0^T‖x-x̂_{⌊s/ϑ⌋}‖ds ≤ ε', as used in [P, (4)]; and ‖x̂_m‖ ≤ C (a priori bound of [C, Section 1]: |x̃|² ≤ (2R²+2)S up to τ_*, and T ≤ τ_*).
As sup_t|(GX-GX̂)(t)| ≤ ∫_0^T|G(x-x̂)|ds coordinatewise, both suprema (over X-X̂ and over G(X-X̂)) are small in L².
Let Q_l = √S q^l, g_l = √Sθ^l of [C, Lemma 2], x̂_m = Σ_l c_{ml}Q_l. The Q_l are orthonormal. By [C, Lemma 3(b)] we may replace g_l by exact independent N(0,1) variables, independent of a variable x_0 with ‖x_0-x(0)‖ small; the number of vectors is finite, so all errors are uniform.
Put Z(t) = ∫_0^tΣ_l c_{⌊s/ϑ⌋l}g_l ds and M(t) = Σ_l E[X̂(t)g_l]Q_l. (b) holds exactly, and (d): both sides are Σ_l E[X̂(u)g_l]·E[X̂(t)Q_l]. [C, Lemma 3(a)] on the finitely many grid vectors, integrated in t, gives (c).
*The kernel.* By [C, Lemma 4] and its proof, x̂_k = f(t_k)+small, where f = f(x_0,g) is the path
 f' = f(φ_m-f) on [t_m,t_{m+1}), φ_m = 1+Kc(Ġ_m), Ġ_m = ζ_m+γΣ_{l<m}b_{ml}f(t_l), ζ_m = Σ_l c_{ml}g_l, b_{ml} = E ∂f(t_m)/∂ζ_l ≥ 0,
and mem_{x̂_m} = Σ_{l<m}b_{ml}x̂_l+small. Write b_{ml} = ϑb̃_{ml}, δ_j = ϑ^{-1}∂/∂ζ_j, β(t,l) = ∫_0^t b̃_{⌊s/ϑ⌋l}ds. Then M(t) = ϑΣ_lβ(t,l)x̂_l+small.
For a perturbation δφ ≥ 0 of the rates let δF^f = ∫δφ and X^f = ∫f. The logistic equation gives (δlog f)' = δφ-fδlog f, hence δlog f ≥ 0, and
 δX^f(t) = ∫_0^tπ_t(s)δF^f(s)ds, π_t(s) = f(s)e^{-∫_s^tf} ≥ 0, ∫_0^tπ_t ≤ 1; 0 ≤ δX^f ≤ sup δF^f; 0 ≤ δf ≤ f sup δF^f. (2)
For a pulse δ_j: 0 ≤ c' ≤ 1, with c' = 1 below M_0-1 (the smoothed cap of [N, Section 1]) and β(t,l) = E δ_lX^f(t)+O(C_Mϑ), ϑΣ_lδf(t_l) = δX^f+O(C_Mϑ) (Riemann sums; the pulse cell contributes O(C_Mϑ)), so
 δ_jF^f(t) ≤ K+Kγϑ Σ_lβ(t,l)δ_jf(t_l).
This is causal: with D = sup over pulses and times < t_m of δF^f, D ≤ K+Kγ(D+C_Mϑ)², so by induction over the cells D ≤ 2K (as K(1+4K²γ) ≤ 1.4K, ϑ small). In particular b̃_{ml} ≤ 2K E f ≤ C. (3)
Now define the uncapped linear response along the same path f: nonnegative measures R_t(·) (random) and w(t,·) = E R_t(·) on [0,t] by
 R_t(A) = ∫_0^tπ_t(s)K[1_A(s)+γ∫w(s,du)R_u(A)]ds. (4)
This is a Volterra equation with bounded kernels (f ≤ C_M), so it has a unique solution as long as the masses stay bounded; the masses are ≤ 2K by K+Kγ(2K)² ≤ 2K. So the solution exists on [0,T], and w(t,A) ≤ C_M|A|.
Compare P(t) = δ_jX^f(t) with P^w(t) = R_t([t_j,t]). By (2) and Fubini (∫_0^sw(s,[v,s])δ_jf_v dv = ∫w(s,du)P(u)), with D_w = sup_{t,l}|β(t,l)-w(t,[t_l,t])|,
 sup_t|P-P^w| ≤ 2K²γ sup_t|P-P^w|+2K²γD_w+Err+C_Mϑ,
 Err = K1{Ġ_j ≥ M_0-1}+KγC∫_0^T1{Ġ_s ≥ M_0-1}ds:
the terms with 1-c' (zero for Ġ < M_0-1) are bounded with P ≤ 2K and (3). Take E. As D_w ≤ E sup|P-P^w|+C_Mϑ and 2K²γ ≤ 1/5, D_w ≤ C(T) sup_sP(Ġ_s ≥ M_0-1)+C_Mϑ ≤ C(T)/M_0²+C_Mϑ, since E Ġ_s² ≤ C (Gx̂_s has norm ≤ C).
Finally ∫w(t,dv)X̂(v) = ∫_0^tw(t,[v,t])x̂_{⌊v/ϑ⌋}dv, so it differs from ϑΣβ(t,l)x̂_l by at most (D_w+C_Mϑ)X̂(T), for all t at once. Choose M_0 large, then the smoothing and ϑ small, then the errors in the laws. ∎

*Notation from here on.* Suppose the Theorem is false for (γ,K), with level Λ = B. Then for each T, ε there are arbitrarily large S, an x(0), and a G with T admissible for which the objects of Proposition 1 exist (the event is not exponentially small). Fix such objects; T large and ε small are chosen at the end.
σ_t = ‖X̂(t)‖ (continuous, nondecreasing), p_t = X̂(t)/σ_t, Y_t = Z(t)/σ_t ~ N(0,1), ρ_t = t/σ_t, φ_0 = (2π)^{-1/2},
 m(t) = E p_t(Y_t)_-, e(t) = 1-√2E p_t(Y_t)_+ ≥ 0 (Cauchy-Schwarz), so ‖p_t-√2(Y_t)_+‖² = 2e(t). (5)
*Size.* 0 < t ≤ X-KGX+log_+(x/a) and ‖log_+(x(t)/a)‖ ≤ C_Λ, ‖G‖ ≤ 5, so σ_t ≥ c_1t for t ≥ C'_Λ (which depends on Λ and a); also σ_t ≤ √Λt+ε. So each fixed error, also C_Λ and log(2+bt), divided by σ_t is ≤ μ for t ≥ t_1, where μ > 0 is as small as we like (t_1 large, then T, then ε small). C, c > 0 are absolute constants below. They do not depend on Λ, γ, K.

## 2. The basic inequality

**Lemma 2.** With δ = Kq/2-1/√2 ≥ 0, for t_1 ≤ t ≤ T:
 δ+φ_0ρ_t+(1-Kγ/√2)e(t)/√2 ≤ Kγm(t)+Cμ. (6)
*Proof.* Fix t, n = (Y_t)_+, f(u) = E X̂(u)n/σ_t ≥ 0, R(u) = E X̂(u)X̂(t)/σ_t², u ≤ t, and (wf)(u) = ∫w(u,dv)f(v).
By (c) and X = F-log(x/x(0)): X̂(u) ≥ u+K(Z(u)+γM(u))-log_+(x(u)/a)-small. Multiply by n ≥ 0. As (Z(u),Y_t) is Gaussian, E Z(u)n/σ_t = ½R(u). With (e)
 f(u) ≥ φ_0u/σ_t+(K/2)R(u)+Kγ(wf)(u)-μ. (7)
By (e), (d): (wR)(u) = E M(u)X̂(t)/σ_t²±μ = E X̂(u)Y_t/σ_t±μ = f(u)-E X̂(u)(Y_t)_-/σ_t±μ ≥ f(u)-m(t)-μ, because X̂(u) ≤ X̂(t). (8)
Let a_j = (w^jf)(t) ≥ 0. Apply w^j ≥ 0, with w^j1 ≤ (2K)^j, to (7) (drop the first term) and use (8) under w^{j-1}. With m' = m(t)+5μ, for j ≥ 1
 a_j ≥ (K/2)a_{j-1}+Kγa_{j+1}-(K/2)(2K)^{j-1}m'. (9)
Let ρ^{(0)} = 0, ρ^{(i+1)} = (K_c/2)/(1-K_cγρ^{(i)}). The fixed points are the roots of K_cγλ²-λ+K_c/2 = 0, which are 1/√2 (as K_cq/2 = 1/√2) and 1/(√2γ) > 1/√2. So ρ^{(i)} increases to 1/√2.
*Claim:* a_j ≥ ρ^{(i)}a_{j-1}-(2K)^{j-1}m' for all j ≥ 1, i ≥ 0. i = 0 is a_j ≥ 0. Step: insert the claim for a_{j+1} in (9) (K ≥ K_c): a_j(1-K_cγρ^{(i)}) ≥ (K_c/2)a_{j-1}-(2K)^{j-1}m'[K/2+2K²γ]. (The term used is K_cγa_{j+1} ≤ Kγa_{j+1}.)
Here K_cγρ^{(i)} ≤ γ/q < 1/20 and K/2+2K²γ ≤ 0.708+0.2 ≤ 0.95. This gives the claim for i+1.
Hence a_1 ≥ a_0/√2-m'. In (7) at u = t, R(t) = 1, a_0 = f(t) = (1-e)/√2: a_0(1-Kγ/√2) ≥ φ_0ρ_t+K/2-Kγm'-μ. As K/2-(1-Kγ/√2)/√2 = δ, this is (6). ∎

Since γ ≤ 1/20: 1-Kγ/√2 ≥ 0.95, m ≤ 1/√2, and (6) gives e(t)+ρ_t ≤ C_1(γm(t)+μ) with C_1 absolute. For μ small and γ_0 small, e+ρ ≤ 1. (10)

## 3. Slow turning

Let I = [t_*,T], t_* ≥ t_1, and ē = sup_I(e+ρ)+μ ≤ 1 (after lowering γ_0, μ). For u ≤ t in I with σ_u ≥ σ_t/2 let g = σ_u/σ_t = 1/(1+h), h ∈ [0,1], and cosθ = E p_up_t = E Y_uY_t.

**Lemma 3.** cosθ ≥ g ≥ ½, 1-cosθ ≤ h, and θ ≤ C max(√ē,(ēh)^{1/3}), θ ≤ C√h.
*Proof.* X̂(t) ≥ X̂(u) ≥ 0 gives E X̂(u)X̂(t) ≥ σ_u², i.e. cosθ ≥ g, and 1-g ≤ h. So θ ≤ π/3 and θ ≤ C√h. From p_t ≥ gp_u and (5)
 ‖(g(Y_u)_+-(Y_t)_+)_+‖ ≤ √e(u)+√e(t) ≤ 2√ē. (11)
Y_u = cosθY_t+sinθη, η ~ N(0,1) independent of Y_t. On η ∈ [1,2], 0 ≤ Y_t ≤ min(1,sinθ/(8h)): Y_u ≥ 0 and, as 1-g cosθ ≤ (1-g)+(1-cosθ) ≤ 2h, gY_u-Y_t ≥ ½sinθ-2hY_t ≥ ¼sinθ. So the square of (11) is ≥ c sin²θ min(1,sinθ/h) ≥ c min(θ²,θ³/h). ∎

**Lemma 4.** Let u < t in I with σ_u = σ_t/2, and Y_s = cosθ_sY_t+G_s for s ∈ [u,t], cosθ_s = E Y_sY_t. The Gaussian process G is independent of Y_t, and W = sup_{[u,t]}(G_s)_+ satisfies E W³ ≤ Cē.
*Proof.* G_s is uncorrelated with Y_t, hence independent. ‖G_s-G_{s'}‖ ≤ ‖Y_s-Y_{s'}‖ ≤ θ(s,s'), and ‖G_s‖ ≤ θ(s,t) ≤ Cē^{1/3} by Lemma 3 (h ≤ 1, ē ≤ 1). Lemma 3 applies to all pairs in [u,t]. Index by σ_s ∈ [σ_t/2,σ_t]. An interval with σ-ratio ≤ 1+h has diameter ≤ C max(√ē,(ēh)^{1/3}) and ≤ C√h. So the covering numbers are N(r) ≤ 1+Cē/r³ for C√ē ≤ r ≤ Cē^{1/3}, and N(r) ≤ 1+C/r² for r ≤ C√ē.
Dudley's bound: E W ≤ C∫_0^{Cē^{1/3}}√log N(r) dr ≤ Cē^{1/3}+C√ē√log(C/ē) ≤ Cē^{1/3} (substitute r = ē^{1/3}y in the first part). Gaussian concentration of the supremum with ‖G_s‖ ≤ Cē^{1/3} gives the third moment. ∎

## 4. The overlap is linear in ē

**Lemma 5.** For u < t in I with σ_u = σ_t/2: m(t) ≤ ¾m(u)+C_2ē.
*Proof.* By (1), e^{X(t)} ≤ 2max(e^{X(u)}, bt e^{sup_{[u,t]}F}). So at each i, with L = log2+log(1+bt), either (A) X(t) ≤ X(u)+L, or (B) X(t) ≤ L+F(s) for some s ∈ [u,t].
*(B).* By (c), (e), and monotonicity M(s) ≤ 2KX̂(t)+err. As 2K²γ ≤ ½, X̂(t) ≤ 2(L+err+t+K sup_{[u,t]}Z_+), err the sum of the suprema in Proposition 1. If Y_t < 0, then Z(s)/σ_t = (σ_s/σ_t)(-cosθ_s(Y_t)_-+G_s) ≤ (W-½(Y_t)_-)_+. So this part contributes to m(t) at most
 E[(2ρ_t+2μ')(Y_t)_-]+2K E[(W-½(Y_t)_-)_+(Y_t)_-] ≤ C(ρ_t+μ)+C E W³ ≤ Cē, (‖μ'‖ ≤ Cμ)
because W is independent of Y_t, whose density is ≤ φ_0, and ∫_0^{2W}(W-y/2)y dy = (2/3)W³.
*(A)* contributes at most ½E p_u(Y_t)_-+Cμ. Write Y_t = cosθY_u+sinθη', η' independent of Y_u, 0 < θ ≤ Cē^{1/3}, θ ≤ π/3.
 On Y_u ≥ 0: (Y_t)_- ≤ (θ|η'|-½Y_u)_+ =: H, supported in Y_u ≤ 2θ|η'|, so ‖H1{Y_u ≥ 0}‖ ≤ Cθ^{3/2} and E Y_uH1{Y_u ≥ 0} ≤ Cθ³. With p_u ≤ √2(Y_u)_++|p_u-√2(Y_u)_+| and (5): E p_uH1{Y_u ≥ 0} ≤ Cθ³+√(2ē)Cθ^{3/2} ≤ Cē.
 On Y_u < 0: (Y_t)_- ≤ (Y_u)_-+θ|η'|. Where θ|η'| ≤ ½(Y_u)_- this is ≤ (3/2)(Y_u)_-, contribution ≤ (3/2)m(u). Elsewhere (Y_t)_- ≤ 3θ|η'|, and E[η'²; 0 < (Y_u)_- < 2θ|η'|] ≤ Cθ; by (5) ‖p_u1{Y_u<0}‖ ≤ √(2ē), so the contribution is ≤ √(2ē)·3θ·Cθ^{1/2} ≤ Cē.
 Together (A) gives ≤ ½((3/2)m(u)+Cē)+Cμ. As μ ≤ ē, add (A) and (B). ∎

## 5. End of the proof

Let k, J be integers, s_1 = t_1 and σ_{s_{i+1}} = 2^kσ_{s_i} for i = 1..J (these times exist below T if T is large, as c_1t ≤ σ_t ≤ √Λt+ε), I_i = [s_i,T], E_i = sup_{I_i}(e+ρ)+μ.
For t ∈ I_{i+1} apply Lemma 5 k times on I_i (the halving times stay in I_i): m(t) ≤ (¾)^k+4C_2E_i. With (10)
 E_{i+1} ≤ C_1γ(4C_2E_i+(¾)^k)+Cμ.
Choose γ_0 ≤ 1/20 with 4C_1C_2γ_0 ≤ ½ (and as required after (10)). C_1, C_2 are absolute, so γ_0 is absolute. Then E_{J+1} ≤ 2^{-J}E_1+C((¾)^k+μ), E_1 ≤ 2, and for t ∈ I_{J+1}: m(t) ≤ C(2^{-J}+(¾)^k+μ).
By (6) and δ ≥ 0, φ_0ρ_t ≤ Kγm(t)+Cμ ≤ C(2^{-J}+(¾)^k+μ). On the other hand σ_t ≤ √Λt+ε gives ρ_t = t/σ_t ≥ 1/(2√Λ) for t ≥ 1, ε ≤ 1. Take J, k large, depending on Λ, then μ small (t_1 large), then T large, then ε small: a contradiction. ∎

## 6. Scope
- γ_0 is absolute, positive, and not computed; see [growth-discounted-memory.md](growth-discounted-memory.md) for γ ≤ 0.175. The constants of Lemmas 3 to 5 enter.
- K = K_c is included: the proof uses δ ≥ 0 only. T depends on B, a, b, γ, K. It is not explicit.
- Where γ enters: 4K²γ < 1 for the bound of the memory mass (Proposition 1(e)), and 4C_1C_2γ ≤ ½ in Section 5.
- Quoted: [C, Theorem, Lemmas 2 to 4, Section 1], [T, Lemma 3], Dudley's entropy bound, Gaussian concentration of suprema.
