# At and above the limit, communities below a given level do not settle to a stationary regime in a time free of S, for every positive correlation

Quoted: [D] [growth-discounted-memory.md](growth-discounted-memory.md), [N] [growth-near-symmetric.md](growth-near-symmetric.md), [C] [unbounded-growth-correlated.md](unbounded-growth-correlated.md), [S] [growth-small-correlation.md](growth-small-correlation.md), [L] [growth-lower-threshold.md](growth-lower-threshold.md).
Setting: x_i' = x_i(1-x_i+K(Gx)_i), Var G_ij = 1/S, Cov(G_ij,G_ji) = γ/S, Var G_ii = q/S, q = 1+γ, K_c = √2/q, γ ∈ (0,1), x(0) ∈ [a_0,b]^S independent of G, 0 < a_0 ≤ min(1,b). "e.l." = with probability ≥ 1-Ce^{-cS}. φ_0 = (2π)^{-1/2}.
For t > 0, h ∈ (0,1] let Δ = ∫_t^{(1+h)t}x ds, and
 r_h(t) = |Δ|/(√S ht) (root mean square of the window averages), ϱ_h(t) = S^{-1}Σ_iΔ_i/(S^{-1/2}|Δ|) (mean over root mean square).

**Theorem 1.** Let γ ∈ (0,1), K ≥ K_c, B ≥ 1. There are η > 0 and T < ∞ (depending on B, γ, K, a_0, b) such that e.l. one of the following holds:
 (i) |x(t)|² > BS at some t ≤ T before the end of the interval of existence;
 (ii) both r_h and ϱ_h vary: there are h, h' ∈ [η,1] and times t, s, t', s' ∈ [ηT,T/2] with |r_h(t)-r_h(s)| > η and |ϱ_{h'}(t')-ϱ_{h'}(s')| > η.
So e.l. a community that stays below the level B up to time T does not have window averages whose root mean square, or whose ratio mean/root mean square, is constant up to η on [ηT,T/2]. This excludes that it has settled near a rest point by the time ηT, and every regime on [ηT,T] whose overlaps X(s)·X(t)/(S s t), X = ∫x, depend on s/t only, up to an error small against η. T is free of S. Nothing is said about times that grow with S.

**Theorem 2 (limit systems).** Let γ ∈ (0,1), K_c ≤ K ≤ √2. Let 𝔏 be the class of limit systems (Z,X,M,w) of [D, Section 1], [N, Theorem 2]. Put x = X', z = Z', a = ‖z‖, n = E x, ϱ = n/a (ϱ = 0 where a = 0). No system in 𝔏 satisfies
 (H) for a.e. s, t: a_s < a_t implies ϱ_s ≤ ϱ_t.
(H) holds if a is constant, and if ϱ is constant.

**Theorem 3 (no condition on time dependence).** Let γ ∈ (0,1), K_c ≤ K ≤ √2. In every system of 𝔏 the path length α_t = ∫_0^ta of Z and its size σ_t = ‖Z_t‖ satisfy, for all t,
 σ_t ≤ α_t ≤ σ_t/(Kφ_0) ≤ 2√π σ_t (2√π = 3.545), and α_t² ≤ (sup ϱ/inf ϱ)σ_t² if inf ϱ > 0 (essential sup and inf).
The first bound is free of the level Λ and uniform in γ ∈ (0,1).

*Idea.* The memory kernel W preserves positivity. The energy balance at one time says that W expands the path length α = ∫a by 1/(Kq), up to a loss β = ∫ϱ. The relations between two times say that W expands the Hilbert norm ‖∫Z dm‖ by at most 1/(Kq), up to a gain from the drift. Under (H) the gain exceeds the loss (Chebyshev's sum inequality), so in the long run the norm equals the path length: Z moves on a straight line. A straight line exists only for K < K_c.

## 1. What is used
In every system of 𝔏 (Λ = level, constants may depend on Λ, γ, K):
(a) Z centred Gaussian; X ≥ 0 nondecreasing, continuous; X_t = sup_{r≤t}F(r)_+, F(t) = t+K(Z_t+γM_t), M ≥ 0; X, Z Lipschitz in L²; c_1t ≤ σ_t = ‖Z_t‖ ≤ √Λt; ‖X_t‖ ≤ σ_t; C(s,t) = E Z_sZ_t ≥ 0. [D, (l1), (l2)]
(b) M_t = ∫w(t,dv)X_v, E X_tZ_s = ∫w(t,dv)C(v,s), w ≥ 0 on (0,t], ∫w(t,dv)σ_v ≤ C_6σ_t, and w(t,[v,t]) is nondecreasing in t. [N, (l6)]
(c) V = X-F ≥ 0, N_t = E X_t, B(t,s) = E X_tZ_s: φ(u,t) = E X_uV_t = C(u,t)-tN_u-KB(u,t)-KγB(t,u) ≥ 0; Kq(B(t,s)+B(s,t)) ≤ 2C(s,t)-tN_s-sN_t; N_t ≥ Kφ_0σ_t. [N, (1.1), (1.2), (1.4)]
(d) a² = E x+KqE xz for a.e. t. [D, Section 4, Energy]
(e) Limits of rescaled systems (Z_{λt}/λ, …) of 𝔏 are again such systems with the same Λ, c_1, C_6, and no memory comes from infinite lag. [N, Section 3, Lemma 3 and Remarks]
Put α_t = ∫_0^ta, β_t = ∫_0^tϱ dr. As n = E x ≤ ‖x‖ ≤ a: 0 ≤ ϱ ≤ 1. σ_t ≤ α_t ≤ √Λt, β_t ≤ t. For f ≥ 0 let (Wf)(t) = ∫w(t,dv)f(v), and for a measure m ≥ 0 on (0,1] with |m| = ∫σdm < ∞ let mW = ∫m(dt)w(t,·), f_m = ∫f dm (f = t, N, α, β; T_m = ∫t dm), Q(m) = ‖∫Z_tm(dt)‖².

## 2. The path length
**Lemma 1.** Kq(Wα)(t) ≥ α_t-β_t for all t.
*Proof.* Let ω(t,r) = w(t,[r,t]), = 0 for r > t. It is nondecreasing in t for each r. As Z_v = ∫_0^vz, Fubini gives, for t < t', ΔX = X_{t'}-X_t, ΔZ likewise,
 E ΔXΔZ = ∫_0^{t'}[ω(t',r)-ω(t,r)]E z_rΔZ dr ≤ ‖ΔZ‖∫[ω(t',r)-ω(t,r)]a_rdr = ‖ΔZ‖[(Wα)(t')-(Wα)(t)].
So Wα is nondecreasing (as ω is nondecreasing in t and a ≥ 0), and for a.e. t with a_t > 0 its lower right derivative is ≥ E x_tz_t/a_t = (a_t-ϱ_t)/(Kq) by (d). Where a_t = 0 the bound 0 = a_t-ϱ_t is trivial. A nondecreasing function grows at least by the integral of its derivative. ∎

## 3. The flow
**Lemma 2.** Under (H), T_mN_m ≥ β_mα_m for all m ≥ 0.
*Proof.* With g(r) = m([r,1]): T_m = ∫g, N_m = ∫gϱa, β_m = ∫gϱ, α_m = ∫ga, so T_mN_m-β_mα_m = ½∫∫g(r)g(s)(ϱ_r-ϱ_s)(a_r-a_s) ≥ 0. ∎

**Lemma 3.** Under (H), σ_t = α_t for all t.
*Proof.* (H) is invariant under rescaling, so let t = 1. Let m_τ = δ_1e^{τW}, a measure ≥ 0 on (0,1] for each τ ≥ 0, by |mW| ≤ C_6|m|. Write L = α_{m_τ}, Q = Q(m_τ), and T, N, β for the values at m_τ. By Lemma 1 L' = ∫Wα dm_τ ≥ (L-β)/(Kq). By (b), (c)
 Q' = 2∫∫m_τ(dt)m_τ(ds)B(t,s) ≤ (2/(Kq))(Q-TN).
Q ≤ (∫σdm_τ)² ≤ L². And N = E∫X dm_τ ≤ ‖∫X dm_τ‖ ≤ Q^{1/2} (E X_sX_t ≤ C(s,t)), N ≥ Kφ_0c_1T ≥ Kφ_0c_1Λ^{-1/2}L. So D(τ) = log(L²/Q) lies in [0,C], and
 D' ≥ (2/(Kq))[TN/Q-β/L]. (3.0)
With Lemma 2 the right side is ≥ (2/(Kq))(TN/L²)(L²/Q-1) ≥ c(e^D-1), c > 0,
since TN/L² ≥ Kφ_0c_1/Λ. D is bounded, so D ≡ 0 (a positive value would grow at least exponentially). Hence Q = L² already at τ = 0, that is σ_1 = α_1. ∎

*Proof of Theorem 3.* (3.0) holds without (H). (1) X_t ≥ KZ_t and X ≥ 0 give N ≥ KE(∫Z dm_τ)_+ = Kφ_0Q^{1/2}, and β ≤ T. So D' ≥ (2/(Kq))(T/L)(Kφ_0e^{D/2}-1), and T/L ≥ Λ^{-1/2}. If Kφ_0e^{D(0)/2} > 1, then D increases with speed bounded below for all τ, which contradicts D ≤ C. So (Kφ_0)²α_1² ≤ σ_1². K ≥ K_c > 1/√2.
(2) β ≤ sup ϱ·T and N ≥ inf ϱ·L give D' ≥ (2/(Kq))(T/L)(inf ϱ·e^D-sup ϱ), and the same argument applies. ∎

So under (H) ‖Z_t‖ = α_t = the length of the path Z on [0,t], for each t. Since ‖Z_t-Z_s‖ ≤ α_t-α_s, equality in the triangle inequality gives Z_s = (α_s/α_t)Z_t. Hence there is Y ~ N(0,1) with
 Z_t = α_tY for all t > 0. (3.1)

## 4. The straight line is rigid
Put b_t = E X_tY. E X_tZ_t = ∫w(t,dv)α_vα_t gives b = Wα, so Kqb ≥ α-β by Lemma 1, and by (c) and Lemma 2 with m = δ_t (any t, by scaling)
 0 ≤ φ(t,t) = α_t²-tN_t-Kqα_tb_t ≤ α_tβ_t-tN_t ≤ 0.
So φ(t,t) = 0, and for u ≤ t, 0 ≤ φ(u,t) ≤ φ(t,t) = 0 as X_u ≤ X_t.
Let R = α/t, G = 1-Kqb/α. From φ(u,u) = 0, G_u = uN_u/α_u² > 0. Divide φ(u,t) = α_uα_t-tN_u-Kα_tb_u-Kγα_ub_t by α_uα_t:
 φ(u,t)/(α_uα_t) = (G_u+γG_t)/q-(R_u/R_t)G_u. (4.1)
It is 0 for u ≤ t: R_u = R_t/q+γR_tG_t/(qG_u). (4.2)
**R and G are constant on some interval (0,t_0].** If G is constant on some (0,t_0], then so is R by (4.2). Otherwise for each ε > 0 there are u_1, u_2 < ε with G_{u_1} ≠ G_{u_2}. For all t ≥ ε the two equations (4.2), u = u_1, u_2, are linear in (R_t,R_tG_t) with nonzero determinant and right sides free of t. So R, G are constant on [ε,∞), for each ε, a contradiction.
Let t, u ≤ t_0 from now on: α_t = at, N_t = νt, b_t = ϖat with a, ν > 0 and ϖ := b/α = (1-G)/(Kq) ∈ [0,1/(Kq)). By (4.1), now for both orders of u, t, φ(u,t) = 0 for ALL u, t ≤ t_0. (4.3)

**A fixed set.** By (4.3) and continuity, almost surely: if X_s > 0 for some s ≤ t_0, then V_t = 0 for all t ≤ t_0. Let A be this event. On A: X = F. Off A: X = 0, F ≤ 0, and as M ≥ 0, t+KatY ≤ 0. Let r = 1/(Ka) > 0, ℓ_t = t+KatY = Kat(Y+r).
On A X = ℓ+KγWX, by (b) (almost surely for w(t,·)-almost all v). b = Wα says ∫w(t,dv)v = ϖt, and Kγϖ < γ/q < 1. So j-fold iteration gives X_t = Σ_{i<j}(Kγϖ)^iℓ_t+remainder, of norm ≤ (Kγϖ)^j√Λt. Hence on A
 X_t = θat(Y+r), θ = K/(1-Kγϖ). (4.4)
X ≥ 0 gives Y ≥ -r on A, and off A Y ≤ -r. So A = {Y > -r} and p := X_t/α_t = θ(Y+r)_+.

**Statics.** Let P = P(Y > -r) = E Y(Y+r)_+, F_1 = E(Y+r)_+, F_2 = E(Y+r)_+² = P+rF_1. Then ϖ = E pY = θP, so θ = K+Kγθ²P. φ(t,t) = 0 reads 1 = (t/α_t)E p+KqE pY = Kθ(rF_1+qP) = Kθ(F_2+γP), so θ = Kθ²F_2+Kγθ²P. Compare: θ²F_2 = 1, and
 K = √F_2/(F_2+γP).
s ↦ s/(s²+γP) decreases for s² > γP, and F_2 > P > γP. So K < √P/(P+γP) = 1/(q√P) < √2/q = K_c, because P > ½ (r > 0). This contradicts K ≥ K_c and proves Theorem 2. ∎

## 5. Proof of Theorem 1
For K > √2 (i) holds e.l. for some T by [C, Theorem]. Let K_c ≤ K ≤ √2, and suppose there are no such η, T. Take η_j = 1/j, T_j = j². For each j the event "|x|² ≤ BS on [0,T_j], and (ii) is false for (η_j,T_j)" is not exponentially small. So as in [D, Section 1], [S, after Proposition 1], there is a finite system 𝒮_j on [0,T_j], level Λ = B, with errors ≤ 1/j, whose x lies in this event. After passing to a subsequence the same one of the two quantities, r_h or ϱ_h, is constant up to η_j on [η_jT_j,T_j/2] for all h ∈ [η_j,1], for all j.
Take λ_j = j^{3/2}: λ_j → ∞, T_j/λ_j → ∞, η_jT_j/λ_j → 0. Let (Z,X,M,w) be a limit system of the rescaled systems along a subsequence. ‖sup|X^{true}-X̂|‖ is small and ‖X̂_{t'}-X̂_t‖ = ‖Z_{t'}-Z_t‖ before the limit [S, Proposition 1 (a), (b)], valid for all γ by [D, Section 1], covariances of Z converge, and X converges with bounded second moments, so means converge. So for all h ∈ (0,1] and t > 0
 r_h: ‖Z_{(1+h)t}-Z_t‖/(ht) is free of t; or ϱ_h: (N_{(1+h)t}-N_t)/‖Z_{(1+h)t}-Z_t‖ is free of t among the t with ‖Z_{(1+h)t}-Z_t‖ > 0 (there the quotients converge).
Let h → 0. In the first case a_t is a.e. constant. In the second case ‖Z_{(1+h)t}-Z_t‖ > 0 for small h if a_t > 0, and for a.e. such t the quotient tends to n_t/a_t. So ϱ is constant on {a > 0}, and it is 0 on {a = 0}. In both cases (H) holds. This contradicts Theorem 2. ∎

## 6. Scope
- All γ ∈ (0,1), all K ≥ K_c, K_c included, all levels B. No computer-assisted step. η, T are not explicit.
- Growth past B is not proved for every γ: a bounded regime in which a = rms and ϱ = mean/rms both keep varying on the log-time scale, and are not similarly ordered, is not excluded.
- (i) alone holds e.l. for γ ≤ 0.175 [D], for K > K_2(γ) [L], and for γ > γ_1(B) [N, Theorem 1].
- (H) enters only through Lemma 2, for the measures δ_te^{τW}.
- Theorems 2, 3 describe limit systems, which exist only if growth fails for some level. They do not assert that such systems exist.
- Quoted, not reproved: [D, Section 1, Section 4 (Energy)], [N, Section 1, Lemmas 1 to 3, Theorem 2], [S, Proposition 1], [C, Theorem].
