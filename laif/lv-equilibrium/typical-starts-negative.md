# Convergence from typical starts for negative correlation, -1 < γ ≤ 0, whole range (1+γ)K²α_* < 1

[P] = [typical-starts-exponential.md](typical-starts-exponential.md), [CG] = [convergence-general.md](convergence-general.md), [LS] = [law-stability-general.md](law-stability-general.md), [UG] = [uniqueness-general.md](uniqueness-general.md), [GC] = [global-convergence.md](global-convergence.md). Theorem A and Lemmas A1, A2 are in the appendix.

## 0. Statement

G is elliptic: Var G_ij = 1/S, Cov(G_ij,G_ji) = γ/S, Var G_ii = (1+γ)/S, different pairs independent, γ ∈ (-1,0]. a, b, R_0, m_0, 𝒦, the rates r ∈ [0,R_0]^S with |r|² ≥ m_0S, the deterministic start x(0) ∈ [a,b]^S, the systems (B,r̃), x*, x*(B,r̃), V, V^0, h and "e.l." are as in [P, Section 0]. α_*(ν) = EΦ(ρu_*(ν)) with u_* from [LS], for 0 < K < √2/(1+γ); it is the limiting proportion of surviving species. Assume
 (1+γ)K²α_*(ν) < 1 for all ν ∈ 𝒦.   (H)
In this range [CG], [LS], [UG] apply. As α_* ≤ 1, (H) holds for all rates if K < 1/√(1+γ).

**Theorem 1.** Let γ ∈ (-1,0], 0 < K < √2/(1+γ) and (H). There are ε_0, C, c > 0 depending on (γ,K,a,b,R_0,m_0) only such that for each such r and x(0), with probability ≥ 1-Ce^{-cS} the following holds for all (B,r̃) and X(0) ∈ (0,∞)^S with
 ‖B-KG‖ ≤ ε_0, |r̃-r| ≤ ε_0√S, |X(0)-x(0)|+|log X(0)-log x(0)| ≤ ε_0√S   (1)
at once: the solution X of (B,r̃) from X(0) is global, X(t) → x*(B,r̃), and for all t ≥ 0
 V(X(t))+∫_t^∞|X-x*(B,r̃)|²ds ≤ CS/log(2+t).   (2)
In particular the solution of the model (KG,r) from x(0) converges to the unique uninvadable equilibrium.

**Corollary.** With probability ≥ 1-Ce^{-cS/2} this holds at once for all x(0) in a set of at most e^{cS/2} starts in [a,b]^S fixed independently of G (union bound).

For r = 1 take 𝒦 = {δ_1} (Section 7). Let K_loc and K_typ be the solutions of 2(1+γ)K²α(K) = 1 and (1+γ)K²α(K) = 1, with K_typ(0) := √2; they are unique, as (1+γ)K²α(K) increases in K [GC, Lemma 0]. (H) is K < K_typ(γ). Below K_loc every positive start converges [GC]. Floating point values, rounded down:

| γ | 0 | -0.1 | -0.3 | -0.5 | -0.7 | -0.9 |
|---|---|---|---|---|---|---|
| K_loc | 0.790 | 0.834 | 0.949 | 1.135 | 1.496 | 2.728 |
| K_typ | 1.414 | 1.430 | 1.543 | 1.781 | 2.285 | 4.048 |
| √2/(1+γ) | 1.414 | 1.571 | 2.020 | 2.828 | 4.714 | 14.14 |

The proof combines an energy inequality for a capped system (Theorem A) with a tail bound that is free of the cap. Let x^M solve x_i' = x_i(r_i-x_i+K min((Gx)_i,M)), x^M(0) = x(0), and E_M(t) = S^{-1/2}|(Gx^M(t)-M)_+|.

**Theorem 2 (tail bound).** Let γ ∈ (-1,1) and 0 < K < √2/(1+γ). Suppose that there are κ > 0 and C_E, not depending on M, T, S, r, x(0), such that for all fixed M, T ≥ 1 it is e.l. that for all t ≤ T
 S^{-1}(V^0(x^M))' ≤ -(κ/2)|x^M-x*|²/S+C_E.   (E)
Then for all T ≥ 1, λ ≥ 1 there is C(T,λ), depending on (γ,K,a,b,R_0,m_0,κ,C_E,T,λ) only, such that for each fixed M ≥ 1 e.l.
 sup_{t≤T}E_M(t)² ≤ C(T,λ)e^{-λM}.   (3)

Under (H), (E) is the second bound of Theorem A. So for γ ≤ 0 and (H) the tail bound holds with C(T,λ) depending on (γ,K,a,b,R_0,m_0,T,λ) only.

Sections 1-5 prove Theorem 2, Section 6 deduces Theorem 1. The idea: remove species i. Then (Gx)_i is a Gaussian term plus a memory term γK∫R(t,s)x_i(s)ds, where R is the mean linear response. R is bounded free of M through a closed inequality for R itself, solved window by window in time. The factor x_i(t) in R(t,s) enters only through its mean over i, and the response of one species is bounded pathwise because its dissipation -x_i|η| has the same weight x_i as its memory force. Sections 1-5 use |γ| < 1, but neither the sign of γ nor (H). The size of K and the equilibrium x* enter only in Lemma 1, through (E) and the bound |x*|² ≤ CS, e.l. [LS, Theorem 1].

*Notation.* a, b are the ends of the interval of starts; in Sections 1 to 3 the vectors a, b are row and column i of G. In Lemmas 6 and 7 a, b are again the ends of the interval. C, c > 0 are constants, and c(·) is the smoothed cap of Section 1.

## 1. The smoothed system; conventions

Fix T, M ≥ 1 and ϖ ∈ (0,1]. Let c be the convolution of min(·,M) with a smooth even probability density supported in [-ϖ,ϖ]. Then 0 ≤ c' ≤ 1, |c''| ≤ C/ϖ, |c-min(·,M)| ≤ ϖ, and c ≤ min(·,M), as min(·,M) is concave and the density is even; so c(s) ≤ s_++1 and c ≤ M+1. Let x solve
 x_i' = x_i(r_i-x_i+Kc((Gx)_i)), x(0) as given.   (4)
0 < x_i ≤ R_M := b+R_0+K(M+1). Put g_i = (Gx)_i, c'_i(t) = c'(g_i(t)).

*Constants.* All constants may depend on κ and C_E of (E). C_M depends on (γ,K,a,b,R_0,m_0,T,M,ϖ). C_T depends on (γ,K,a,b,R_0,m_0,T), never on M, ϖ. o(1) → 0 as S → ∞ for fixed T, M, ϖ, uniformly in r, x(0), i and times in [0,T]. 𝒢 = {‖G‖ ≤ 3}, a convex set of matrices. It is e.l.: G = pΓ+p'Γᵀ with (|p|+|p'|)² ≤ 2 [UG, (Q1)] and ‖Γ‖ ≤ 2.1 e.l. E[Z;𝒢] = E[Z1_𝒢].

On 𝒢: |x| ≤ R_M√S, |x'| ≤ C_M√S.

**Lemma 1 (a priori bounds).** There are D = D_T ≥ 1 of the type C_T and ϖ_0(M,T) > 0 such that for ϖ ≤ ϖ_0 and S ≥ S_0(M,T,ϖ)
 sup_{t≤T}E[S^{-1}Σx_i(t);𝒢] ≤ D, ∫_0^TE[S^{-1}|x(t)|²;𝒢]dt ≤ D.   (5)
Also |x-x^M| ≤ C'_{M,T}ϖ√S on 𝒢 for t ≤ T, with C'_{M,T} free of ϖ.
*Proof.* For Δ = log x-log x^M: min(·,M) is 1-Lipschitz, so |Δ|' ≤ (1+3K)R_M|Δ|+Kϖ√S, Δ(0) = 0, and |x-x^M| ≤ R_M|Δ|. By (E), e.l. S^{-1}V^0(x^M(t))+(κ/2)S^{-1}∫_0^t|x^M-x*|² ≤ S^{-1}V^0(x(0))+CT ≤ C(1+T) for t ≤ T, C free of M, T. As log(ξ/s) ≤ ξ/(2s)+log 2-1, h(ξ,s) ≥ ξ/2-s log 2, and |x*|² ≤ CS e.l.; so e.l. S^{-1}Σx^M_i ≤ C(1+T), S^{-1}∫_0^T|x^M|² ≤ C(1+T). Choose ϖ_0 with C'_{M,T}ϖ_0 ≤ 1. The exceptional event contributes ≤ C_MCe^{-cS} = o(1), as x_i ≤ R_M. ∎

From now on ϖ ≤ ϖ_0(M,T).

*Linearization.* D_v is the diagonal matrix of a vector v. U(t,s), s ≤ t, is the propagator of L(t) = -D_{x(t)}+K D_{c'(t)}G D_{x(t)}: ∂_tU = L(t)U, U(s,s) = I. It is the linearization of (4) in the variables log x_i. On 𝒢, ‖L‖, ‖U‖ ≤ C_M. Put
 Q(t,s) = D_{x(t)}U(t,s)D_{c'(s)}, R(t,s) = S^{-1}tr Q(t,s), R̄(t,s) = E[R(t,s);𝒢].

*Removal of i.* G^{(i)} is G without row and column i, x^{(i)} the solution of (4) on [S]\{i} with G^{(i)} and the same rates and starts, c'^{(i)}_j = c'((G^{(i)}x^{(i)})_j), L^{(i)}, U^{(i)}, Q^{(i)} the corresponding objects, R^{(i)} = S^{-1}tr Q^{(i)}. Let a = (G_ij)_{j≠i}, b = (G_ji)_{j≠i}. (a,b) is independent of G^{(i)}; the pairs (a_j,b_j) are independent, with variances 1/S and covariance γ/S. On 𝒢, ‖G^{(i)}‖ ≤ 3 and |a|,|b| ≤ 3.

## 2. Two concentration lemmas

**Lemma 2.** Let p(t) ∈ [0,R_M]^{S-1}, m(t) ∈ [0,1]^{S-1} be continuous in t (random, they may depend on all of G) with
 |p(t)-x^{(i)}(t)|+|m(t)-c'^{(i)}(t)| ≤ C_M on 𝒢, t ≤ T.   (6)
Let Û be the propagator of -D_p+K D_mG^{(i)}D_p. Then sup_{s≤t≤T}|aᵀD_{p(t)}Û(t,s)D_{m(s)}b-γR^{(i)}(t,s)|1_𝒢 is ≤ C_M and → 0 in L², at a rate depending only on the constant in (6) and on C_M.
*Proof.* The bound is clear. *Sup norms.* E max_j(a_j²+b_j²) ≤ C log S/S. Bound 1_𝒢 by 1{‖G^{(i)}‖ ≤ 3}, condition on such a G^{(i)}, and let w¹(u,s) = U^{(i)}(u,s)D_{c'^{(i)}(s)}b, w² = G^{(i)}D_{x^{(i)}(u)}w¹. For fixed (u,s) each coordinate is a centred Gaussian variable of variance ≤ C_M/S, and w¹, w² are Lipschitz in (u,s) with constant C_M√S|b|, as |(G^{(i)}x^{(i)})'| ≤ C_M√S. A mesh of width S^{-2} and a union bound give E sup_{u,s}(|w¹|²_∞+|w²|²_∞) ≤ C_M log S/S.
*Replacement of p, m.* Let v = p-x^{(i)}, v' = m-c'^{(i)}, |v|,|v'| ≤ C_M. |D_{v(t)}a| ≤ C_M|a|_∞ and |D_{v'(s)}b| ≤ C_M|b|_∞, so on 𝒢 we may replace p(t) by x^{(i)}(t) and m(s) by c'^{(i)}(s) in the outer factors with an error C_M(|a|_∞+|b|_∞). Next Û-U^{(i)} = ∫_s^tÛ(t,u)ΔL(u)U^{(i)}(u,s)du with
 ΔL = -D_v+K D_mG^{(i)}D_v+K D_{v'}G^{(i)}D_{x^{(i)}},
so |ΔL U^{(i)}D_{c'^{(i)}(s)}b| ≤ C_M(|D_vw¹|+|D_{v'}w²|) ≤ C_M(|w¹|_∞+|w²|_∞). Hence the total replacement error is ≤ C_M(|a|_∞+|b|_∞+sup|w¹|_∞+sup|w²|_∞) → 0 in L².
*The quadratic form.* Given G^{(i)}, E aᵀQ^{(i)}b = γS^{-1}tr Q^{(i)} = γR^{(i)}. aᵀQ^{(i)}b is a quadratic form in 2(S-1) independent standard Gaussian variables with a matrix of operator norm ≤ C_M/S, so by the Hanson-Wright inequality it deviates by more than ϵ with probability ≤ 2exp(-c_M min(ϵ,ϵ²)S). Both sides are Lipschitz in (t,s) with constant C_M√S(1+|a||b|). A mesh of width S^{-2} gives the uniform statement in probability, and boundedness on 𝒢 gives L². ∎

**Lemma 3.** sup_{s≤t≤T}(|R(t,s)-R̄(t,s)|+|R^{(i)}(t,s)-R̄(t,s)|)1_𝒢 → 0 in L², uniformly in i.
*Proof.* *Comparison of two matrices.* Let G, G' ∈ 𝒢 with trajectories x, x', v = x-x', v' the difference of the vectors (c'((Gx)_j))_j and (c'((G'x')_j))_j, and Θ = sup_{t≤T}(|v|+|v'|). Then
 |R_G-R_{G'}| ≤ C_M(S^{-1/2}Θ+S^{-1}‖G-G'‖_*), ‖·‖_* the nuclear norm.   (7)
For U_G-U_{G'} = ∫U_G(L_G-L_{G'})U_{G'}, and L_G-L_{G'} is a sum of terms K_1D_vK_2, K_1D_{v'}K_2, K_1(G-G')K_2 with ‖K_1‖‖K_2‖ ≤ C_M; and |tr(K_1D_vK_2)| ≤ ‖K_2K_1‖Σ|v_j| ≤ C_M√S|v|, |tr(K_1(G-G')K_2)| ≤ C_M‖G-G'‖_*. The outer factors are treated in the same way.
*Concentration.* For two matrices in 𝒢, |(G-G')x'| ≤ R_M√S‖G-G'‖_F, so by Gronwall's lemma for log x-log x' and the bound C/ϖ for the second derivative of c, Θ ≤ C_M√S‖G-G'‖_F. Also ‖·‖_* ≤ √S‖·‖_F. So by (7) R(t,s) is Lipschitz on 𝒢 with constant C_M in ‖·‖_F. Let F̃ be a bounded extension from 𝒢 to all matrices with the same constant, |F̃| ≤ C_M (McShane's extension, truncated). |E F̃-E[R(t,s);𝒢]| ≤ C_MP(𝒢^c) = o(1). G is a linear image of a standard Gaussian vector under a map of norm ≤ C/√S, so Gaussian concentration gives P(|R(t,s)-R̄(t,s)| > ϵ, 𝒢) ≤ 2e^{-c_Mϵ²S} for S large. R and R̄ are Lipschitz in (t,s) with constant C_M√S on 𝒢; use a mesh as before.
*R^{(i)}.* Let G' be G with row and column i replaced by 0. Its solution x' is x^{(i)} on [S]\{i}, and |R_{G'}-R^{(i)}| ≤ C_M/S. G-G' has rank ≤ 2 and norm ≤ 6, so ‖G-G'‖_* ≤ 12. For j ≠ i, (Gx)_j-(G'x')_j = (G^{(i)}(x-x^{(i)}))_j+b_jx_i, and |bx_i| ≤ 3R_M. So by Gronwall's lemma
 (Σ_{j≠i}|x_j-x_j^{(i)}|²)^{1/2}+(Σ_{j≠i}|c'_j-c'^{(i)}_j|²)^{1/2} ≤ C_M on 𝒢.   (8)
The coordinates j = i of v, v' are ≤ R_M+1. So Θ ≤ C_M, and |R-R^{(i)}| ≤ C_MS^{-1/2} on 𝒢 by (7). ∎

## 3. One species: its growth rate and its own response

Let N_i(t) = Σ_{j≠i}G_ijx_j^{(i)}(t). Given G^{(i)}, N_i is a centred Gaussian process with variance σ_i(t)² = S^{-1}|x^{(i)}(t)|². Let η_i(t) = U_ii(t,s).

**Lemma 4.** There are random variables ε_i ≥ 0 with ε_i ≤ C_M on 𝒢 and max_iE[ε_i²;𝒢] → 0 such that on 𝒢 for all s ≤ t ≤ T, with functions |e_i(t,u)|,|e'_i(t,u)| ≤ ε_i,
 g_i(t) = N_i(t)+G_iix_i(t)+K∫_0^t(γR̄(t,u)+e_i(t,u))x_i(u)du,   (9)
 ∂_tη_i = -x_iη_i+Kc'_iG_iix_iη_i+K²c'_i∫_s^t(γR̄(t,u)+e'_i(t,u))x_i(u)η_i(u)du, η_i(s) = 1.   (10)
*Proof.* (9): For j ≠ i let δ_j = log x_j-log x^{(i)}_j, p_j = ∫_0^1x^{(i)}_je^{θδ_j}dθ, m_j = ∫_0^1c'((1-θ)(G^{(i)}x^{(i)})_j+θ(Gx)_j)dθ. So x_j-x^{(i)}_j = p_jδ_j and c((Gx)_j)-c((G^{(i)}x^{(i)})_j) = m_j[(G^{(i)}D_pδ)_j+b_jx_i]. Hence
 δ' = (-D_p+K D_mG^{(i)}D_p)δ+K D_mb x_i, δ(0) = 0,
 D_{p(t)}δ(t) = K∫_0^tD_{p(t)}Û(t,u)D_{m(u)}b x_i(u)du.
p_j lies between x_j^{(i)} and x_j, and |m_j-c'^{(i)}_j| ≤ (C/ϖ)|(Gx)_j-(G^{(i)}x^{(i)})_j|; so (6) holds by the proof of (8). As g_i = N_i+G_iix_i+aᵀD_pδ, Lemmas 2 and 3 give (9).
(10): Column i of U(·,s) has the entries η_i and η_j, j ≠ i, with η_j(s) = 0 and
 (η_j)' = (-D_{x}+K D_{c'}G^{(i)}D_{x})(η_j)+K D_{c'}b x_iη_i, ∂_tη_i = -x_iη_i+Kc'_i(G_iix_iη_i+aᵀ(x_jη_j)_j),
x and c' restricted to j ≠ i in the first equation. So aᵀ(x_jη_j)_j = K∫_s^taᵀD_{p(t)}Û(t,u)D_{m(u)}b x_iη_i(u)du with p = (x_j), m = (c'_j), and (6) is (8). In Lemma 2 the supremum over all s ≤ t is taken, so ε_i does not depend on s. ∎

## 4. A bound for the response free of M

**Proposition 5.** There is Ĉ = Ĉ_T, depending on (K,T,D) only, such that for S ≥ S_0(M,T,ϖ): |R̄(t,s)| ≤ Ĉ for all 0 ≤ s ≤ t ≤ T.
*Proof.* Call i *regular* on 𝒢 if ε_i ≤ ½ and K|G_ii| ≤ ½. The probability that G ∈ 𝒢 and i is not regular is o(1), uniformly in i. As |γ|, c'_i ≤ 1, by (10) for regular i on 𝒢
 |η_i|' ≤ -½x_i|η_i|+K²∫_s^t(|R̄(t,u)|+½)x_i|η_i|(u)du a.e., |η_i(s)| = 1.   (11)
Let τ = T/n with 64K²τD ≤ 1, n = n(K,T,D). For d ≥ 1 let P_d = sup{|R̄(t,s)|: 0 ≤ s ≤ t ≤ T, t-s ≤ dτ}, finite for each S, and P̃_d = P_d+½.
*Deterministic bounds for one species.* Given s, let I_j = [s+jτ,s+(j+1)τ]∩[0,T], m_j = sup_{I_0∪…∪I_j}|η_i|, m_{-1} = 1, A_j = ∫_{I_j}x_i|η_i|. For t ∈ I_j, u ∈ I_l one has t-u ≤ (j-l+1)τ. Integration of (11) from the start t_j of I_j gives, for t ∈ I_j,
 |η_i(t)|+½∫_{t_j}^tx_i|η_i| ≤ m_{j-1}+K²∫_{I_j}∫_s^{t'}(|R̄(t',u)|+½)x_i|η_i|(u)du dt'.
The two terms on the left, taken separately, give
 m_j ≤ B_j, A_j ≤ 2B_j, B_j := m_{j-1}+K²τΣ_{l=0}^jP̃_{j-l+1}A_l.   (12)
*From one species to R̄.* |R(t,s)| ≤ S^{-1}Σx_i(t)|U_ii(t,s)|. If |U_ii(t,s)| ≤ m̂_{d-1} for all regular i on 𝒢 and all t-s ≤ dτ, with a deterministic number m̂_{d-1}, then by (5)
 P_d ≤ D m̂_{d-1}+C_M max_iP(i not regular, 𝒢) ≤ D m̂_{d-1}+½ for S ≥ S_0.   (13)
Here S_0 is chosen once, with C_Mmax_iP(i not regular, 𝒢) ≤ ½. Regularity contains the supremum over all s ≤ t ≤ T, so one S_0 serves all windows.
*d = 1.* For τ' ∈ [0,τ] let p(τ') = sup{|R̄(t,s)|: t-s ≤ τ'}. It is continuous (for fixed S), and p(0) ≤ D as U(s,s) = I. As long as p(τ') ≤ 3D, (12) with τ' for τ and j = 0 gives, since p+½ ≤ 4D, B_0 ≤ 1+K²τ·4D·2B_0 ≤ 1+B_0/8, so B_0 ≤ 8/7 and by (13) p(τ') ≤ (8/7)D+½ < 2D. By continuity P_1 ≤ 2D, m̂_0 = 8/7, A_0 ≤ 16/7.
*d ≥ 2.* Suppose P_l (l < d) and m_j ≤ m̂_j, A_j ≤ Â_j (j ≤ d-2) are bounded by numbers depending on (K,T,D) only. Put H_d = m̂_{d-2}+K²τΣ_{l=1}^{d-2}P̃_{d-l}Â_l. By (12) with j = d-1
 B_{d-1} ≤ H_d+K²τ(16/7)P̃_d+K²τP̃_1·2B_{d-1} ≤ H_d+K²τ(16/7)P̃_d+B_{d-1}/8,
so B_{d-1} ≤ (8/7)H_d+(128/49)K²τP̃_d =: m̂_{d-1}. With (13) and K²τD ≤ 1/64, P_d ≤ (8/7)D H_d+½+(P_d+½)/24, so P_d ≤ 2D H_d+1. This bounds P_d, and then m̂_{d-1} and Â_{d-1} = 2m̂_{d-1}, by numbers depending on (K,T,D) only. After n steps the claim follows with Ĉ = P_n. ∎

## 5. Tails free of M: proof of Theorem 2

**Lemma 6.** Call i *good* on 𝒢 if ε_i ≤ 1 and (1+K)|G_ii|R_M ≤ 1. For S ≥ S_0, on 𝒢 for good i and t ≤ T
 g_i(t) ≤ |N_i(t)|+C_T(1+Z_i), Z_i = ∫_0^T|N_i(s)|ds.   (14)
*Proof.* Let X_i(t) = ∫_0^tx_i. By (9) and Proposition 5, |g_i(t)| ≤ |N_i(t)|+1+K(Ĉ+1)X_i(t). As c(g) ≤ g_++1,
 log x_i(t)+X_i(t) ≤ |log b|+(R_0+2K)T+KZ_i+K²(Ĉ+1)∫_0^tX_i =: Ψ(t), Ψ nondecreasing.
If x_i(t) ≥ 1, X_i(t) ≤ Ψ(t). If x_i(t) < 1, let s < t be the last time with x_i(s) = 1; then X_i(t) ≤ X_i(s)+T ≤ Ψ(t)+T; if there is none, X_i(t) ≤ T. So X_i(t) ≤ C_T(1+Z_i)+K²(Ĉ+1)∫_0^tX_i, and Gronwall's lemma gives X_i ≤ C_T(1+Z_i). ∎

**Lemma 7.** Let Y = S^{-1}|x|², Ȳ(t) = E[Y(t);𝒢]. There is Y_T ≥ 1 of the type C_T with Ȳ(t) ≤ Y_T for t ≤ T, S ≥ S_0; and P(sup_{t≤T}σ_i(t)² > 2Y_T, ‖G^{(i)}‖ ≤ 3) = o(1).
*Proof.* On 𝒢, Y is C_M-Lipschitz in ‖·‖_F (Section 2) and in t, so sup_t|Y-Ȳ|1_𝒢 → 0 in L² by concentration, and |σ_i²-Y| ≤ C_MS^{-1/2} on 𝒢 by (8). {‖G^{(i)}‖ ≤ 3}\𝒢 has probability ≤ Ce^{-cS}, and σ_i ≤ R_M. So
 sup_{t≤T}|σ_i²-Ȳ|·1{‖G^{(i)}‖ ≤ 3} → 0 in L^p for all p < ∞, uniformly in i.   (15)
The second claim follows from the first. For the first, 2s²(k-s) ≤ (8/27)k³ (s,k ≥ 0) gives
 Y' = 2S^{-1}Σx_i²(r_i-x_i+Kc(g_i)) ≤ 2(R_0+K)Y+K³S^{-1}Σ_{good}(g_i)_+³+C_MS^{-1}#{i not good}.
Given G^{(i)}, N_i is Gaussian, and 1_𝒢 ≤ 1{‖G^{(i)}‖ ≤ 3}. So by (15) E[|N_i(t)|³;𝒢] ≤ CȲ(t)^{3/2}+o(1), and by Minkowski's inequality and (5)
 E[Z_i³;𝒢]^{1/3} ≤ ∫_0^T(CȲ^{1/2}+o(1))ds ≤ C(TD)^{1/2}+o(1).
With (14), Ȳ' ≤ C_T(1+Ȳ^{3/2}) for S ≥ S_0. So (log(1+Ȳ))' ≤ C_T(1+(1+Ȳ)^{1/2}), and ∫_0^T(1+Ȳ)^{1/2} ≤ (T(T+D))^{1/2}. As Ȳ(0) ≤ b², Ȳ ≤ Y_T. ∎

*Proof of Theorem 2.* Fix T, λ, M; let ϖ ≤ ϖ_0(M,T).
*Mean.* From here on "good" also contains the condition sup_tσ_i² ≤ 2Y_T; by Lemma 7 still max_iP(i not good, 𝒢) = o(1). By (14), the inequalities of Cauchy-Schwarz and Jensen, and conditioning on G^{(i)}, for good i
 E[e^{λg_i(t)}1_{good};𝒢] ≤ e^{λC_T}(E e^{2λ|N_i(t)|}1{σ² ≤ 2Y_T})^{1/2}(T^{-1}∫_0^TE e^{2λC_TT|N_i(s)|}1{σ² ≤ 2Y_T}ds)^{1/2} ≤ C_1(T,λ),
free of M, ϖ. With (s-M)_+² ≤ 2λ^{-2}e^{λ(s-M)} the good i contribute ≤ 2C_1(T,λ)e^{-λM} to E[S^{-1}Σ(g_i-M)_+²;𝒢]. On 𝒢 |g_i| ≤ |N_i|+C_M by (9), so g_i has a fourth moment ≤ C_M on 𝒢, and the other i contribute ≤ C_M(max_iP(i not good,𝒢))^{1/2} = o(1). So for S ≥ S_0, F(t) := S^{-1/2}|(Gx(t)-M)_+| satisfies E[F(t)²;𝒢] ≤ 3C_1(T,λ)e^{-λM} for t ≤ T.
*Concentration.* On 𝒢 F(t) is Lipschitz with constant C_M in G (‖·‖_F) and in t, by |Gx-G'x'| ≤ 3|x-x'|+R_M√S‖G-G'‖_F and Section 2. By Gaussian concentration with deviation e^{-λM/2}/4 (extension from 𝒢 as in Lemma 3) and a finite mesh of [0,T] with mesh error at most e^{-λM/2}/4, e.l. sup_{t≤T}F(t) ≤ (3C_1(T,λ))^{1/2}e^{-λM/2}+e^{-λM/2}.
*Return to x^M.* By Lemma 1 on 𝒢 E_M(t) ≤ F(t)+3C'_{M,T}ϖ. Choose ϖ = ϖ(M,T,λ) ≤ ϖ_0 with 3C'_{M,T}ϖ ≤ e^{-λM/2}. This gives (3) with C(T,λ) = 6C_1(T,λ)+8. ∎

## 6. Proof of Theorem 1

The order of choice is: δ; T_1(δ); λ; M; then ε_0 and the tolerances. We go through [P, Sections 3-5] with Theorem A for [P, Lemma 7] and Theorem 2 for [P, Lemma 8].

*[P, Lemma 9].* Let T ≥ 1, δ ∈ (0,1]. Theorem A gives e.l. on [0,T] S^{-1}(V^0(x^M))' ≤ -κ|y|²/S+CE_M+ε, y = x^M-x*. By Theorem 2 with λ = 1, for M ≥ M_0(T,δ) and ε small, T(C sup E_M+ε) ≤ δ/2 and T sup E_M² ≤ 1 e.l. These are the only properties of E_M that the proof uses. The constants C_1, C_2, C' there and so T_1 = T_1(δ) = 2^{j_0+1} depend on (γ,K,a,b,R_0,m_0,δ) and not on M. So for each fixed M ≥ M_0(δ), e.l. V^0(x^M(T_1)) ≤ δS, V^0(x^M) ≤ CS on [0,T_1], ∫_0^{T_1}|x^M|² ≤ C_{T_1}S. Then also Σx^M_i ≤ CS on [0,T_1] (h(ξ,s) ≥ ξ/2-s log 2).

*[P, Lemma 10].* The proof uses ‖G‖ ≤ 3 and ‖KG_JJ‖ ≤ 1/8 for all |J| ≤ ηS, e.l. The second holds for the elliptic G = pΓ+p'Γᵀ, as it holds for Γ with K replaced by √2K. With T = T_1, x̃ = x^M, q = K(Gx̃-M)_++(B-KG)x̃+r̃-r, one has ∫_0^T|q|² ≤ 3K²S∫_0^TE_M²+C_Tε_0²S, and (8) there reads
 𝒫/S ≤ C_T M e^{C_3MT}sup_{t≤T}E_M²+C_{M,T}ε_0², C_3 free of M, T.
Apply Theorem 2 with λ = 2C_3T+1: e.l. the first term is ≤ C_TC(T,λ)M e^{-C_3MT-M}, which tends to 0 as M → ∞, because C_T, C(T,λ) do not depend on M. First M is chosen large, then ε_0 small. The rest of the proof is unchanged (Σx̃_i ≤ CS from the previous step). So for each ε > 0 there are M and ε_0 such that e.l. for all data (1), for t ≤ T_1: X exists, |V^0(X(t))-V^0(x^M(t))| ≤ εS, |log X(t)|² ≤ C_TS, ΣX_i(t) ≤ C_TS.

*[P, Section 5].* It uses these two lemmas and [CG, Theorem 2], which holds for all γ ∈ (-1,1), 0 < K < √2/(1+γ): e.l., for all (B,r̃) near (KG,r) at once, V(X(s)) ≤ r_*S implies global existence after s, convergence to x*(B,r̃), ∫_s^∞|X-x*(B,r̃)|² ≤ C_6V(X(s)) and V(X(t)) ≤ C_6V(X(s)) for t ≥ s. The choice r_1 = r_*/C_6, δ = r_1/4, the change of the reference point and the derivation of (2) are the same word for word. All e.l. events are finitely many, have fixed parameters, and depend on G, r, x(0) only. Uniqueness of the uninvadable equilibrium of (KG,r) is [UG, Theorem]. ∎

## 7. Scope

- Range: (H), that is (1+γ)K²α_* < 1 on 𝒦. (H) is used only through Theorem A. Sections 2-5 hold for every γ ∈ (-1,1) and K > 0 for which (5) holds with D free of M: for such parameters the tail bound (3) follows.
- 𝒦 = {ν on [0,R_0]: ∫ρ²dν ≥ m_0}. For a smaller W_2-compact class (for example a neighbourhood of δ_1 for rates near 1) the statement and proof are the same with (H) on that class.
- ε_0, C, c are not explicit. They degenerate as (1+γ)K²α_* → 1, γ → -1, a → 0, b, R_0 → ∞, m_0 → 0. Ĉ_T and Y_T grow very fast with T_1.
- Starts depending on G, beyond (1) and the Corollary, are not covered. The case (1+γ)K²α_* ≥ 1 and γ > 0 away from 0 are not covered.
- Quoted: [P, Lemmas 1 to 7 (in the appendix), 9 and 10, Section 5]; [CG, Theorem 2]; [LS, Theorem 1]; [UG, Theorem and (Q1)]; Gaussian concentration, the Hanson-Wright inequality.

## Appendix: the energy inequality

In this appendix q = 1+γ ∈ (0,1], u_*, z_* ≥ 1, v_* = u_*^{-2} are from [LS], y = x^M-x*, and Lemmas 1 to 10 are those of [P].

**Theorem A.** Let γ ∈ (-1,0] and (1+γ)K²α_*(ν) < 1 for all ν ∈ 𝒦, and κ = ¼min_𝒦(1-(1+γ)K²α_*) > 0. For fixed M, T and ε ∈ (0,1], with probability ≥ 1-Ce^{-cS} for all t ≤ T
 S^{-1}(V^0(x^M))' ≤ -κ|y|²/S+C E_M+ε, and S^{-1}(V^0(x^M))' ≤ -(κ/2)|y|²/S+C, C free of M, T, ε.

### A.1 The antisymmetric part drops out

Let Γ_1 have independent N(0,1/S) entries, and let 𝖠 be antisymmetric with N(0,1/S) entries above the diagonal, independent of Γ_1. Then
 G = √q Γ_1+√|γ| 𝖠   (A1)
is elliptic with parameter γ (variances q+|γ| = 1 off the diagonal, q on it, covariance -|γ|/S). Given the model matrix G we draw (Γ_1,𝖠) from its conditional law.
As y·𝖠y = 0, y·𝖠x^M = y·𝖠x*. So with b_i = r_i+K√|γ|(𝖠x*)_i
 (V^0)' ≤ Σy_i(U'_i-x^M_i)+KΣx*_i((Gx^M)_i-M)_+, U'_i = b_i+K√q(Γ_1x^M)_i, u*_i = b_i+K√q(Γ_1x*)_i.   (A2)
By Lemma 6(a) the first sum is ≤ -½|y|²+½ΣJ(U'_i,u*_i).

**Lemma A1.** Put Y_i = z_*x*_i-w_i and Y'_i = Y_i+K√q(Γ_1y)_i. Then J(U'_i,u*_i) ≤ J(Y'_i,Y_i).
*Proof.* Omit i. x* = Y_+/z_*, u* = x*-w = Y-ζx*, ζ = z_*-1 ≥ 0, U' = u*+K√q(Γ_1y)_i = Y'-ζx*. So J(U',u*) = (U'_+)²+x*²-2U'x* and J(Y',Y) = (Y'_+)²+(z_*x*)²-2Y'z_*x*. U' ≤ Y'.
If U' ≥ 0, both are equal to (Y'-z_*x*)². If U' < 0 ≤ Y', J(U',u*) = (x*-U')²-U'² = (z_*x*-Y')²-U'² ≤ J(Y',Y). If Y' < 0, J(Y',Y)-J(U',u*) = (z_*²-1)x*²-2ζx*Y'-2ζx*² = ζ²x*²-2ζx*Y' ≥ 0. ∎

### A.2 The Gaussian law

**Lemma A2.** For fixed M, T, ε, e.l. for all t ≤ T emp(r_i,Y_i-r_i,K√q(Γ_1y(t))_i) is ε-close in W_2 to ν_S⊗N(0,Σ(t)), Σ_11 = v_S = K²|x*|²/S, Σ_22 = K²q|y|²/S.
*Proof.* *Conditioning.* Extend P_{x,w} to (Γ_1,𝖠): the law given KGx = x-r-w. e = x/|x|, P = I-eeᵀ. Γ_1P is independent of (Γ_1e,𝖠), and the condition involves only Γ_1e and 𝖠e. So under P_{x,w}
 Γ_1 = (Γ_1e)eᵀ+Γ'P, Γ' with independent N(0,1/S) entries, independent of (Γ_1e,𝖠).   (A3)
*The vector a^1 = √S Γ_1e.* Let a^2 = √S 𝖠e. a^1 ~ N(0,I), a^2 ~ N(0,P), and g* := √S Ge = √q a^1+√|γ|a^2 is fixed. On e^⊥ this is a rotation of two independent standard vectors, and e·a^2 = 0. So with a standard Gaussian vector n, independent of Γ', whose component along e is fresh noise,
 a^1 = √q Pg*+√|γ|Pn+q^{-1/2}(e·g*)e = √q g*+√|γ|n+e[(|γ|/√q)(e·g*)-√|γ|(e·n)].   (A4)
Let ĝ = (Y-r)/√v_S (Lemma 2). As KGx = x-r-w = Y-r-(z_*-1)x, g* = ĝ-(z_*-1)x/√v_S = ĝ-(z_*-1)√S e/K. And e·g*/√S = x·(x-r-w)/(K|x|²) = (1-a)/K, a = x·r/|x|², where a is close to a_* = z_*-β_*/z_* on good pairs, 1-a_* = 1-z_*+β_*/z_* = qβ_*/z_*, as z_*-1 = |γ|β_*/z_*. So the coefficient of √S e in √q g*+(|γ|/√q)(e·g*)e is close to
 (√q/K)[-(z_*-1)+|γ|β_*/z_*] = 0.
So |a^1-√qĝ-√|γ|n| ≤ ε''√S e.l., uniformly over good pairs.
*Adapted vectors.* Let x̂ be the grid scheme of Lemma 5. x̂(t_{m+1}) is a function of x̂(t_m) and Gx̂(t_m) = √qΓ_1x̂(t_m)+√|γ|𝖠x̂(t_m), so of 𝖠, Γ_1e and the vectors Γ_1x̂(t_l), l ≤ m. The induction in Lemma 4, with (𝖠,Γ_1e) added to the fixed data (allowed by (A3)), gives: ξ^j = √SΓ_1q^j are independent N(0,I) vectors, independent of (𝖠,Γ_1e), so of n. By Lemma 1(b) emp(r_i,ĝ_i,n_i,ξ^1_i,…) is e.l. close to ν_S⊗N(0,I). Y-r = √v_Sĝ, and Γ_1x̂(t_m), Γ_1x are linear combinations of a^1 and the ξ^j, with bounded coefficients, the coordinates in an orthonormal system divided by √S. So the claim holds for the grid vectors under P_{x,w}, with Σ_22 = K²q|x̂(t_m)-x|²/S since √qĝ+√|γ|n is standard. The passage from the grid to all t is as in Lemma 5 (‖Γ_1‖, ‖𝖠‖ ≤ C e.l.).
*Transfer.* Let 𝖡 be the exceptional event, now for (Γ_1,𝖠,x,w), P_{x,w}(𝖡) ≤ C_1e^{-c_1S}. The conditional probability π(G,x,w) of 𝖡 given G satisfies P_{x,w}(π > e^{-c_1S/2}) ≤ C_1e^{-c_1S/2}. The conditional law of (Γ_1,𝖠) given G is the same under P_{x,w} and in the model, as KGx is a function of G. So Lemma 3 (its proof holds for every γ, with ĝ = (z_*x-w-r)/√v_S from Lemma 2 in the definition of 𝒩(ε')) applied to {π > e^{-c_1S/2}} gives P(𝖡 at (x*,w)) ≤ C'e^{-c'S}. ∎

*Proof of Theorem A.* By (A2), Lemmas 6(a), A1, A2, e.l. S^{-1}ΣJ(U'_i,u*_i) ≤ E J(ρ+g',ρ+g)+ε with g = Σ_11^{1/2}N_1, E(g-g')² = K²q|y|²/S. As ρ ≥ 0, Lemma 6(b) bounds this by φ(v_S)K²q|y|²/S+ε, and φ(v_*) = α_*. The remaining steps are those of Lemma 7. ∎
