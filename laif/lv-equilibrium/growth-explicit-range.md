# Growth from typical starts at and above the limit for correlation up to 1/60

Quoted: [S] [growth-small-correlation.md](growth-small-correlation.md), [C] [unbounded-growth-correlated.md](unbounded-growth-correlated.md), [T] [growth-in-bounded-time.md](growth-in-bounded-time.md).
Setting: x_i' = x_i(1-x_i+K(Gx)_i), Var G_ij = 1/S, Cov(G_ij,G_ji) = γ/S, Var G_ii = q/S, q = 1+γ, K_c = √2/q, x(0) ∈ [a,b]^S independent of G, 0 < a ≤ min(1,b). "e.l.", "admissible", ‖·‖, E, φ_0 = (2π)^{-1/2} as in [S].

**Theorem.** Let 0 < γ ≤ γ_1 := 1/60 and K ≥ K_c. For each B ≥ 1 there is T = T(B,γ,K,a,b) such that
e.l. |x(t)|² > BS at some t ≤ T before the end of the interval of existence.

The proof is computer-assisted at one place: the numerical inequality (N) of Section 5, for a finite list of integrals. It is proved by `sim/growth_explicit_range.py` with one-sided discretization bounds: constants, chords and Gaussian weights in ball arithmetic, the recursion for the tails in double precision with explicit bounds for all rounding errors. The value is at most 0.961, and less than 1 is needed.
In [S] the same growth is proved for γ ≤ γ_0 with an absolute γ_0 > 0 that is not computed.

*Idea.* The structure is that of [S]: a defect e of the direction, an overlap m, the inequality e ≤ c_0 m+..., and m = O(e). New are sharp constants.
(1) The recursion of [S, Lemma 2] is solved exactly, which gives the factor c_0 ≈ √2γ. (2) As X ≥ KZ and K ≈ √2, only one of the two defects enters the bound for the turning angle; this divides θ³ by almost 4.
(3) The supremum of the Gaussian process is compared (Sudakov-Fernique) with a hierarchical process whose maximum has a distribution given by an exact recursion. No entropy bound is used.

For K > √2 use [C, Theorem]. So K_c ≤ K ≤ √2 below. Constants: D := 1.46626 (upper bound of the kernel mass), κ := 1/(1-√2γ_1D) ≤ 1.0358,
 c_0 := √2γ_1/((1-γ_1)(1-√2γ_1D)) ≤ 0.02483. One has √2+√2γ_1D² < D. All three are used for all γ ≤ γ_1, K ≤ √2.

## 1. The one-species description

**Proposition 1.** [S, Proposition 1] holds for γ ≤ γ_1, K_c ≤ K ≤ √2, with "mass ≤ 2K" in (e) replaced by "mass ≤ D".
*Proof.* γ_1 ≤ 1/20 is the condition of [S]. The mass enters [S] in two places. (i) The response D_p to a pulse satisfies D_p ≤ K+Kγ(D_p+C_Mϑ)², causally. As K+KγD² ≤ √2+√2γ_1D² < D, induction over the cells gives D_p ≤ D for ϑ small. (ii) The Volterra equation [S, (4)] keeps masses ≤ D by the same inequality. The rest of that proof uses 2K²γ ≤ 1/5 and upper bounds of the masses only; 2K²γ ≤ 4/60. ∎

Suppose the Theorem fails for (γ,K) and level B = Λ. As in [S, "Notation from here on"], for each T, ε there are S, x(0), G with T admissible and the objects X̂, Z, M, w. Notation of [S]:
σ_t = ‖X̂(t)‖, p_t = X̂(t)/σ_t, Y_t = Z(t)/σ_t ~ N(0,1), ρ_t = t/σ_t, m(t) = E p_t(Y_t)_-, 1-e(t) = √2E p_t(Y_t)_+, so ‖p_t-√2(Y_t)_+‖² = 2e(t).
From [S]: σ_t ≥ c_1t for t large, σ_t ≤ √Λt+ε; each fixed error divided by σ_t is ≤ μ for t ≥ t_1, where μ > 0 is as small as we like. C is a constant that does not depend on μ, T, ε.
Facts used, with vectors err, ‖err‖ ≤ Cμ:
 (1.1) X̂ is nondecreasing; so for u ≤ t, g := σ_u/σ_t ≤ 1: p_t ≥ gp_u ≥ 0 and cosθ := E Y_uY_t = E p_up_t ≥ g.
 (1.2) p_t ≥ K(Y_t)_+ - |err|. (X ≥ F-log_+(x/a), F(t) = t+K(Z+γM)+err, M ≥ -err, X̂ ≥ 0.)

## 2. The basic inequality

**Lemma 2.** For t_1 ≤ t ≤ T: e(t)+√2φ_0ρ_t ≤ c_0m(t)+Cμ. Hence e(t)+√2φ_0ρ_t ≤ c_0²+C√μ.
*Proof.* As in [S, Lemma 2] put f(u) = E X̂(u)(Y_t)_+/σ_t ≥ 0, R(u) = E X̂(u)X̂(t)/σ_t² ≥ 0 for u ≤ t. By [S, (7), (8)]
 f(u) ≥ φ_0u/σ_t+(K/2)R(u)+Kγ(wf)(u)-μ, wR ≥ f-m(t)-μ. (2.1)
a_j := (w^jf)(t). Drop the first term, use K ≥ K_c, R ≥ 0, wf ≥ 0, apply w^j (mass ≤ D^j): with m' = m(t)+Cμ, for j ≥ 1
 a_j ≥ (K_c/2)a_{j-1}+K_cγa_{j+1}-(K_c/2)D^{j-1}m'.
Multiply by q; qK_c = √2, q = 1+γ: with b_j = a_j-a_{j-1}/√2 this reads b_j-√2γb_{j+1} ≥ -D^{j-1}m'/√2. (Indeed b_j-√2γb_{j+1} = (1+γ)a_j-a_{j-1}/√2-√2γa_{j+1}.) Iterate:
 b_1 ≥ (√2γ)^Jb_{J+1}-(m'/√2)Σ_{j<J}(√2γD)^j, and b_{J+1} ≥ -a_J/√2 ≥ -D^J. As √2γD < 1, J → ∞ gives a_1 ≥ a_0/√2-m'/(√2(1-√2γD)).
(2.1) at u = t, where R = 1 and a_0 = f(t) = (1-e)/√2: a_0(1-Kγ/√2) ≥ φ_0ρ_t+K/2-Kγm'/(√2(1-√2γD))-μ. Multiply by √2, and use K/√2-(1-Kγ/√2) = Kq/√2-1 ≥ 0:
 (1-Kγ/√2)e+√2φ_0ρ_t ≤ Kγm'/(1-√2γD)+Cμ. Divide by 1-Kγ/√2 ∈ [1-γ_1,1].
Second claim: m ≤ ‖p1{Y<0}‖‖Y_-‖ ≤ √(2e)/√2 = √e. So e ≤ c_0√e+Cμ, √e ≤ c_0+C√μ. ∎

## 3. The turning angle

Let I = [t_*,T] ⊂ [t_1,T] and let ē ≥ sup_I e+3Cμ (C from (1.2) and below), ē ≤ 6.3·10^{-4}. For u ≤ t in I let g = σ_u/σ_t = e^{-Δ}, θ ∈ [0,π/2] as in (1.1), χ = 2sin(θ/2) = ‖Y_u-Y_t‖.
For a ∈ (0,1], j(x) = x-sin x cos x, b² = 1+a²-2a cosθ, ω = arg(cosθ-a+i sinθ):

**Lemma 3.** (i) E(a(Y_u)_+-(Y_t)_+)_+² = [b²j(ω-θ)+a²j(θ)]/(2π) =: 𝓔(a,θ). It is nondecreasing in a and in θ ∈ [0,π/2], and
 𝓔(a,θ) ≥ 𝓔_0(a,χ) := a² sin³θ(1+a/b)/(3π), b² = (1-a)²+aχ², sinθ = χ√(1-χ²/4).
(ii) 𝓔(g/(1+γ_1),θ) ≤ ē and 𝓔(g,θ) ≤ (1+g)²ē. (iii) χ² ≤ 2(1-g) ≤ 2Δ.
*Proof.* (i) Polar coordinates: Y_u = r cosφ, Y_t = r cos(φ+θ), E r² = 2, φ uniform. The integrand is nonzero for cosφ > 0, a cosφ > cos(φ+θ). There a cosφ-cos(φ+θ) = b sin(φ-φ_1), φ_1 = π/2-ω, for φ ∈ (φ_1,π/2-θ), and the integrand is (a cosφ)² for φ ∈ (π/2-θ,π/2). ∫_0^ψsin² = j(ψ)/2 gives the formula, ψ = ω-θ ∈ [0,π].
Monotone in a: clear. In θ: the function f(y,z) = (ay_+-z_+)_+² has ∂_yf Lipschitz with ∂_z∂_yf = -2a1{0<z<ay} a.e., so by Plackett's identity the derivative in cosθ is -2aP(0<Y_t<aY_u) ≤ 0.
Lower bound: j(x) ≥ (2/3)sin³x on [0,π], since j' = 2sin² ≥ 2sin²cos. And b sin(ω-θ) = a sinθ (law of sines). So b²j(ψ) ≥ (2/3)a³sin³θ/b.
(ii) Let ξ_s = p_s-√2(Y_s)_+, ‖ξ_s‖ = √(2e(s)). By (1.1), (1.2): gK(Y_u)_+ ≤ gp_u+|err| ≤ √2(Y_t)_++(ξ_t)_++|err|. So ‖((gK/√2)(Y_u)_+-(Y_t)_+)_+‖ ≤ √e(t)+Cμ ≤ √ē (as (√e+Cμ)² ≤ e+3Cμ), and K/√2 ≥ 1/q ≥ 1/(1+γ_1); use monotonicity in a. Second: g√2(Y_u)_+ ≤ gp_u+g|ξ_u| ≤ √2(Y_t)_++|ξ_t|+g|ξ_u|. (iii) χ² = 2(1-cosθ), cosθ ≥ g. ∎

**Definition.** For 0 ≤ lo < hi let d_{12}(Δ) = hi^{-1/3}·min(χ_1,χ_2), where χ_1, χ_2 ≤ √2 are such that 𝓔_0(e^{-Δ}/(1+γ_1),χ_1) ≥ hi, 𝓔_0(e^{-Δ},χ_2) ≥ (1+e^{-Δ})²hi (χ := ∞ if no such point is found), minimized also over chains: n·d_{12}(Δ/n), n ≤ 6. And d(Δ) = min(d_{12}(Δ),√(2Δ)lo^{-1/3}).

**Lemma 4.** If ē ∈ [lo,hi], then χ ≤ ē^{1/3}d(Δ) for all u ≤ t in I with σ_u = e^{-Δ}σ_t.
*Proof.* First ē = hi. If χ > χ_1, then with θ_1 < θ belonging to χ_1, monotonicity gives 𝓔(a,θ) ≥ 𝓔(a,θ_1) ≥ 𝓔_0(a,χ_1) ≥ hi. (Equality is removed by an arbitrarily small increase of ē; the code returns points with strict inequality.) Same for χ_2.
For ē < hi write χ = τē^{1/3}. For fixed τ, 𝓔_0(a,τē^{1/3})/ē = a²τ³(1-χ²/4)^{3/2}(1+a/b)/(3π) is nonincreasing in ē. So if it is ≥ the level at hi, then also at ē. Chains: χ is a norm distance and σ is continuous, so times with intermediate σ exist in I. The last bound is (iii). ∎

## 4. The overlap

Let L = 0.65, λ = 0.08, G = e^{-L}, 0 = ℓ_0 < ℓ_1 < ℓ_2 < ℓ_3 = 0.2, 0.4, 0.65 (that is ℓ_1 = 0.2, ℓ_2 = 0.4, ℓ_3 = L). For t ∈ I with u ∈ I, σ_u = Gσ_t. For s ∈ [u,t] write σ_s = e^{-ℓ(s)}σ_t, Y_s = cosθ_sY_t+G_s; the Gaussian process (G_s) is independent of Y_t.
Let θ_L, c_L = cosθ_L belong to the chord hi^{1/3}d(L), and c_i to the chord hi^{1/3}d(ℓ_i), i = 1,2,3.

**Lemma 5.** Let ē ∈ [lo,hi]. Then m(t) ≤ G(1+λ)m(u)+ēG·A_1+ē·κ√2φ_0·J+κφ_0ρ_t+Cμ, where
 A_1 = (√2/(6π))(θ_L hi^{-1/3})³+√2·[d(L)³(1+1/λ)/(3πc_L)]^{1/2},
 J = sup ē^{-1}∫_0^∞y(φ(y)/φ_0)E sup_{s∈[u,t]}e^{-ℓ(s)}(G_s-cosθ_sy)_+dy (sup over the possible processes).
*Proof.* By [S, (1)], X(t) ≤ log2+max(X(u), log_+(bt)+sup_{[u,t]}F).
*(B) second case.* F(s) ≤ s+K(Z(s)+γM(s))+err and M(s) ≤ DX̂(s)+err ≤ DX̂(t)+err. So X̂(t)(1-KγD) ≤ err+t+K sup_{[u,t]}Z_+. Here Z(s)_+/σ_t = e^{-ℓ(s)}(Y_s)_+, and on Y_t = -y < 0, (Y_s)_+ = (G_s-cosθ_sy)_+. Multiply by (Y_t)_-, take E, and use E(Y_t)_- = φ_0, K ≤ √2: contribution ≤ κφ_0ρ_t+κ√2∫yφ(y)E sup(...)dy+Cμ.
*(A) first case.* Contribution ≤ G·E p_u(Y_t)_-+Cμ. Write Y_t = cY_u+sη, c = cosθ, s = sinθ, η ~ N(0,1) independent of Y_u; p_u = √2(Y_u)_++ξ_u, p_u = ξ_u on Y_u < 0. (p_u may depend on η.)
 E√2(Y_u)_+(Y_t)_- = √2(sinθ-θcosθ)/(2π) ≤ √2θ³/(6π).
 On Y_u < 0: (Y_t)_- ≤ (1+λ)c(Y_u)_-+H, H = (s|η|1{η<0}-λc|Y_u|)_+; on Y_u > 0 put H = (Y_t)_- = (s|η|1{η<0}-cY_u)_+. The first term gives ≤ (1+λ)m(u). As the density is ≤ φ_0 and E η_-³ = 2φ_0,
 ‖H‖² ≤ φ_0·2φ_0s³(1+1/λ)/(3c) = s³(1+1/λ)/(3πc), and E ξ_uH ≤ √(2ē)‖H‖.
 Insert s ≤ χ ≤ ē^{1/3}d(L), c ≥ c_L, and θ/χ increasing in θ, so θē^{-1/3} ≤ θ_Lhi^{-1/3}. Sum (A) and (B). ∎

**Lemma 6 (comparison).** Let D_i = d(ℓ_i), γ_i = e^{-ℓ_{i-1}}, λ_i = ℓ_i-ℓ_{i-1} (i = 1,2,3) and
 V_i = max(D_i², max_{k<i}(γ_k/γ_i)(d(ℓ_i-ℓ_{k-1})²-D_k²)). (4.1)
Let T_i, i ≤ 3, be independent, T_i = maximum over the leaves of the tree: a root variable N(0,V_i-½d(λ_i)²); cells of level k have length λ_i2^{-r_1-...-r_k} =: λ_{i,k}, each cell carries an independent N(0,½(d(λ_{i,k-1})²-d(λ_{i,k})²)); at the last level n a leaf carries an additional N(0,½d(λ_{i,n})²); a leaf value is the sum along its branch. Then
 J ≤ sup_n∫_0^∞y(φ(ē^{1/3}y)/φ_0)E max_iγ_i(T_i-c_iy)_+dy.
*Proof.* Divide by ē^{1/3}, y → ē^{1/3}y (this gives ē^{1/3·3} = ē). The paths are continuous, so it is enough to treat finite sets of s; split them by ℓ(s) ∈ (ℓ_{i-1},ℓ_i] (ℓ = 0 goes to i = 1; if ℓ(s) = ℓ(s') then X̂(s) = X̂(s') and Y_s = Y_{s'}). Then e^{-ℓ(s)} ≤ γ_i, cosθ_s ≥ c_i. For fixed y consider the finite family {0} ∪ {γ_i(G'_s-c_iy)}, G' = ē^{-1/3}G.
Compare with {0} ∪ {γ_i(leaf(s)-c_iy)}, with a tree so deep that different s lie in different leaves. The means agree. Squared distances of the Gaussian parts:
 to 0: γ_i²‖G'_s‖² ≤ γ_i²D_i² ≤ γ_i²V_i, as ‖G_s‖ = sinθ_s ≤ χ and d is nondecreasing;
 same i, separated at level k: ‖G'_s-G'_{s'}‖² ≤ ē^{-2/3}‖Y_s-Y_{s'}‖² ≤ d(λ_{i,k-1})², which is the distance in the tree;
 k < i: ‖γ_kG'_s-γ_iG'_{s'}‖² = γ_k(γ_k-γ_i)‖G'_s‖²+γ_i(γ_i-γ_k)‖G'_{s'}‖²+γ_kγ_i‖G'_s-G'_{s'}‖² ≤ γ_k²D_k²+γ_kγ_i(d(ℓ_i-ℓ_{k-1})²-D_k²) ≤ γ_k²V_k+γ_i²V_i by (4.1).
The Sudakov-Fernique inequality for families with equal means (classical: E max is larger for the family with larger increments) gives the claim for each y. Integrate. ∎

## 5. The numerical inequality

*Finite depth.* The program uses the levels until d(λ_{i,n}) ≤ tol, and for the finer levels a deterministic shift r. Let N be the number of leaves at that depth. If the finer levels k ≥ 1 have N_k = N·b^k cells (b = 4 or 8) with standard deviations v_k ≤ d(λ_{·,n}b^{-(k-1)})/√2, put a_k = √(2(log N_k+40)), r = Σv_ka_k. Adding the independent centred leaf variables N(0,½d(λ_{i,n})²) at depth n to the deeper tree does not decrease E max_iγ_i(T_i-c_iy)_+ (Jensen, convex function). After that T_i ≤ T_i^{(n)}+ζ, where ζ, the largest increment from the finer levels, satisfies
 E(ζ-r)_+ ≤ ΣN_kv_kE(N(0,1)-a_k)_+ ≤ Σv_kφ_0e^{-40}/a_k² ≤ e^{-40}r. (5.1)
So max_iγ_i(T_i-c_iy)_+ ≤ max_iγ_i(T_i^{(n)}+r-c_iy)_++(ζ-r)_+, T^{(n)} of depth n.
For lo > 0: v_k ≤ min(d(λ_{·,n}),√(2λ_{·,n}4^{-(k-1)})lo^{-1/3})/√2.
For lo = 0 (ē ≤ hi < 10^{-24}): for Δ ≤ max λ_{·,n} the bound 𝓔(g,θ) ≤ 4ē and 𝓔_0 give g³χ³(1-χ²/4)^{3/2}/(Δ+χ) ≤ 12πē, because b ≤ 1-g+χ ≤ Δ+χ. Here χ < 10^{-9} and Δ < 10^{-5}, so χ³ ≤ 41.9ē(Δ+χ), hence χ ≤ 9.2√ē if χ ≥ Δ, and χ ≤ 4.5(ēΔ)^{1/3} if χ < Δ.
 Normalized: d ≤ max(9.2ē^{1/6},4.5Δ^{1/3}). Take levels with b = 8 as long as the second term is the larger one, then one step to cells of length in [ē/2,ē] (at most 24/ē cells, step 9.2ē^{1/6}/√2), then b = 4 with v_k ≤ ē^{1/6}2^{-k}, k ≥ 0, by (iii). The factors ē^{1/6}√(log(1/ē)+const) increase in ē here, so ē = hi is the worst case. This is the r of the program; the levels beyond the first 80 are bounded by a geometric series.
*The y-range of the second term.* For y ≤ 10³ use φ/φ_0 ≤ 1: its contribution to J is ≤ ½10⁶e^{-40}r < 10^{-11}. For y > 10³ use the full T_i: by (5.1) and the union bound at depth n, max T_i ≤ 14√(max V_i)+r+1 < 100 with probability > ½, all variances are ≤ max V_i < 10, c_i > 0.9, so Gaussian concentration of a maximum about its median bounds this part by e^{-10^4}.
*What the program computes.* With φ ≤ φ_0, J_prog ≥ ∫_0^∞y∫_0^∞[1-Π_iP(T_i^{(n)} ≤ c_iy+z/γ_i-r)]dz dy.
 The tail S = P(T > ·) of a subtree follows from the leaves up by S → 1-(1-S)^{2^{r_k}} (independent children) and S → E S(·-vN) (cell variable). S is replaced by step functions with the left value, which is an upper bound as S is nonincreasing; the double integral by the upper sum with left end points. Arguments cut off (c_iy+z/γ_i-r > 14√(max V)) carry less than NΦ̄(14)·const < 10^{-15}.

**(N)** Let C(lo,hi) = (GA_1+κ√2φ_0J)/(1-G(1+λ)), Q(lo,hi) = c_0[C(lo,hi)+(κ/√2)/(1-G(1+λ))]. For 28 abutting intervals [lo,hi] that cover (0,6.3·10^{-4}], the last one with lo = 0: Q(lo,hi) ≤ 0.961 =: Q_1 < 0.99.
The chords in d are certified by ball arithmetic. The recursion for the tails runs in double precision; its rounding errors are covered by explicit factors and by a term 10^{-9} added to J. The largest upper bound over the 28 intervals is 0.96069, on [1.157·10^{-7}, 6.944·10^{-7}].

## 6. End of the proof

s_1 = t_1. Let I_i = [s_i,T], σ_{s_{i+1}} = e^{Ln}σ_{s_i} for i = 1..J', n and J' integers (these times exist below T if T is large, as c_1t ≤ σ_t ≤ √Λt+ε). Let E_i = sup_{I_i}(e+√2φ_0ρ)+C_3μ, C_3 fixed large. By Lemma 2 and c_0² < 6.17·10^{-4}, E_1 ≤ 6.3·10^{-4} for μ small. So ē = E_i is allowed in Sections 3 to 5 on I = I_i.
On I_i: ρ ≤ E_i/(√2φ_0). For t ∈ I_{i+1} apply Lemma 5 n times (the times u stay in I_i), with m ≤ 1:
 m(t) ≤ (G(1+λ))^n+[E_i(GA_1+κ√2φ_0J)+κE_i/√2+Cμ]/(1-G(1+λ)).
G(1+λ) < 0.57. With Lemma 2 and (N): E_{i+1} ≤ Q_1E_i+0.57^n+C_4μ.
So E_{J'+1} ≤ Q_1^{J'}+26(0.57^n+C_4μ). On the other hand E_{J'+1} ≥ √2φ_0ρ_T ≥ ½·T/(√Λ T+ε) ≥ 1/(4√Λ). Choose J', n large depending on Λ, then μ small (t_1 large), then T large, then ε small: a contradiction. ∎

## 7. Scope
- 1/60 is not optimal. K = K_c is included. T is not explicit.
- Not covered: K_c ≤ K ≤ K_2(γ) for γ > 1/60, with K_2(γ) of [growth-lower-threshold.md](growth-lower-threshold.md).
- Computer-assisted: (N). Quoted: [S, Proposition 1], [C, Theorem], the Sudakov-Fernique inequality, Gaussian concentration of maxima.
