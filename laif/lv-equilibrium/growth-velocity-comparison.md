# Growth from typical starts at and above the limit for correlation up to 1/8

Quoted: [S] [growth-small-correlation.md](growth-small-correlation.md), [R] [growth-explicit-range.md](growth-explicit-range.md), [W] [wandering-directions.md](wandering-directions.md), [M] [time-mean-bounded-solutions.md](time-mean-bounded-solutions.md), [C] [unbounded-growth-correlated.md](unbounded-growth-correlated.md).
Setting: x_i' = x_i(1-x_i+K(Gx)_i), Var G_ij = 1/S, Cov(G_ij,G_ji) = γ/S, Var G_ii = q/S, q = 1+γ, K_c = √2/q, x(0) ∈ [a,b]^S independent of G, 0 < a ≤ min(1,b). "e.l." = with probability ≥ 1-Ce^{-cS}, C, c free of S.
φ_0 = (2π)^{-1/2}, φ_1 = √2φ_0 = π^{-1/2}, φ_2 = 2φ_1. ‖·‖ is the L² norm of random variables.

**Theorem.** Let 0 < γ ≤ 1/8 and K ≥ K_c = √2/(1+γ). For each B ≥ 1 there is T = T(B,γ,K,a,b) such that e.l. |x(t)|² > BS at some t ≤ T before the end of the interval of existence.

With [C] (γ ≤ 0) the whole range K ≥ K_c is covered for -1 < γ ≤ 1/8. The proof uses a computer at one place: the inequalities (N1), (N2) of Section 6 for finitely many values of the functional 𝓜 of Section 5. They are proved by `sim/growth_velocity_comparison.py` with one-sided grids: constants, tables and exponentials in ball arithmetic, the remaining sums in double precision with outward margins.

*Idea.* If the solution stays bounded, one gets a limit system for X = ∫x and a Gaussian process Z with the same covariance. Compare the velocities: N = x-√2 z1{Z>0} = (X-√2Z_+)', z = Z'.
(1) ‖N‖² is given exactly by the energy balance of x at one time, and it is small, of the order of the drift E x and of K/K_c-1. (2) Since x ≥ 0, N is not small where Z > 0 > z. This bounds the speed at which the direction of Z turns, by the cube root of ‖N‖².
(3) Since Z_+Z_- = 0, the overlap E XZ_- of the present is ∫E N_sZ(t)_-ds, an integral over the past in which only the part {Z_s > 0 > Z_t} counts. Its size is ‖N‖·(angle)^{3/2}, that is of the order of ‖N‖². So the overlap is at most a constant times drift. The memory inequality of [S] says the opposite, that the drift is at most a small constant times the overlap. No supremum of a Gaussian process has to be estimated.

## 1. The limit system

For K ≥ √2 use [C, Theorem and Lemma 0] (K_+(γ) < √2). So let K_c ≤ K < √2 from now on. Then 4K²γ < 8γ ≤ 1. Let D = (1-√(1-4K²γ))/(2Kγ), the smaller root of K+KγD² = D.

**Proposition 1.** If the Theorem fails for (γ,K,B), then with Λ = B there are, for t ∈ [0,∞), a centred Gaussian process Z, random paths X, M ≥ 0 and nonnegative measures w(t,·) on [0,t] with
 (L1) E X_sX_t = E Z_sZ_t, X_0 = 0, X_t = sup_{r≤t}F(r)_+, F(t) = t+K(Z_t+γM_t), c_1t ≤ ‖X_t‖ for a c_1 > 0, ‖X_t-X_s‖ ≤ √Λ|t-s|;
 (L2) E M_uX_t = E X_uZ_t for all u, t; ‖M_t-M_s‖ ≤ C‖X_t-X_s‖;
 (L3) M_t = ∫w(t,dv)X_v, w(t,[0,t]) ≤ D.
*Proof.* This is the compactness argument of [W, Section 10], as used in [M, Section 6]; its condition on γ and K is 4K²γ < 1, which holds here. It gives (L1)-(L4) of [W] and a mass bound W for the kernel. The bound is stated there with W = 2K. For W = D take D' > D below 1/(2Kγ), which lies between the two roots of K+KγD² = D, so K+KγD'² < D'. [S, Proposition 1] is stated for γ ≤ 1/20; by [W, Section 10] its proof needs only 4K²γ < 1. The hypotheses of the theorems of [W] on e and σ_t/t are not used in this step.
The two inductions in the proof of [S, Proposition 1] (response to a pulse, D_p ≤ K+Kγ(D_p+C_Mϑ)²; Volterra equation (4) there) then keep all masses ≤ D' once the grid is fine enough, as in [R, Proposition 1]. The limit has mass ≤ D' for every D' > D. ∎

We show that no such system exists. Notation at time t > 0: σ = ‖X_t‖ = ‖Z_t‖ (nondecreasing, Lipschitz, from 0 to ∞), p = X/σ, Y = Z/σ ~ N(0,1), ρ = t/σ, κ = K/K_c-1 ≥ 0, κ' = 1-K_c/K ≤ κ,
 m = E pY_-, e = 1-√2E pY_+ ≥ 0, so ‖p-√2Y_+‖² = 2e, and
 **q_t = ρ_t+κ/φ_1.**
ρ_t ≥ Λ^{-1/2} > 0 and ρ_t ≤ 1/c_1. As X is nondecreasing, E Y_sY_t = E p_sp_t ≥ 0. (The number q = 1+γ is written 1+γ from here on.)

## 2. The drift is at most a small multiple of the overlap

**Lemma 2.** Let c_0 be any upper bound of Kγ/[(1-Kγ/√2)(1-√2γD)]. For all t > 0: κ+φ_1ρ_t+e(t) ≤ c_0m(t), and m(t) ≤ √e(t). Hence
 φ_1q_t ≤ c_0m(t)-m(t)², φ_1q_t ≤ c_0²/4. (2.1)
*Proof.* This is [R, Lemma 2] without error terms. Fix t; f(u) = E X_u(Y_t)_+/σ_t, R(u) = E X_uX_t/σ_t² ≥ 0, u ≤ t. From X_u ≥ u+K(Z_u+γM_u): f ≥ φ_0u/σ_t+(K/2)R+Kγwf. From (L3), (L2): (wR)(u) = E M_uX_t/σ_t² = E X_uY_t/σ_t ≥ f(u)-m(t), as X_u ≤ X_t.
With a_j = (w^jf)(t), K ≥ K_c, and masses ≤ D^j: a_j ≥ (K_c/2)a_{j-1}+K_cγa_{j+1}-(K_c/2)D^{j-1}m for j ≥ 1. Multiply by 1+γ; b_j = a_j-a_{j-1}/√2 satisfies b_j ≥ √2γb_{j+1}-D^{j-1}m/√2. Here √2γD ≤ ½ (D ≤ 2K < 2√2) and b_j ≥ -D^{j-1}/√2, so iteration gives a_1 ≥ a_0/√2-m/(√2(1-√2γD)).
At u = t: a_0 = (1-e)/√2 and a_0 ≥ φ_0ρ+K/2+Kγa_1, so (1-e)(1-Kγ/√2) ≥ φ_1ρ+K/√2-Kγm/(1-√2γD). As K/√2-(1-Kγ/√2) = κ, this is κ+φ_1ρ+(1-Kγ/√2)e ≤ Kγm/(1-√2γD). Divide by 1-Kγ/√2 ≤ 1.
m = E(p-√2Y_+)Y_- ≤ ‖p-√2Y_+‖‖Y_-‖ = √(2e)/√2. So φ_1q ≤ c_0m-e ≤ c_0m-m² ≤ c_0²/4. ∎

**The value of c_0.** For all γ ≤ 1/8 and K_c ≤ K < √2: c_0 = 0.264 is allowed, so q_t ≤ q* := c_0²/(4φ_1) < 0.0309 for all t.
*Proof.* If κ ≤ κ_j is known, then Kγ ≤ √2γ(1+κ_j)/(1+γ) and 4K²γ ≤ 8γ(1+κ_j)²/(1+γ)², and D increases with K, with γD = (1-√(1-4K²γ))/(2K). At K = √2(1+κ_j)/(1+γ) all these bounds increase with γ. So the bound for c_0 is largest at γ = 1/8, and then κ ≤ c_0²/4 =: κ_{j+1} by (2.1).
Start: K < √2 is κ < γ ≤ 1/8 = κ_0. The successive bounds of c_0 are 0.4041, 0.2783, 0.2651, 0.2640 (rounded up). ∎

## 3. Velocities

X, Z, M are Lipschitz maps into L², so x = X', z = Z', μ = M' exist for a.e. t. All statements below are for a.e. t. x ≥ 0. V = X-F ≥ 0, X increases only where V = 0, and V' = 0 a.e. on {V = 0}; so xV = xV' = 0.
From (L1) ‖x‖ = ‖z‖ =: a_t. From (L2), expanding increments over one interval, E ΔXΔM = E ΔXΔZ, so E xμ = E xz. V' = x-1-K(z+γμ), so
 a² = E x+K(1+γ)E xz. (3.1)
Also E xp = E zY = σ'. So z = σ'Y+v with v Gaussian, independent of Y, ‖v‖² = ω² := a²-σ'². If σ' = 0, then E xX = 0, so x = 0 (on {X_t = 0} the path is 0 up to t and x_t = 0 for a.e. t), and a = 0.
Let **N = x-√2z1{Z > 0}**, H = ‖N1{Z>0}‖², A = {x > 0, Z < 0}, L = ‖x1_A‖², n = E x. Then ‖N‖² = H+L.

**The set A.** On A V = 0, so 0 ≤ X = t+K(Z+γM) ≤ t-K|Z|+KγDX by (L3), and KγD < 1 (KγD = ½(1-√(1-4K²γ))). So
 A ⊂ {-t/K ≤ Z < 0} = {-r ≤ Y < 0}, r := ρ/K, P(A) ≤ φ_0r. (3.2)

**Exact size of N.** (z,Z) is symmetric, so E z²1{Z>0} = a²/2. With (3.1) and √2/(K(1+γ)) = K_c/K = 1-κ':
 H+L = 2a²-2√2E xz+2√2E xz1_A = 2κ'a²+2(1-κ')n+2√2E xz1_A. (3.3)

**Turning speed.** Where Z > 0 > z: N = x+√2|z| ≥ √2|z|. So H ≥ 2E z²1{z<0<Z}. For the Gaussian pair (z,Z) with angle α ∈ [0,π/2), tan α = ω/σ', polar coordinates give E z²1{z<0<Z} = a²(α-sin α cos α)/(2π). With J(ξ) = (1+ξ²)arctan ξ-ξ:
 H ≥ (σ'²/π) J(ω/σ'). (3.4)

**Pointwise bound.** Let λ ∈ (0,1), 𝓗 = H+λL, and at times with σ' > 0 y = √𝓗/σ', κ̂ = 1/σ', ξ = ω/σ'.
 *n:* n = E√2z1{Z>0}+E N1{Z>0}+E x1_A ≤ φ_1σ'+√(H/2)+√(L P(A)), as E v1{Z>0} = 0 and E Y_+ = φ_0. By Cauchy-Schwarz 2n ≤ φ_2σ'+s√𝓗, s := √(2+4φ_0r̄/λ) for r ≤ r̄.
 *Last term of (3.3):* on Z < 0 z_+ ≤ v_+, so E xz1_A ≤ √L(E v_+²1{-r≤Y<0})^{1/2} ≤ √L(½ω²φ_0r)^{1/2}, and 2√2E xz1_A ≤ (1-λ)L+ω²φ_0r/(1-λ).
 With a² = σ'²(1+ξ²), dividing (3.3) by σ'²:
 y² ≤ φ_2κ̂+2κ'+sκ̂y+c_ωξ², c_ω := 2κ'+φ_0r/(1-λ). (3.5)
 Let q̂ be a number with q_t ≤ q̂ for all t, r̄ = q̂/K_c. As κ' ≤ φ_1·(κ/φ_1): c_ω ≤ c_ω* := max(2φ_1, φ_0/(K_c(1-λ)))q̂. Let d ∈ (0,1) and v_d := sup_{ξ≥0}[ξ²-(d/c_ω*)J(ξ)/π] (finite if d/c_ω* > 2, as J(ξ) ~ πξ²/2; v_d ≥ 0). By (3.4) J(ξ)/π ≤ y², so c_ωξ² ≤ dy²+v_dc_ω. Solving the quadratic inequality,
 y ≤ √(c Q̇)+s'κ̂, c = φ_2/(1-d), s' = s/(1-d), Q̇ = κ̂+κ_e, κ_e = (2κ'+v_dc_ω)/φ_2. (3.6)
 Here ρ+κ_e = ρ(1+v_dφ_0/(Kφ_2(1-λ)))+(κ'/φ_1)(1+v_d) ≤ E·q_t ≤ E q̂, E := 1+v_d max(1, φ_0/(K_cφ_2(1-λ))).

## 4. The clock log σ

Let ℓ = log σ. By Section 3 x = z = 0 a.e. where σ' = 0, so X, Z depend on ℓ only. κ̂dℓ = dt/σ where σ' > 0, and dρ = dt/σ-ρdℓ. For s < t and h = ℓ_t-ℓ_s put S(s,t) = ∫_s^t√𝓗 dt'/σ = ∫y dℓ. As ∫κ̂dℓ ≤ ρ_t-ρ_s+∫ρdℓ ≤ q̂(1+h) and ∫Q̇dℓ ≤ q̂+E q̂h, (3.6) and Cauchy-Schwarz give
 S(s,t) ≤ S*_{q̂}(h) := √(cE q̂ h(1+h))+s'q̂(1+h). (4.1)

**Angle.** Let G be the inverse function of ξ ↦ √(J(ξ)/π) on [0,∞). By (3.4) ω/σ' ≤ G(y).
*G is concave:* √J is convex. Indeed with a = arctan ξ: J' = 2ξa, J'' = 2a+2ξ/(1+ξ²), and 2JJ''-J'² = 4[a²-ξ²/(1+ξ²)] ≥ 0, since a ≥ sin a = ξ/√(1+ξ²).
The path Y moves on the unit sphere of L² with speed ‖Y'‖ = ‖v‖/σ = ω/σ. So the angle θ ∈ [0,π/2] between Y_s and Y_t is at most ∫ω dt'/σ ≤ ∫G(y)dℓ, and by Jensen's inequality
 θ ≤ min(π/2, hG(S(s,t)/h)) =: θ̄(h,S(s,t)). (4.2)
θ̄ is nondecreasing in S and in h (G concave, G(0) = 0).

## 5. The overlap is at most a multiple of the drift

As (Z_t)_+(Z_t)_- = 0 and Z_+ is the integral of z1{Z>0},
 σ_t²m(t) = E X_tZ_{t-} = E(X_t-√2Z_{t+})Z_{t-} = ∫_0^tE N_sZ_{t-}ds. (5.1)
N_s = N_s1{Z_s>0}+x_s1_{A(s)}. By Cauchy-Schwarz the integrand is ≤ σ_t(√H α+√L β), with, for Y_s, Y_t at angle θ,
 α² = E(Y_t)_-²1{Y_s>0} = j(θ)/(2π), j(θ) = θ-sin θ cos θ,
 β² = E(Y_t)_-²1{-r≤Y_s<0} ≤ φ_0r(2r²+θ²):
write Y_t = cos θ Y_s+sin θ η, η independent of Y_s, so (Y_t)_- ≤ r+sin θ η_- there, (…)² ≤ 2r²+2θ²η_-², E η_-² = ½.
And √Hα+√Lβ ≤ √𝓗(α²+β²/λ)^{1/2}. j is increasing on [0,π/2]. So with
 Ψ_{q̂}(h,S)² := j(θ̄(h,S))/(2π)+(φ_0r̄/λ)(θ̄(h,S)²+2r̄²), r̄ = q̂/K_c,
and ds/σ_t = e^{-h}ds/σ_s, (5.1) becomes, with S = S(h) := S(s,t) at lag h, a nondecreasing absolutely continuous function, S(0) = 0, S ≤ S*_{q̂}:
 m(t) ≤ ∫_{h=0}^∞e^{-h}Ψ_{q̂}(h,S(h))dS(h) ≤ 𝓜(q̂), (5.2)
where 𝓜(q̂) is the supremum of this integral over all such functions S. 𝓜 depends on the choice of λ, d. For fixed λ, d (and K_c ≥ √2/(1+1/8) replaced by this lower bound, which only increases everything) Ψ_q, c, s', E, S*_q are nondecreasing in q, so 𝓜 is nondecreasing.

## 6. The numerical inequalities and the end of the proof

F(q) := (c_0𝓜(q)-𝓜(q)²)/φ_1, c_0 = 0.264.
 **(N1)** With q_0 = 0.005, λ = 0.7, d = 0.08, and 𝓜' defined as 𝓜 with (2/3)θ̃³ for j(θ̄) and θ̃ = hG(S/h) (no minimum with π/2) for θ̄: c_0𝓜'(q_0) ≤ 0.98 φ_1q_0.
 **(N2)** There are 0.0309 = q_1 > q_2 > … > q_16 > q_0, λ = 0.7 and d_i, with 𝓜(q_i) < c_0/2, F(q_i) < q_{i+1} for i < 16 and F(q_16) < q_0. The points are 0.03090, 0.02627, 0.02314, 0.02071, 0.01869, 0.01694, 0.01537, 0.01394, 0.01261, 0.01137, 0.01020, 0.00910, 0.00807, 0.00711, 0.00621, 0.00538, with d_i = 0.1582, 0.1419, 0.1310, 0.1225, 0.1154, 0.1093, 0.1038, 0.0988, 0.0941, 0.0898, 0.0857, 0.0819, 0.0782, 0.0749, 0.0717, 0.0688. (All decimal parameters q_i, d_i, λ, q_0, d stand for the nearest double precision numbers.) (The largest ratio F(q_i)/q_i is at most 0.906.)
*Small q.* 𝓜 ≤ 𝓜', as j(θ) ≤ (2/3)θ³. For fixed λ, d the ratio 𝓜'(q)/q is nondecreasing: put S = √q S̃. Then S*_q/√q is nondecreasing in q, and Ψ'²/q is nondecreasing for fixed (h,S̃): b/q (b = φ_0r̄/λ) is constant, θ̃ and r̄ are nondecreasing, and θ̃³/q = hS̃²G(y)³/y² with y = √qS̃/h, where G(y)³/y² = πξ³/J(ξ), ξ = G(y).
 ξ³/J is nondecreasing: 3J-ξJ' = (3+ξ²)arctan ξ-3ξ vanishes at 0 and has the derivative 2ξ(arctan ξ-ξ/(1+ξ²)) ≥ 0. So 𝓜'(q)/q ≤ 𝓜'(q_0)/q_0 for q ≤ q_0, and (N1) gives c_0𝓜(q) < φ_1q for 0 < q ≤ q_0.

*End of the proof.* Let q̂ = sup_{t>0}q_t. By Section 2 and ρ_t > 0: 0 < q̂ ≤ q* < 0.0309. By (5.2) m(t) ≤ 𝓜(q̂) for all t.
 If q̂ ≤ q_0: φ_1q_t ≤ c_0m(t) ≤ c_0𝓜(q̂) by (2.1), and the supremum over t gives φ_1q̂ ≤ c_0𝓜(q̂) < φ_1q̂.
 If q̂ ∈ (q_{i+1},q_i] (q_17 := q_0): m(t) ≤ 𝓜(q_i) < c_0/2, and m ↦ c_0m-m² increases on [0,c_0/2], so φ_1q̂ ≤ φ_1F(q_i) < φ_1q_{i+1} < φ_1q̂.
Both are contradictions. So there is no system as in Proposition 1, and the Theorem holds. ∎

*How the program bounds 𝓜.* Let 0 = h_0 < … < h_n = 14, S_i = S(h_i). As Ψ is nondecreasing in h,
 ∫_0^{14}e^{-h}Ψ dS ≤ Σ_ie^{-h_{i-1}}∫_{S_{i-1}}^{S_i}Ψ(h_i,s)ds = Σ_{i<n}∫_0^{S_i}[e^{-h_{i-1}}Ψ(h_i,s)-e^{-h_i}Ψ(h_{i+1},s)]ds+e^{-h_{n-1}}∫_0^{S_n}Ψ(h_n,s)ds.
Replace the bracket by its positive part and S_i by S*_q(h_i). On each cell in s take the first term at the right end and the second at the left end (Ψ is nondecreasing in S). G is replaced by neighbouring values of a table that satisfy J(ξ) ≥ πy² or J(ξ) ≤ πy², j by neighbouring values of a table, and v_d by a one-sided supremum on a grid, with J(ξ) ≥ (π/2-2/ξ)ξ² for ξ > 60.
For h > 14: S* ≤ a_q(1+h) with a_q = √(cE q)+s'q, so θ̃ ≤ hG(15a_q/14), and the remainder is ≤ a_q(g³/(3π)+b(g²+2r̄²))^{1/2}∫_{14}^∞h^{3/2}(1+h)e^{-h}dh (integrate by parts and use -(h^{3/2}e^{-h})' ≤ h^{3/2}e^{-h}), g = G(15a_q/14).
The constants, both tables, the exponentials and the last integral are computed in ball arithmetic and rounded outward. The other operations are sums, differences, products, quotients, cubes and square roots in double precision, with outward margins of relative size at least 10^{-11}. The left side of (N1) divided by φ_1q_0 is at most 0.973.

## 7. Scope
- K = K_c is included. T is not explicit.
- The range γ ≤ 0.163, and for γ < 3-2√2 also for K_c ≤ K < 1/(2√γ), is proved in [growth-memory-identity.md](growth-memory-identity.md), with Sections 3 to 5 of this file and another form of Section 2.
- 1/8 enters through 4K²γ < 1 for all K < √2 (mass of the memory kernel), and through the numbers.
- Sections 3 to 5 hold for every γ ∈ (0,1) and K ≥ K_c in a limit system with kernel mass D and KγD < 1, from (3.6) on for q̂ so small that a d ∈ (0,1) with d > 2c_ω* exists. Only Section 2 and the numbers use that γ is small.
- Quoted: [C, Theorem, Lemma 0], [S, Proposition 1], [W, Section 10] with [M, Section 6] for the passage to the limit system. The layer analysis of [W] is not used.
- Computer-assisted: (N1), (N2).
