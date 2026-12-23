# Law and local stability of the uninvadable equilibrium for correlated interactions and unequal rates

**Setting.** That of [UG] = uniqueness-general.md. γ ∈ (-1,1), 0 < K < √2/(1+γ). G is the S x S centred Gaussian matrix with Var G_ij = 1/S,
Cov(G_ij,G_ji) = γ/S (i ≠ j), Var G_ii = (1+γ)/S, all other pairs independent. 𝒦 is a W_2-compact set of laws on [0,∞) with δ_0 ∉ 𝒦; r ∈ [0,∞)^S is
deterministic with empirical law ν_S ∈ 𝒦. "Solution" means x ∈ [0,∞)^S with x = (r+KGx)_+, A = {i: x_i > 0}. [UG, Theorem]: there is exactly one solution with
probability ≥ 1-Ce^{-cS}. The dynamics are ẋ_i = x_i(r_i-x_i+K(Gx)_i).

**Star.** For ν ∈ 𝒦, ρ ~ ν and g ~ N(0,1) independent, put F_ν(u) = E(g+ρu)_+², P_ν(u) = EΦ(ρu). u_* = u_*(ν) > 0 is the unique solution of
√F_ν(u)/(F_ν(u)+γP_ν(u)) = K [UG, Lemma 5], and

  α_* = P_ν(u_*), β_* = K²α_*, z_* = K√F_ν(u_*), a_* = z_*-β_*/z_*, m_* = E[ρ²Φ(ρu_*)], **σ = 1/(u_*z_*)**.

Let μ_ν be the law of (ρ, σ(g+ρu_*)_+) on [0,∞)².

**Theorem 1 (law).** For every ε > 0 there are C, c > 0 depending only on (γ,K,𝒦,ε) such that for all S and all r with ν_S ∈ 𝒦, with probability ≥ 1-Ce^{-cS}
every solution x satisfies

  W_2(S^{-1}Σ_{i≤S}δ_{(r_i,x_i)}, μ_{ν_S}) ≤ ε, | |A|/S - α_*(ν_S) | ≤ ε, | √S/(K|x|) - u_*(ν_S) | ≤ ε.

The map ν ↦ μ_ν is W_2-continuous on 𝒦. So if ν_S → ν ≠ δ_0 weakly with second moments, the empirical law of (r_i,x_i) converges to μ_ν weakly with second
moments and |A|/S → EΦ(ρu_*(ν)), each up to any ε with probability ≥ 1-C_εe^{-c_εS}.

**Theorem 2 (local stability).** There are C, c, κ_2 > 0 depending only on (γ,K,𝒦) such that for all S and all r with ν_S ∈ 𝒦, with probability ≥ 1-Ce^{-cS} the
unique solution x has these properties:
(a) r_i+K(Gx)_i < 0 for i ∉ A, and all eigenvalues of the linearization of the dynamics at x have negative real part;
(b) s_min(I+λdiag(x_A)^{-1}-KG_AA) ≥ κ_2 for all λ ∈ C with Re λ ≥ 0.

The full range K < √2/(1+γ) is covered in both theorems. Because x_i can be arbitrarily small, no spectral gap uniform in S is asserted; (b) is the uniform statement.

**Consistency.** (i) S^{-1}|x|² → σ²F_ν(u_*) = 1/(K²u_*²), which is u = √S/(K|x|) = u_*. (ii) z_*²-z_*+γβ_* = 0, so z_* = 1-γβ_*/z_* and the limit variable is
X = (ρ+g/u_*)_+/(1-γK²χ), χ = α_*/z_*: the cavity equations, with 1/u_*² = K²EX². (iii) For γ = 0: z_* = 1, X = (ρ+√v g)_+ with v = u_*^{-2}, and F_ν(u_*) = K^{-2} is
v = K²E(ρ+√v g)_+², as in local-stability.md. (iv) For r = 1: X = σ(g+u_*)_+, |A|/S → Φ(u_*).

**Conventions.** Those of [UG]: C, c > 0 depend only on (γ,K,𝒦) and on named parameters, never on S, k, r, A, x, λ; "e.l." means that the complement has probability ≤ Ce^{-cS}. It is
enough to treat S ≥ S0. α = k/S, β = K²α, M_A = I-KG_AA, r_A = (r_i)_{i∈A}, γ_+ = max(γ,0). For complex vectors ⟨v,w⟩ = Σ v̄_iw_i. [UC] = uniqueness-correlated.md.

---

# Part I. The law

## 1. Quoted statements

For A with |A| = k ≥ 2, r_A ≠ 0 let b̂ = r_A/|r_A|, m = |r_A|²/S. For x = M_A^{-1}r_A put a = ⟨x,r_A⟩/|x|², a²+τ² = s² = |r_A|²/|x|², τ ≥ 0, u = √S/(K|x|). Then
[UG, (1)]

  s = K√m u, τ² = K²mu²-a², 0 ≤ |a| ≤ K√m u.   (1)

**(D)** [UG, (Q2)] (a,τ) has on R x (0,∞) a density f_k(a,τ), explicit up to the factor Ψ_k(a,τ) = E[|det M_A| | M_Ax = r_A].

**(R)** [UG, Section 3] x = |x|((a/s)b̂+(τ/s)ζ), where, given (a,τ), ζ is uniform on the unit sphere of b̂^⊥. Given G_AA, the variables r_i+KΣ_{j∈A}G_ijx_j, i ∉ A, are
independent N(r_i,K²|x|²/S), so they are all ≤ 0 with probability Π_{i∉A}Φ(-r_iu). If x > 0 then a > 0.

**(L)** For λ ∈ R, θ > 0: L(θ,λ) = ∫_0^∞(2π)^{-1/2}e^{-θv²/2+λv}dv.

**(B)** [UG, (Q3), (Q4)] With g_α(a,τ) = (α/2)log(τ²/(a²+τ²))-(1/(2K²))[(1-a)²/(1+γ)+τ²] and G(α) = sup g_α, finite and continuous on [0,1], G ≥ -1/(2K²(1+γ)): for ε > 0, S ≥ 1, 2 ≤ k ≤ S,
α' = (k-2)/S,  f_k(a,τ) ≤ C_ε(1+τ)s^{-1}e^{S[g_{α'}(a,τ)-G(α')+ε]} ≤ C_ε(1+τ)sτ^{-2}e^{S[g_α(a,τ)-G(α)+ε]}.

**(E)** [UG, (3), (4)] For p = (θ,ℓ,z,w) ∈ (0,∞)³ x R, X_p(u,s) = ze^{ws²}L(θ,uℓs)e^{-s²u²/2}, Λ_p(ν,u) = E_νlog(Φ(-ρu)+X_p(u,ρ)), and q = (ν,α,u,a,m),

  𝓔_p(q) = Λ_p(ν,u)-α log z-wm+(α/2)log(β/e)+θ/(2K²)-ℓa/K²+(1/(2K²))[a²-(1-a)²/(1+γ)]-G(α).   (2)

𝓔_p(q) is jointly continuous in (p,q), and by [UG, Lemmas 3, 4]: for a,τ > 0 and q = (ν_S,k/S,u,a,m)

  f_k(a,τ)Π_{i∉A}Φ(-r_iu)Π_A(a,τ) ≤ C(p,ε)(1+τ)τ^{-1}e^{S[𝓔_p(q)+2ε]}P_{p,u}(A), Π_A(a,τ) = P_ζ(ab̂+τζ > 0),   (3)

where P_{p,u} is a probability measure on subsets A of {1,…,S}, and P_{p,u}(A) ≤ e^{D(p,U)S|u-u'|}P_{p,u'}(A) for u,u' ∈ [0,U].

**(N)** [UG, Lemma 7] Let q_*(ν) = (ν,α_*,u_*,a_*,m_*), continuous in ν. (i) If ν ∈ 𝒦, α ∈ [0,1], u,a,m ≥ 0 and q ≠ q_*(ν), there is p with 𝓔_p(q) < 0; and 𝓔_{p_*}(q_*(ν)) ≤ 0 for p_* = p_*(ν) = (z_*²,z_*,z_*,0).
(ii) There are C_0,c_0 > 0 with 𝓔_{(2,1,1,0)}(q) ≤ C_0+C_0u-c_0u² if ν ∈ 𝒦, 0 ≤ m ≤ E_νρ², 0 ≤ a ≤ K√m u.

**(CP)** [UG] If ν_j → ν in 𝒦, h_j → h locally uniformly on [0,∞), h_j, h continuous, |h_j(s)| ≤ C(1+s²), then ∫h_jdν_j → ∫h dν.

Let m̄ = max_𝒦E_νρ².

**Expected number of solutions.** Let 𝒫 be a measurable property of (a,τ,ζ). By (D), (R), the expected number of solutions with support A (|A| = k ≥ 2, r_A ≠ 0) and property 𝒫 is

  ∫∫_{a>0,τ>0}f_k(a,τ)Π_{i∉A}Φ(-r_iu)P_ζ(ab̂+τζ > 0, 𝒫)da dτ, u = s/(K√m).   (4)

(A.s. det M_A ≠ 0 for all A, so x_A = M_A^{-1}r_A and each A supports at most one solution. For (4) no information on the sign of det M_A is used.)

*Exceptional supports.* r ≠ 0, so x = 0 is not a solution. If r_A = 0, A ≠ ∅, then M_Ax_A = 0, a.s. impossible. If A = {i}, then x_i > 0 depends on G_ii only, and
r_j+KG_jix_i ≤ 0 has conditional probability ≤ 1/2 for each j ≠ i, independently. So the expected number of solutions with |A| = 1 is ≤ S2^{-(S-1)}. From now on |A| ≥ 2, r_A ≠ 0.

## 2. Localization

Let U ≥ 1 be so large that U > 1+max_𝒦u_* and C_0+C_0u-c_0u² ≤ -3-c_0u²/2 for u ≥ U. Let 𝒬 = 𝒦 x [0,1] x [0,U] x [0,K√m̄U] x [0,m̄] (compact), C_1 = 1+1/(2K²(1+γ)), τ_m = e^{-(C_1+2)S}. For q = (ν,α,u,a,m) let
d_*(q) = |(α,u,a,m)-(α_*,u_*,a_*,m_*)(ν)|, a continuous function on 𝒬. For a solution, q = (ν_S,|A|/S,u,a,m).

**Lemma 1.** For each ϱ > 0 the expected number of solutions for which τ ≤ τ_m or u ≥ U or d_*(q) ≥ ϱ is ≤ C_ϱe^{-c_ϱS}.

*Proof.* Use (4) with 𝒫 trivial, i.e. the integrand f_kΠ_{i∉A}Φ(-r_iu)Π_A.
*τ ≤ τ_m.* Bound the probabilities by 1. By the first bound of (B) with ε = 1, g_{α'} ≤ -(1-a)²/(2K²(1+γ)) and -G ≤ 1/(2K²(1+γ)), f_k ≤ Ce^{C_1S}(1+τ)s^{-1}e^{-(1-a)²/(2K²(1+γ))}. For 0 < τ ≤ 1,
∫_R(a²+τ²)^{-1/2}e^{-(1-a)²/(2K²(1+γ))}da ≤ C(1+log(1/τ)). Integrate over τ ≤ τ_m and sum over at most 2^S sets: ≤ C2^Se^{C_1S}τ_m(2+log(1/τ_m)) ≤ CS2^Se^{-2S} ≤ Ce^{-S}.
*τ > τ_m, u ≥ U.* By (1), (N)(ii) applies. By (3) with p = (2,1,1,0), ε ≤ 1/2, P_{p,u}(A) ≤ 1, the integrand is ≤ C(1+τ)τ^{-1}e^{-2S-Sc_0u²/2}, and u² ≥ (a²+τ²)/(K²m̄) by (1). So the integral is
≤ Ce^{-2S}∫∫_{a>0,τ>τ_m}(1+τ)τ^{-1}e^{-c_0(a²+τ²)/(2K²m̄)}da dτ ≤ CSe^{-2S}; the sum over at most 2^S sets is ≤ Ce^{-S}.
*τ > τ_m, u ≤ U, d_*(q) ≥ ϱ.* Now a,τ ≤ s ≤ K√m̄U and q ∈ 𝒬_ϱ := {q ∈ 𝒬: d_*(q) ≥ ϱ}, a compact set without star points. By (N)(i) and continuity each q̄ ∈ 𝒬_ϱ has p, η > 0 and an open neighbourhood Q in 𝒬 with
𝓔_p ≤ -η and D(p,U)|u-ū| ≤ η/4 on Q. Finitely many (Q_j,p_j,η_j,u_j) cover 𝒬_ϱ; let η = min η_j and 2ε = η/4. Fix (a,τ). By (3), the sum over the A with q(A,a,τ) ∈ Q_j of the integrands is
≤ C(1+τ)τ^{-1}e^{S(-η+η/4+η/4)}Σ_AP_{p_j,u_j}(A) = C(1+τ)τ^{-1}e^{-ηS/2}. Sum over j and integrate over 0 < a ≤ K√m̄U, τ_m < τ ≤ K√m̄U, where ∫(1+τ)τ^{-1}dτ ≤ CS. The result is ≤ CSe^{-ηS/2}. ∎

**Lemma 2.** For each η > 0 there is ϱ > 0 with
 Σ_A∫∫f_k(a,τ)Π_{i∉A}Φ(-r_iu)Π_A(a,τ)1{a > 0, τ > τ_m, u ≤ U, d_*(q) < ϱ}da dτ ≤ C_ηe^{ηS}.

*Proof.* The set 𝒮 = {q_*(ν): ν ∈ 𝒦} is compact. By (N)(i) and continuity each of its points q_*(ν̄) has an open neighbourhood Q in 𝒬 on which 𝓔_p ≤ η/4 and D(p,U)|u-ū| ≤ η/4, p = p_*(ν̄). Finitely many Q_j cover 𝒮. There
is ϱ > 0 with {d_* < ϱ} ⊂ ∪Q_j: otherwise there are q_n ∈ 𝒬 \ ∪Q_j with d_*(q_n) → 0, and a limit point lies in 𝒮 and in the closed set 𝒬 \ ∪Q_j. With 2ε = η/4 in (3), for fixed (a,τ) the sum over A with
q ∈ Q_j is ≤ C(1+τ)τ^{-1}e^{3ηS/4}. Integrate as before; the factor CS is absorbed in e^{ηS/4}. ∎

## 3. Tilted estimates

Let 𝓛 be the set of continuous h: [0,∞)² → [-1,1] with |h(s,v)-h(s,v')| ≤ |v-v'|. Fix h ∈ 𝓛, t ∈ [0,1]. For a solution put

  y = ux ∈ [0,∞)^S, so |y| = √S/K and y_A = R_1b̂+R_2ζ, R_1 = √S a/(sK), R_2 = √S τ/(sK), R_1²+R_2² = S/K²,   (5)

because u|x| = √S/K. For i ∉ A, y_i = 0. Let 𝒫_κ be the property Σ_{i≤S}h(r_i,y_i) ≥ κS, κ ∈ R, and Π_A^κ(a,τ) = P_ζ(ab̂+τζ > 0, 𝒫_κ). Put
 L^t(θ,λ;s) = ∫_0^∞(2π)^{-1/2}e^{-θv²/2+λv+th(s,v)}dv ∈ [e^{-1}L(θ,λ), eL(θ,λ)].

**Lemma 3.** For θ,ℓ,ε > 0 there is C = C(θ,ℓ,ε) such that for all t ∈ [0,1], κ, A, a > 0, τ > 0
 Π_A^κ(a,τ) ≤ C(τ/s)^{-(k-1)}(β/e)^{k/2}exp(S[θ/(2K²)-ℓa/K²-tκ+ε])·Π_{i∈A}L^t(θ,uℓr_i;r_i)·Π_{i∉A}e^{th(r_i,0)}.

*Proof.* Let H(y') = Π_{i∈A}(2π)^{-1/2}exp(-θy_i'²/2+uℓr_iy'_i+th(r_i,y'_i)), so ∫_{y'>0}H = Π_{i∈A}L^t(θ,uℓr_i;r_i). Write y' = ρ_1b̂+ρ_2ζ, ρ_2 > 0, dy' = ρ_2^{k-2}dρ_1dρ_2dζ, the sphere having total mass
σ_k = 2π^{(k-1)/2}/Γ((k-1)/2). Since Σ_{i∈A}r_iy'_i = √(mS)ρ_1,
 H = (2π)^{-k/2}exp(-θ(ρ_1²+ρ_2²)/2+uℓ√(mS)ρ_1+tΣ_{i∈A}h(r_i,y'_i)).
Let δ ∈ (0,1], and consider the window ρ_1 ∈ [R_1,R_1+δ√S], ρ_2 ∈ [R_2/(1+δ),R_2]. Let ζ satisfy the event in Π_A^κ, and let y_A be the vector (5) for this ζ.
- *Positivity on the window.* y'_i > 0 iff b̂_i+(ρ_2/ρ_1)ζ_i > 0. As b̂_i ≥ 0 and this holds at ratio R_2/R_1 = τ/a, it holds for all smaller positive ratios (if ζ_i ≤ 0 the left side only grows when the ratio decreases; if
 ζ_i > 0 it is always positive). On the window ρ_2/ρ_1 ≤ R_2/R_1.
- *The tilt on the window.* |y'-y_A| ≤ |ρ_1-R_1|+|ρ_2-R_2| ≤ δ√S+δR_2 ≤ δ(1+1/K)√S. By the Lipschitz condition and Cauchy-Schwarz, Σ_{i∈A}|h(r_i,y'_i)-h(r_i,y_i)| ≤ √k|y'-y_A| ≤ δ(1+1/K)S. So
 Σ_{i∈A}h(r_i,y'_i) ≥ κS-Σ_{i∉A}h(r_i,0)-δ(1+1/K)S.
- *The other factors.* |y'| ≤ √S(1/K+δ), and uℓ√(mS)ρ_1 ≥ uℓ√(mS)·√S a/(sK) = Sℓa/K² by (1).
Integrating H over the window and these ζ,
 Π_{i∈A}L^t(θ,uℓr_i;r_i) ≥ Π_A^κ·σ_k(2π)^{-k/2}·δ√S·(δR_2/(1+δ))(R_2/(1+δ))^{k-2}
   ·exp(S[-θ(1/K+δ)²/2+ℓa/K²+tκ-tδ(1+1/K)])·Π_{i∉A}e^{-th(r_i,0)}.
By Stirling's bound, Γ((k-1)/2) ≤ C(k/2)^{k/2}e^{-k/2}, so σ_k(2π)^{-k/2}S^{k/2} ≥ cπ^{k/2}(2e/k)^{k/2}(S/(2π))^{k/2} = c(e/α)^{k/2}. With r̂_2 = R_2/√S = τ/(sK), √S R_2^{k-1} = S^{k/2}r̂_2^{k-1}, and α^{k/2}r̂_2^{-(k-1)} = K^{-1}β^{k/2}(τ/s)^{-(k-1)}. So
 Π_A^κ ≤ Cδ^{-2}(1+δ)^k(β/e)^{k/2}(τ/s)^{-(k-1)}exp(S[θ(1/K+δ)²/2-ℓa/K²-tκ+tδ(1+1/K)])Π_{i∈A}L^t·Π_{i∉A}e^{th(r_i,0)}.
Choose δ with log(1+δ)+θ(2δ/K+δ²)/2+δ(1+1/K) ≤ ε. ∎

Let p = (θ,ℓ,z,0) and
 X^t_p(u,s) = zL^t(θ,uℓs;s)e^{-s²u²/2}, Λ^t_p(ν,u) = E_νlog(Φ(-ρu)e^{th(ρ,0)}+X^t_p(u,ρ)),
and let 𝓔^t_p(q) be (2) with w = 0 and Λ^t_p in place of Λ_p. Let P^t_{p,u} be the product measure on subsets A for which i ∈ A has probability X^t_p(u,r_i)/(Φ(-r_iu)e^{th(r_i,0)}+X^t_p(u,r_i)).

**Lemma 4.** (i) For p, ε there is C such that for all t ∈ [0,1], κ, A, a,τ > 0, q = (ν_S,k/S,u,a,m)
 f_k(a,τ)Π_{i∉A}Φ(-r_iu)Π_A^κ(a,τ) ≤ C(1+τ)τ^{-1}e^{S[𝓔^t_p(q)-tκ+2ε]}P^t_{p,u}(A).
(ii) There is D = D(p,U) with P^t_{p,u}(A) ≤ e^{DS|u-u'|}P^t_{p,u'}(A) for u,u' ∈ [0,U], t ∈ [0,1].
(iii) 𝓔^t_p(q) is continuous in q for fixed p, t.

*Proof.* (i) By (1), Sτ²/(2K²) = Smu²/2-Sa²/(2K²) and Smu² = Σ_{i∈A}r_i²u², so e^{Sg_α} = (τ/s)^kexp((S/(2K²))[a²-(1-a)²/(1+γ)])Π_{i∈A}e^{-r_i²u²/2}. Insert this into the second bound of (B) and multiply by Lemma 3. The powers combine to
(1+τ)sτ^{-2}(τ/s)^k(τ/s)^{-(k-1)} = (1+τ)/τ. The product over species is
 Π_{i∈A}L^t(θ,uℓr_i;r_i)e^{-r_i²u²/2}·Π_{i∉A}Φ(-r_iu)e^{th(r_i,0)} = z^{-k}e^{SΛ^t_p(ν_S,u)}P^t_{p,u}(A),
and the remaining exponentials are those of (2) with -tκ+2ε added.
(ii) Let ϱ_i = X^t_p(u,r_i)/(Φ(-r_iu)e^{th(r_i,0)}) and π_i = ϱ_i/(1+ϱ_i). |∂_ulog π_i| and |∂_ulog(1-π_i)| are at most |∂_ulog ϱ_i|, and ∂_ulog ϱ_i = ℓr_iv̄_i-r_i²u+r_iφ(r_iu)/Φ(-r_iu), v̄_i the mean of v under the weight
e^{-θv²/2+uℓr_iv+th(r_i,v)} on (0,∞). As e^{-1} ≤ e^{th} ≤ e, v̄_i is at most e² times the mean for t = 0, which is (λ+φ(λ)/Φ(λ))/√θ ≤ (λ+1)/√θ, λ = uℓr_i/√θ ≥ 0. With φ(y)/Φ(-y) ≤ 1+y (y ≥ 0), |∂_ulog ϱ_i| ≤ C(p,U)(1+r_i²). Sum over i: Σ(1+r_i²) ≤ (1+m̄)S.
(iii) The argument of the logarithm differs from the one for t = 0 by a factor in [e^{-1},e], so the logarithm is at most C(1+ρ²) in modulus, locally uniformly in u, and it is jointly continuous in (u,ρ) by dominated convergence. (CP) gives continuity of Λ^t_p.
The other terms are those of (2). ∎

**Lemma 5.** For ν ∈ 𝒦 let h̄(ν) = E h(ρ,(g+ρu_*)_+/z_*), u_* = u_*(ν), z_* = z_*(ν). h̄ is continuous on 𝒦, and for t ∈ [0,1], p = p_*(ν),
 𝓔^t_p(q_*(ν)) ≤ t h̄(ν)+t²/2.

*Proof.* The functions s ↦ E h(s,(g+su_*(ν))_+/z_*(ν)) are continuous, bounded by 1, and depend on ν locally uniformly in s, since u_*, z_* are continuous, z_* > 0, and h is uniformly continuous on compact sets. (CP) gives the first claim.
Let j_s(t) = log(Φ(-su_*)e^{th(s,0)}+X^t_p(u_*,s)). With θ = z_*², ℓ = z = z_*,
 X^t_p(u_*,s) = ∫_0^∞z_*(2π)^{-1/2}e^{-(z_*v-u_*s)²/2}e^{th(s,v)}dv = E[e^{th(s,(g+su_*)/z_*)}; g+su_* > 0].
So j_s(t) = log E e^{th(s,Y_s)}, Y_s = (g+su_*)_+/z_*. Hence j_s(0) = 0, j_s'(0) = E h(s,Y_s), and j_s'' is the variance of h under a probability measure, at most 1. So j_s(t) ≤ tE h(s,Y_s)+t²/2, and
Λ^t_p(ν,u_*) ≤ t h̄(ν)+t²/2 = Λ^0_p(ν,u_*)+t h̄(ν)+t²/2. The claim follows from 𝓔_{p_*}(q_*(ν)) ≤ 0 in (N)(i). ∎

**Lemma 6.** For h ∈ 𝓛 and ε' ∈ (0,1] the expected number of solutions with |S^{-1}Σ_{i≤S}h(r_i,ux_i)-h̄(ν_S)| ≥ ε' is ≤ Ce^{-cS}, C, c depending on h, ε'.

*Proof.* As -h ∈ 𝓛, it is enough to treat S^{-1}Σh(r_i,ux_i) ≥ κ_S := h̄(ν_S)+ε'. Let t = ε'. By Lemma 5, the function 𝓔^t_p(q)-t(h̄(ν)+ε'), with p = p_*(ν̄) fixed, is at q = q_*(ν̄) at most -tε'+t²/2 = -ε'²/2. It is continuous in q, so
there is an open neighbourhood Q of q_*(ν̄) in 𝒬 on which it is ≤ -ε'²/4 and D(p,U)|u-ū| ≤ ε'²/16. Finitely many Q_j cover the compact set 𝒮, and {d_* < ϱ} ⊂ ∪Q_j for some ϱ > 0 (as in Lemma 2). By Lemma 1 it remains to
count solutions with τ > τ_m, u ≤ U, d_*(q) < ϱ. By (4) and Lemma 4 with 2ε = ε'²/16, for fixed (a,τ) the sum over A with q ∈ Q_j of the integrands is ≤ C(1+τ)τ^{-1}e^{-ε'²S/8}. Sum over j and integrate over a ≤ K√m̄U,
τ_m < τ ≤ K√m̄U; the factor is ≤ CS. ∎

## 4. Proof of Theorem 1

Let μ̂_ν be the law of (ρ,(g+ρu_*)_+/z_*), and for a solution let μ̂^S = S^{-1}Σδ_{(r_i,ux_i)}. Both second coordinates have the same second moment:
 u²|x|²/S = 1/K² and E(g+ρu_*)_+²/z_*² = F_ν(u_*)/z_*² = 1/K².   (6)

**Lemma 7.** ν ↦ μ̂_ν is W_2-continuous on 𝒦. For ε_0 > 0 there are h_1,…,h_n ∈ 𝓛 and ε' > 0 such that, for each ν ∈ 𝒦 and each law μ on [0,∞)² with first marginal ν, ∫v²dμ = 1/K² and |∫h_jdμ-h̄_j(ν)| ≤ ε' for j ≤ n, one has
W_2(μ,μ̂_ν) ≤ ε_0.

*Proof.* W_2-convergence is weak convergence plus convergence of second moments. There is a countable set {h_1,h_2,…} of 1-Lipschitz functions [0,∞)² → [-1,1] that determines probability laws; these lie in 𝓛. Laws with bounded second moments are tight, so for them convergence of all ∫h_j is weak convergence. If ν_n → ν, then
∫h_jdμ̂_{ν_n} = h̄_j(ν_n) → h̄_j(ν) for each j by Lemma 5, and the second moments E_{ν_n}ρ²+1/K² converge. So μ̂_{ν_n} → μ̂_ν. If the second claim fails for some ε_0, there are for each n ν_n ∈ 𝒦 and μ_n with first marginal ν_n,
∫v²dμ_n = 1/K², |∫h_jdμ_n-h̄_j(ν_n)| ≤ 1/n for j ≤ n, and W_2(μ_n,μ̂_{ν_n}) > ε_0. Pass to a subsequence with ν_n → ν ∈ 𝒦. Then ∫h_jdμ_n → h̄_j(ν) for all j, so μ_n → μ̂_ν weakly, and the second moments converge to
E_νρ²+1/K². So μ_n → μ̂_ν and μ̂_{ν_n} → μ̂_ν in W_2, a contradiction. ∎

*Proof of Theorem 1.* Let ε_0, ϱ > 0. By Markov's inequality, Lemmas 1 and 6 (for h_1,…,h_n, ε' of Lemma 7) and the remark on exceptional supports, with probability ≥ 1-Ce^{-cS} every solution satisfies d_*(q) < ϱ and W_2(μ̂^S,μ̂_{ν_S}) ≤ ε_0 (the
hypotheses of Lemma 7 hold by (6)). d_*(q) < ϱ gives ||A|/S-α_*| < ϱ and |u-u_*| < ϱ. The empirical law μ^S of (r_i,x_i) and μ_{ν_S} are the images of μ̂^S and μ̂_{ν_S} under (s,v) ↦ (s,v/u) and (s,v) ↦ (s,v/u_*). The first map has Lipschitz constant max(1,1/u), and
the two maps move a point by |1/u-1/u_*|v from each other. So by (6)
 W_2(μ^S,μ_{ν_S}) ≤ max(1,1/u)ε_0+|1/u-1/u_*|/K.
As u_* is bounded below by a positive constant on 𝒦, the right side is ≤ ε for ε_0, ϱ small. The same computation with u = u_*(ν'), ν' → ν, and Lemma 7 give the continuity of ν ↦ μ_ν. If ν_S → ν ≠ δ_0, take 𝒦 = {ν}∪{ν_S: S ≥ S_1}, which is compact and does not contain
δ_0 for S_1 large, and use the continuity of μ_ν and α_*. ∎

---

# Part II. Local stability

## 5. Reduction

Let x be a solution with support A. By [UG, proof of Lemma 1], a.s. r_i+K(Gx)_i < 0 for all solutions x and i ∉ A. The linearization at x has the rows (r_i+K(Gx)_i)e_i for i ∉ A and x_i(-e_i+KG_i·) for i ∈ A. It is block triangular, with the eigenvalues r_i+K(Gx)_i < 0,
i ∉ A, and those of -diag(x_A)M_A. If λ is an eigenvalue of -diag(x_A)M_A with eigenvector w, then (λdiag(x_A)^{-1}+M_A)w = 0. So Theorem 2(a) follows from (b), and (b) is about

  T_λ = Λ+M_A, Λ = λdiag(x_A)^{-1}, Re λ ≥ 0.

**The conditioned matrix.** Fix k ≥ 2, x ∈ (0,∞)^k, b ∈ R^k with b ≠ 0, and let a, τ be defined from (x,b) as in Section 1 (b for r_A), ω = x/|x|, P = I-ωωᵀ, and ē a unit vector ⊥ ω with b/|x| = aω+τē. By [UC, Section 1, (3)], in an orthonormal basis (ω,ē,…) the matrix
M = I-KG_k conditioned on Mx = b has the law of [[a,vᵀ],[τe,I-KG_{k-1}]], v = γτe+K√(1-γ²)h, with G_{k-1} elliptic of size k-1, h ~ N(0,I_{k-1}/S) independent, e = (1,0,…,0)ᵀ. The compression to ω^⊥ of an elliptic matrix G° of size k is elliptic of size k-1 (orthogonal
invariance). As h and -h have the same law, conditionally on Mx = b

  M = A_0-KX in law, A_0 = P+aωωᵀ+τēωᵀ+γτωēᵀ, X = PG°P+√(1-γ²)ωhᵀP,   (7)

with G° elliptic of size k and h ~ N(0,I_k/S) independent. By [UC, Section 1] G° = pΓ+qΓᵀ with (|p|+|q|)² ≤ 2 and Γ with independent N(0,1/S) entries. So X is a linear function of a standard Gaussian vector ξ, and since ‖X‖²_HS = ‖PG°P‖²_HS+(1-γ²)|Ph|²,

  ξ ↦ X is Lipschitz with constant √(2/S) in the Hilbert-Schmidt norm.   (8)

**Lemma 8 (covariances).** For every complex k x k matrix C,
 E[XCX] = (γ/S)tr(PC)P+R_C, R_C = S^{-1}[PCᵀP+(1-γ²)ωωᵀCᵀP], ‖R_C‖ ≤ 2‖C‖/S,
 E[X*CX] = S^{-1}[tr(PC)P+γPCᵀP+(1-γ²)(ωᵀCω)P],
 E[XCX*] = S^{-1}[tr(PC)P+γPCᵀP+(1-γ²)tr(PC)ωωᵀ].
For C ≥ 0 the last two have norm ≤ S^{-1}(tr C+2‖C‖). For C = I they have norm ≤ (k+1)/S ≤ 2.

*Proof.* E G°_ijG°_lm = S^{-1}(δ_ilδ_jm+γδ_imδ_jl). So E[G°CG°] = S^{-1}(Cᵀ+γtr(C)I), E[G°ᵀCG°] = S^{-1}(tr(C)I+γCᵀ) = E[G°CG°ᵀ]. Replace C by PCP and multiply by P on both sides; tr(PCP) = tr(PC). The mixed terms of G° and h have mean 0. With E hhᵀ = I/S:
E[ωhᵀPCωhᵀP] = S^{-1}ω(PCω)ᵀP = S^{-1}ωωᵀCᵀP, E[Phωᵀ C ωhᵀP] = S^{-1}(ωᵀCω)P, E[ωhᵀPCPhωᵀ] = S^{-1}tr(PC)ωωᵀ. For the bounds: |γ| < 1, 1-γ² ≤ 1, and the third matrix is block diagonal with respect to ω, ω^⊥. For C = I use tr P = k-1. ∎

## 6. The scalar fixed point

For 0 < β < (1+γ)^{-2} let z = z(β) be the root of y²-y+γβ = 0 in (√β,∞) [UG, (Q3)], and

  ζ_0(β) = z(β) if γ ≥ 0, ζ_0(β) = 1 if γ < 0.

**Lemma 9.** z = 1-γβ/z. For γ ≥ 0: 1/2 < z ≤ 1. For γ < 0: z > 1. In both cases 4ζ_0(β) > (1+γ)²β/z(β).

*Proof.* The first identity is z²-z+γβ = 0 divided by z; it gives z ≤ 1 for γ ≥ 0 and z > 1 for γ < 0. Let γ ≥ 0. z is the larger root (for γ > 0 the other root is γβ/z < β/z < √β; for γ = 0 the roots are 0, 1). The discriminant 1-4γβ is positive, as γβ < γ/(1+γ)² < 1/4, so
z > 1/2 and 4z² > 1 > (1+γ)²β. Let γ < 0. Then (1+γ)²β/z < 1 < 4. ∎

**Lemma 10.** Let D_i ∈ C, Re D_i ≥ 1, i ≤ k, and β = K²k/S < (1+γ)^{-2}. There is η ∈ C with
 η = γK²S^{-1}Σ_{i≤k}(D_i-η)^{-1}, Re(1-η) ≥ ζ_0(β), Re(D_i-η) ≥ ζ_0(β), K²S^{-1}Σ_{i≤k}|D_i-η|^{-2} ≤ β/z(β)² < 1.

*Proof.* With η = γK²μ we need a fixed point of Φ(μ) = S^{-1}Σ_i(D_i-γK²μ)^{-1}. Let α = k/S, z = z(β).
*γ ≥ 0.* On the disc |μ| ≤ α/z, Re(D_i-γK²μ) ≥ 1-γβ/z = z, so |Φ(μ)| ≤ α/z. Φ is continuous and maps the disc to itself; by Brouwer it has a fixed point. There Re(1-η) ≥ z, |D_i-η| ≥ z, and the sum is ≤ K²α/z² = β/z².
*γ < 0.* On the compact convex set {Re μ ≥ 0, |μ| ≤ α}, Re(D_i+|γ|K²μ) ≥ 1, so the terms (D_i+|γ|K²μ)^{-1} have positive real part and modulus ≤ 1, and Φ maps the set to itself. Take a fixed point μ. Re(1-η) = 1+|γ|K²Re μ ≥ 1, likewise Re(D_i-η) ≥ 1. Let
t = K²Re μ ≥ 0, w_i = D_i-η, Re w_i ≥ 1+|γ|t. As Re(1/w_i) = Re w_i/|w_i|², we have Re(1/w_i) ≤ 1/Re w_i and |w_i|^{-2} = Re(1/w_i)/Re w_i. The first gives t = K²S^{-1}ΣRe(1/w_i) ≤ β/(1+|γ|t), i.e. t(1+|γ|t) ≤ β. The number t_0 = β/z has 1+|γ|t_0 = z, so t_0(1+|γ|t_0) = β, and t ≤ t_0. The second gives
K²S^{-1}Σ|w_i|^{-2} ≤ t/(1+|γ|t) ≤ t_0/(1+|γ|t_0) = β/z².
In both cases β/z² < 1 as z > √β. ∎

(For D = I this is an equality: the condition β/z(β)² < 1 on the whole half plane Re D ≥ 1 is the condition β < (1+γ)^{-2} for D = I.)

## 7. The range of (k,a,τ), and an accretive matrix

**Lemma 11.** For ν ∈ 𝒦 one has 0 < K²m_*u_*²-a_*² and
 (1+γ)²(K²m_*u_*²-a_*²) < 4a_*ζ_0(β_*).

*Proof.* By [UG, Lemma 6], β_* < (1+γ)^{-2}, z_* = z(β_*), a_* ∈ (0,1). With f_1(s) = E(g+s)_+ = sΦ(s)+φ(s) one has F_ν(u)-P_ν(u) = uE[ρf_1(ρu)] [UG, (7)]. So a_*z_* = z_*²-β_* = K²(F_ν-P_ν)(u_*) = K²u_*E[ρf_1(ρu_*)] > K²u_*²E[ρ²Φ(ρu_*)] = K²m_*u_*², as f_1(s) > sΦ(s) and P(ρ > 0) > 0. Hence
K²m_*u_*²-a_*² < a_*(z_*-a_*) = a_*β_*/z_*, and by Lemma 9 (1+γ)²β_*/z_* < 4ζ_0(β_*). For the first inequality, by Cauchy-Schwarz with f_1(s) = E[(g+s)_+1{g+s>0}],
(E[ρf_1(ρu_*)])² ≤ E[(g+ρu_*)_+²]E[ρ²1{g+ρu_*>0}] = F_ν(u_*)m_*, strict as (g+ρu_*)_+ is not a multiple of ρ1{g+ρu_*>0}; and a_*² = K⁴u_*²(E[ρf_1(ρu_*)])²/z_*² < K²u_*²m_*. ∎

All quantities in Lemma 11 are continuous in ν ∈ 𝒦 (ζ_0 is continuous for fixed γ), and 𝒦 is compact. So there is r_1 ∈ (0,1/4], depending on (γ,K,𝒦) only, such that with

  𝒢 = {(k,a,τ): k ≥ 2, a > 0, τ > 0, and for some ν ∈ 𝒦: |k/S-α_*(ν)| ≤ r_1, |a-a_*(ν)| ≤ r_1, τ² ≤ K²m_*(ν)u_*(ν)²-a_*(ν)²+r_1}

we have on 𝒢, with β = K²k/S: k ≥ S/4 (as α_* ≥ 1/2 [UG, Lemma 6]), β ≤ β_1 for some β_1 < (1+γ)^{-2}, a and τ are bounded, a is bounded below by a positive constant, and

  4aζ_0(β)-(1+γ)²τ² ≥ c.   (9)

In Lemmas 12 to 15, (x,b) is such that (k,a,τ) ∈ 𝒢, x ∈ (0,∞)^k is otherwise arbitrary, and all constants are uniform in S, x, b and λ, Re λ ≥ 0.

**Lemma 12.** Let D_i = 1+λ/x_i, η as in Lemma 10, and N = Λ+A_0-ηP. Then Re⟨w,Nw⟩ ≥ c|w|² for w ∈ C^k. So 𝖱 := N^{-1} exists, ‖𝖱‖ ≤ C, and
 |γK²S^{-1}tr(P𝖱)-η| ≤ C/S, K²S^{-1}‖𝖱‖²_HS ≤ β/z(β)²+CS^{-1/2}.

*Proof.* Write w = c_1ω+p, p ⊥ ω. Since Pw = p, by (7)
 Re⟨w,Nw⟩ = Re λ·Σ|w_i|²/x_i+Re(1-η)|p|²+a|c_1|²+Re(τ⟨p,ē⟩c_1+γτc̄_1⟨ē,p⟩).
⟨p,ē⟩c_1 is the complex conjugate of c̄_1⟨ē,p⟩, so the last term is (1+γ)τRe(c̄_1⟨ē,p⟩) ≥ -(1+γ)τ|c_1||p|. With Re λ ≥ 0, x_i > 0 and Lemma 10
 Re⟨w,Nw⟩ ≥ ζ_0(β)|p|²-(1+γ)τ|c_1||p|+a|c_1|².
By (9) this quadratic form in (|c_1|,|p|) has determinant ≥ c/4, and its trace is positive and bounded, so its smallest eigenvalue is ≥ c. Hence ‖N^{-1}‖ ≤ C.
Let 𝖣 = Λ+(1-η)I = diag(D_i-η), ‖𝖣^{-1}‖ ≤ 1/ζ_0(β) ≤ 2. N-𝖣 = -(1-η)ωωᵀ+aωωᵀ+τēωᵀ+γτωēᵀ has rank ≤ 2, and its norm is ≤ C because |η| ≤ K²k/(Sζ_0) ≤ C. So 𝖱-𝖣^{-1} = -𝖱(N-𝖣)𝖣^{-1} has rank ≤ 2 and norm ≤ C, so trace and Hilbert-Schmidt norm ≤ C. Also |tr(P𝖱)-tr 𝖱| = |ωᵀ𝖱ω| ≤ C.
As γK²S^{-1}tr 𝖣^{-1} = η, the first bound follows. ‖𝖱‖_HS ≤ ‖𝖣^{-1}‖_HS+C, and K²S^{-1}‖𝖣^{-1}‖²_HS ≤ β/z(β)², so the square is ≤ β/z(β)²+CS^{-1/2}. ∎

## 8. The free model and the smallest singular value for one λ

**(M) Matrix concentration** [BBvH = A. S. Bandeira, M. T. Boedihardjo, R. van Handel, *Matrix concentration inequalities and free probability*, Invent. Math. 234 (2023), 419-487, Theorem 2.1; arXiv:2108.06312]. Let H = H_0+Σ_{j≤n}ξ_jH_j with self-adjoint d x d matrices H_j and independent standard
Gaussian ξ_j, and H_free = H_0⊗1+ΣH_j⊗s_j with a free semicircular family (s_j). Put σ(H)² = ‖ΣH_j²‖, v(H)² = the norm of the d² x d² covariance matrix of the entries of H, σ_*(H)² = sup_{|v|=|w|=1}Σ_j|⟨v,H_jw⟩|². There is a universal constant C with
 P(sp(H) ⊂ sp(H_free)+C(v(H)^{1/2}σ(H)^{1/2}(log d)^{3/4}+σ_*(H)t)[-1,1]) ≥ 1-e^{-t²} for t ≥ 0.
There is no condition on H_0. We use it only for t = 1.

Fock space realization: s_j = l_j+l_j^*, with the creation operators l_j on the full Fock space over C^n; l_i^*l_j = δ_ij1. The vacuum state is a faithful trace on the C*-algebra generated by the s_j,
so the spectrum of H_free may be computed in this realization.

**Lemma 13.** Let X = Σ_jξ_jB_j be the Gaussian matrix in (7), B_j real k x k matrices, X_f = ΣB_j⊗s_j, T_f = (Λ+A_0)⊗1-KX_f. There are κ > 0, S0 such that for S ≥ S0 T_f is invertible with ‖T_f^{-1}‖ ≤ 1/κ.

*Proof.* Let 𝖫 = ΣB_j⊗l_j, 𝖫' = ΣB_j⊗l_j^*, so X_f = 𝖫+𝖫'. For a k x k matrix C, l_i^*l_j = δ_ij gives
 𝖫'(C⊗1)𝖫 = ΣB_jCB_j⊗1 = E[XCX]⊗1.
With 𝖱 from Lemma 12, and writing C for C⊗1,
 (1-K𝖫'𝖱)𝖱^{-1}(1-K𝖱𝖫) = 𝖱^{-1}-K𝖫'-K𝖫+K²𝖫'𝖱𝖫 = Λ+A_0-ηP+K²E[X𝖱X]-KX_f = T_f+Δ,   (10)
 Δ = K²E[X𝖱X]-ηP = (γK²S^{-1}tr(P𝖱)-η)P+K²R_𝖱, ‖Δ‖ ≤ C/S by Lemmas 8 and 12.
The off-diagonal factors: (𝖱𝖫)*(𝖱𝖫) = ΣB_i*𝖱*𝖱B_j⊗l_i^*l_j = E[X*𝖱*𝖱X]⊗1 and (𝖫'𝖱)(𝖫'𝖱)* = ΣB_i𝖱𝖱*B_j*⊗l_i^*l_j = E[X𝖱𝖱*X*]⊗1. By Lemma 8 both have norm ≤ S^{-1}(‖𝖱‖²_HS+2‖𝖱‖²). So by Lemma 12
 K²max(‖𝖱𝖫‖²,‖𝖫'𝖱‖²) ≤ β/z(β)²+CS^{-1/2} ≤ q_0² < 1 for S ≥ S0,
with q_0 uniform, as β/z(β)² is continuous and < 1 on the compact range of β, which lies in (0,β_1]. So the left side of (10) is invertible, with inverse (1-K𝖱𝖫)^{-1}𝖱(1-K𝖫'𝖱)^{-1} of norm ≤ C/(1-q_0)². Since ‖Δ‖ ≤ C/S, T_f is invertible for S ≥ S0, with a uniform bound. ∎

**Lemma 14.** There are κ > 0, C, c such that, for M as in (7), P(s_min(Λ+M) < κ/2) ≤ Ce^{-cS}.

*Proof.* Let T = Λ+M = Λ+A_0-KX, and H = [[0,T],[T*,0]], self-adjoint of size d = 2k, with eigenvalues ± the singular values of T. H_free = [[0,T_f],[T_f*,0]], because the B_j are real and s_j = s_j^*. By Lemma 13 sp(H_free)∩(-κ,κ) = ∅ (H_free² = diag(T_fT_f*,T_f*T_f) ≥ κ²).
The parameters: σ(H)² = K²max(‖E XX*‖,‖E X*X‖) ≤ 2K² by Lemma 8. For a matrix B with ‖B‖_HS = 1, Σ_{ij}B̄_ij(H-H_0)_ij is a linear function of ξ. Its real and imaginary parts have, by (8), Lipschitz constants ≤ √2K√(2/S), so E|·|² ≤ 8K²/S. Thus σ_*(H)² ≤ v(H)² ≤ 8K²/S. By (M) with t = 1, with probability ≥ 1-e^{-1} > 1/2
 s_min(T) ≥ κ-CS^{-1/4}(log 2S)^{3/4}-CS^{-1/2} ≥ 3κ/4 for S ≥ S0.
s_min is 1-Lipschitz in the Hilbert-Schmidt norm, so s_min(T) is a K√(2/S)-Lipschitz function of ξ. By Gaussian concentration P(|s_min(T)-E s_min(T)| ≥ κ/8) ≤ 2e^{-cS} < 1/2 for S ≥ S0, so E s_min(T) ≥ 5κ/8, and P(s_min(T) < κ/2) ≤ 2e^{-cS}. ∎

## 9. All λ at once

**Lemma 15.** There are κ_2 ∈ (0,κ/2], C, c such that, for M as in (7),
 P(s_min(Λ+M) < κ_2 for some λ with Re λ ≥ 0) ≤ Ce^{-cS}, Λ = λdiag(x)^{-1}.

*Proof.* Let KG := I-M (the conditioned matrix KG_k), D_λ = I+Λ, E_λ = D_λ^{-1} = diag((1+λ/x_i)^{-1}). As Re(1+λ/x_i) ≥ 1, ‖E_λ‖ ≤ 1 and |D_λw| ≥ |w|. T_λ = Λ+M = D_λ-KG = D_λ(I-KE_λG), so

  s_min(T_λ) ≥ s_min(I-KE_λG).   (11)

Conversely, if T_λ is invertible, (I-KE_λG)^{-1} = I+(I-KE_λG)^{-1}KE_λG = I+KT_λ^{-1}G. By (7), KG = I-A_0+KX, and ‖G°‖ ≤ 5, |h| ≤ 2 e.l., so ‖KG‖ ≤ C_G e.l., with a constant C_G ≥ 1/2. If in addition s_min(T_λ) ≥ κ/2, then

  s_min(I-KE_λG) ≥ κ' := 1/(1+2C_G/κ).   (12)

*A net.* Let δ ∈ (0,1/2]. We claim: there is a set 𝒩 ⊂ {Re λ ≥ 0}, depending on x and δ only, with |𝒩| ≤ C_δS, such that each λ with Re λ ≥ 0 has a λ' ∈ 𝒩 with ‖E_λ-E_λ'‖ ≤ 2δ. Put 0 ∈ 𝒩. For λ ≠ 0 write λ = ρe^{iϑ}, |ϑ| ≤ π/2, and let 𝒰 = ∪_{i≤k}[log x_i-log(1/δ),log x_i+log(1/δ)], a union of
at most k disjoint intervals of total length ≤ 2k log(1/δ).
- If log ρ ∉ 𝒰, then for each i, with t_i = λ/x_i: either ρ < δx_i and |(1+t_i)^{-1}-1| = |t_i|/|1+t_i| ≤ |t_i| ≤ δ, or ρ > x_i/δ and |(1+t_i)^{-1}| ≤ 1/|t_i| ≤ δ (as |1+t|² ≥ 1+|t|² for Re t ≥ 0). Which case holds depends on the component of R\𝒰 containing log ρ only. There are at most k+1 components; take
 one λ' for each. Two λ with log ρ in the same component have E_λ at distance ≤ 2δ.
- If log ρ ∈ 𝒰, take a grid of mesh δ in (log ρ,ϑ) in each of the intervals times [-π/2,π/2], end points included; these are ≤ C_δk points. The derivatives of (1+t_i)^{-1} with respect to log ρ and ϑ have modulus |t_i|/|1+t_i|² ≤ |t_i|/(1+|t_i|²) ≤ 1/2, so some grid point has ‖E_λ-E_λ'‖ ≤ δ.

*Conclusion.* Let δ = min(1/2,κ'/(4C_G)). By Lemma 14 and a union bound over the at most C_δS points of 𝒩, e.l. s_min(T_λ') ≥ κ/2 for all λ' ∈ 𝒩 and ‖KG‖ ≤ C_G. Then by (12) s_min(I-KE_λ'G) ≥ κ' on 𝒩, and for general λ, with λ' ∈ 𝒩 as in the claim, s_min(I-KE_λG) ≥ κ'-2δC_G ≥ κ'/2. By (11) s_min(T_λ) ≥ κ'/2 =: κ_2. ∎

## 10. From the conditioned matrix to the solution

For x ∈ (0,∞)^k let Bad(x) be the set of real k x k matrices M with s_min(λdiag(x)^{-1}+M) < κ_2 for some λ, Re λ ≥ 0. {(M,x): M ∈ Bad(x)} is a union of open sets, so open.

**Lemma 16.** There is c_5 > 0 such that for (k,a,τ) ∈ 𝒢, E[|det M|1{M ∈ Bad(x)} | Mx = b] ≤ Ce^{-c_5S}E[|det M| | Mx = b].

*Proof.* M is as in (7). By Lemma 15, P(M ∈ Bad(x)) ≤ Ce^{-4c_5S} for some c_5 > 0, and off Bad(x), with λ = 0, s_min(M) ≥ κ_2. For δ > 0 let Q = (1/2)log det(MMᵀ+δ²I) = (1/2)Σ_ilog(s_i²+δ²), s_i the singular values of M. Its gradient in M has Hilbert-Schmidt norm (Σs_i²/(s_i²+δ²)²)^{1/2} ≤ √k/(2δ), so by (8) Q
is a Lipschitz function of ξ with constant ≤ (√k/(2δ))K√(2/S) ≤ K/δ. By Gaussian concentration E e^{2Q} ≤ C_δe^{2EQ} and P(Q < EQ-C_δ) ≤ 1/4. As |det M| ≤ e^Q, by Cauchy-Schwarz
 E[|det M|1_{Bad(x)}] ≤ (E e^{2Q})^{1/2}P(Bad(x))^{1/2} ≤ C_δe^{EQ-2c_5S}.
If s_min(M) ≥ κ_2, then e^Q = |det M|Π_i(1+δ²/s_i²)^{1/2} ≤ |det M|e^{Sδ²/(2κ_2²)}. For S ≥ S0 this has probability ≥ 3/4, so with probability ≥ 1/2 also Q ≥ EQ-C_δ, and E|det M| ≥ (1/2)exp(EQ-C_δ-Sδ²/(2κ_2²)). Take δ² = 2c_5κ_2². ∎

*Proof of Theorem 2.* Let A with |A| = k ≥ 2, b = r_A ≠ 0. By [UC, (1)], for measurable F ≥ 0
 E F(M_A,M_A^{-1}b) = ∫_{R^k}p_{Mx}(b)E[F(M,x)|det M| | Mx = b]dx,
p_{Mx} the density of Mx for fixed x. By (R) the rows outside A are independent of G_AA and give the factor Π_{i∉A}Φ(-r_iu), a function of |x|. So for a set 𝒢' of (A,a,τ), contained in {(k,a,τ) ∈ 𝒢}, the expected number of solutions x with support A, (A,a,τ) ∈ 𝒢' and M_A ∈ Bad(x_A) is
 ∫_{x>0,(A,a,τ)∈𝒢'}p_{Mx}(b)Π_{i∉A}Φ(-r_iu)E[|det M|1_{Bad(x)} | Mx = b]dx.
By Lemma 16 this is at most Ce^{-c_5S} times the same integral without the indicator, and the latter is the expected number of solutions with support A and (A,a,τ) ∈ 𝒢', given by (4).
Apply Lemma 2 with η = c_5/2: it gives ϱ > 0, which we decrease (the integral only decreases) until u ≤ U, d_*(q) < ϱ, q = (ν_S,k/S,u,a,m), implies |k/S-α_*| ≤ r_1, |a-a_*| ≤ r_1 and τ² = K²mu²-a² ≤ K²m_*u_*²-a_*²+r_1, all at ν = ν_S. So (k,a,τ) ∈ 𝒢. With 𝒢' = {τ > τ_m, u ≤ U, d_*(q) < ϱ}, the sum over A shows that the expected
number of solutions in 𝒢' with M_A ∈ Bad(x_A) is ≤ Ce^{-c_5S}C_ηe^{c_5S/2} ≤ Ce^{-c_5S/2}. By Lemma 1 and the remark on exceptional supports the expected number of solutions outside 𝒢' is ≤ Ce^{-cS}. So with probability ≥ 1-Ce^{-cS} every solution has M_A ∉ Bad(x_A), which is (b). There is exactly one solution, up to
probability Ce^{-cS}, by [UG, Theorem]. (a) follows from (b) by Section 5. ∎

## 11. Scope

- K < √2/(1+γ) enters Part II only through Part I and β_* < (1+γ)^{-2}. Two conditions appear for one λ: β/z(β)² < 1, i.e. β < (1+γ)^{-2} (the elliptic bulk with diagonal shift), and 4aζ_0 > (1+γ)²τ² (the conditioning on Mx = r_A). At the star the second always follows from the first (Lemmas 9, 11).
- Lemma 15 holds for every positive x with (k,a,τ) ∈ 𝒢; the law of x from Theorem 1 is not needed, only the localization of (|A|/S,u,a,m).
- Constants are partly from compactness, not explicit, and not uniform as K → √2/(1+γ), |γ| → 1 or 𝒦 → δ_0.
- Not covered: rates of both signs or depending on G, other entry laws, |γ| = 1, K ≥ √2/(1+γ), and global stability.
