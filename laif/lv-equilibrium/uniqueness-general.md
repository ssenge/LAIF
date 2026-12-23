# Correlated interactions and unequal nonnegative growth rates: exactly one uninvadable equilibrium

**Setting.** γ ∈ (-1,1), 0 < K < √2/(1+γ). G is the S x S centred Gaussian matrix with Var G_ij = 1/S and Cov(G_ij,G_ji) = γ/S for i ≠ j,
Var G_ii = (1+γ)/S, all other pairs independent. 𝒦 is a set of probability laws on [0,∞) that is compact for weak convergence with
second moments (the W_2 topology, which is metrizable) and does not contain δ_0. For r ∈ [0,∞)^S, ν_S = S^{-1}Σδ_{r_i} is its
empirical law, and N_r is the number of solutions x ∈ [0,∞)^S of x = (r+KGx)_+.

**Theorem.** There are C < ∞, c > 0 depending only on (γ,K,𝒦) with P(N_r ≠ 1) ≤ Ce^{-cS} for all S ≥ 1 and all deterministic
r ∈ [0,∞)^S with ν_S ∈ 𝒦.

The constants come partly from compactness. They are not explicit, and not uniform as K → √2/(1+γ), |γ| → 1, or as 𝒦 approaches δ_0.

**Conventions.** γ, K, 𝒦 are fixed. C, c > 0 depend only on them and on parameters named explicitly; they may change from line to line
and never depend on S, k, r, A. It is enough to treat S ≥ S0(γ,K,𝒦). "Exponentially likely" (e.l.): the complement has probability
≤ Ce^{-cS}. φ, Φ: standard normal density and distribution function; g ~ N(0,1); ρ has law ν and is independent of g; E_ν is the
expectation when ρ ~ ν. An elliptic matrix G_k of size k ≤ S has the covariances above (variance scale 1/S). M_A = I-KG_AA. α = k/S,
β = K²α, γ_+ = max(γ,0). For a set A, r_A = (r_i)_{i∈A}. For λ ∈ R, θ > 0:

  L(θ,λ) = ∫_0^∞(2π)^{-1/2}e^{-θv²/2+λv}dv = θ^{-1/2}e^{λ²/(2θ)}Φ(λ/√θ).

By compactness of 𝒦, E_νρ² is continuous on 𝒦 and does not vanish there, so there are 0 < m_low ≤ m̄ < ∞ with m_low ≤ E_νρ² ≤ m̄ on 𝒦.

**Continuity principle (CP).** If ν_j → ν in 𝒦, h_j → h locally uniformly on [0,∞), h_j and h are continuous and |h_j(s)| ≤ C(1+s²) for all j,
then ∫h_jdν_j → ∫h dν. *Proof.* |h| ≤ C(1+s²) too. ∫|h_j-h|dν_j ≤ sup_{[0,R]}|h_j-h|+2C sup_j∫_{s>R}(1+s²)dν_j; the last term tends to 0 as
R → ∞ because convergence with second moments gives uniform integrability of s². And ∫h dν_j → ∫h dν by definition of the topology. ∎

**Classical facts.** Homotopy invariance of the Brouwer degree, and its value at a regular value. Gaussian concentration: for F
λ-Lipschitz and ξ standard Gaussian, P(|F(ξ)-EF| ≥ t) ≤ 2e^{-t²/(2λ²)}, E e^{s(F-EF)} ≤ e^{s²λ²/2}. Stirling: Γ(y) ≤ Cy^{y-1/2}e^{-y}, y ≥ 1/2.
Mills: φ(t)/Φ(-t) ≤ 1+t for t ≥ 0.

## 1. Quoted facts that do not involve the right-hand side

These are facts of uniqueness-correlated.md, quoted with their full statements. None of them involves the vector r.

**(Q1) Representation, invariance** [Section 1]. Let p,q be real with p²+q² = 1, 2pq = γ. If Γ is k x k with independent N(0,1/S) entries, pΓ+qΓᵀ
is elliptic; |p|+|q| ≤ √2. ‖G_k‖ ≤ 5 is e.l. uniformly in k ≤ S. OG_kOᵀ has the law of G_k for every orthogonal O. G_k has a positive density.

**(Q2) Density of M^{-1}b** [Section 1, (2) to (5)]. Let k ≥ 2, M = I-KG_k, b ∈ R^k\{0}, x = M^{-1}b, and

  a = ⟨x,b⟩/|x|², τ ≥ 0 with a²+τ² = |b|²/|x|², s = √(a²+τ²) = |b|/|x|.

The conditional law of det M given Mx = b (x fixed) depends on (a,τ) only. It is the law of det M̃,

  M̃ = [[a, vᵀ],[τe, M']], v = γτe+K√(1-γ²)h, M' = I-KG_{k-1}, e = (1,0,…,0)ᵀ ∈ R^{k-1},

with h ~ N(0,I/S) independent of the elliptic matrix G_{k-1}. With Ψ_k(a,τ) = E|det M̃|, Ψ_k^-(a,τ) = E|det M̃|1{det M̃<0},
σ_k = 2π^{(k-1)/2}/Γ((k-1)/2), the pair (a,τ) has on R x (0,∞) the density

  f_k(a,τ) = σ_k(1+γ)^{-1/2}(S/(2πK²))^{k/2}τ^{k-2}s^{-k}exp(-(S/(2K²))[(1-a)²/(1+γ)+τ²])Ψ_k(a,τ),

and on the event {det M < 0} the density f_k^-, the same expression with Ψ_k^-. **f_k and f_k^- do not depend on b.** (In polar coordinates
around b/|b| all powers of |b| cancel.)

**(Q3) The function G** [Lemma 1]. For α ∈ [0,1], a ∈ R, τ > 0 let
 g_α(a,τ) = (α/2)log(τ²/(a²+τ²))-(1/(2K²))[(1-a)²/(1+γ)+τ²], G(α) = sup_{a∈R,τ>0}g_α(a,τ).
G is finite, convex, nonincreasing and continuous on [0,1], and G(α) ≥ -1/(2K²(1+γ)). Also G(0) = 0. For 0 < β = K²α < (1+γ)^{-2} the polynomial
P_β(y) = y²-y+γβ has exactly one root z(β) in (√β,∞), it is negative on [√β,z(β)) and positive on (z(β),∞); with
 a_0 = z-β/z, τ_0² = β-β²/z² (z = z(β))
one has a_0 ∈ (0,1), a_0²+τ_0² = a_0z, and (a_0,τ_0) is the unique maximizer of g_α. The functions z, a_0 are continuous in β.

**(Q4) Density bound** [Lemma 2]. For each ε > 0 there is C_ε such that for S ≥ 1, 2 ≤ k ≤ S, a ∈ R, τ > 0, α' = (k-2)/S, α = k/S,
 f_k(a,τ) ≤ C_ε(1+τ)s^{-1}e^{S[g_{α'}(a,τ)-G(α')+ε]} ≤ C_ε(1+τ)sτ^{-2}e^{S[g_α(a,τ)-G(α)+ε]}.

**(Q5) Smallest singular value** [Lemma 3]. Let 0 < β_1 < (1+γ)^{-2}. There is κ > 0 such that, uniformly in 1 ≤ k ≤ S with K²k/S ≤ β_1, it is
e.l. that s_min(I-KG_k) ≥ κ and det(I-KG_k) > 0.

**(Q6) Quadratic form of the inverse** [Lemma 4]. Let 0 < α_1 < α_2, K²α_2 < (1+γ)^{-2}, ε_1 > 0. Uniformly in k with k/S ∈ [α_1,α_2] and for a fixed unit
vector b it is e.l. that |⟨b,(I-KG_k)^{-1}b⟩-1/z(K²k/S)| ≤ ε_1. (As k ≥ α_1S, k = 1 occurs
for bounded S only.)

**(Q7) Homogeneous equation** [Lemma 9; here K < √2/(1+γ) is used]. Let 𝓗 be the event that x = (tKGx)_+ has a solution x ≠ 0 for some t ∈ [0,1].
Then P(𝓗) ≤ Ce^{-cS}.

## 2. The degree

**Lemma 1.** Off 𝓗 and a null set, N_r is finite and N_r = 1+2N_-, where N_- is the number of solutions with det M_A < 0, A the support.

*Proof.* Let F_t(x) = x-(r+tKGx)_+ on R^S, t ∈ [0,1]. Off 𝓗 the zeros of all F_t lie in one ball. Otherwise there are zeros x_j of F_{t_j} with
|x_j| → ∞, t_j → t, x_j/|x_j| → v; dividing by |x_j| gives v = (tKGv)_+, |v| = 1, which 𝓗^c excludes. So the degree of F_1 on a large ball around 0
is that of F_0(x) = x-r (as r ≥ 0), which is 1 if the ball contains r.
A.s. det M_A ≠ 0 for every A ≠ ∅: it is a polynomial in G with value 1 at G = 0. If x is a solution with support A, then M_Ax_A = r_A. A = ∅ would
mean r_+ = r = 0, excluded by ν_S ≠ δ_0. So x_A = M_A^{-1}r_A, each A supports at most one solution, N_r ≤ 2^S, and x_A ≠ 0 forces r_A ≠ 0.
Let r_A ≠ 0 and x_A = M_A^{-1}r_A. For i ∉ A the entries (G_ij)_{j∈A} are independent of G_AA (the only entries correlated with them are G_ji,
j ∈ A, which are not in G_AA). So given G_AA the variable r_i+KΣ_{j∈A}G_ijx_j is a nondegenerate Gaussian, also if r_i = 0, and is a.s. not 0. Hence a.s.
at every zero x of F_1 with support A we have (r+KGx)_i > 0 for i ∈ A and < 0 for i ∉ A. F_1 is then affine near x with Jacobian rows e_i-KG_i· (i ∈ A)
and e_i (i ∉ A), of determinant det M_A ≠ 0. The degree is (N_r-N_-)-N_- = 1. ∎

So P(N_r ≠ 1) ≤ P(𝓗)+E N_-, and by (Q7) it remains to bound E N_-.

## 3. The probability of one support

Fix A with |A| = k and r_A ≠ 0. For k = 1, M_Ax = r_A > 0 and x > 0 force M_A > 0, so A does not contribute to N_-. Let k ≥ 2, x = M_A^{-1}r_A, i.e. b = r_A in (Q2).
Put

  m = |r_A|²/S ∈ (0,E_{ν_S}ρ²], u = √S/(K|x|).

Then s = |r_A|/|x| = √(mS)·uK/√S, that is

  s = K√m u, τ² = K²mu²-a², 0 ≤ |a| ≤ K√m u.   (1)

For i ∉ A, given G_AA, Σ_{j∈A}G_ijx_j are independent N(0,|x|²/S) variables, so P(r_i+KΣ_jG_ijx_j ≤ 0 for all i ∉ A | G_AA) = Π_{i∉A}Φ(-r_iu).
Let b̂ = r_A/|r_A| and write x = |x|((a/s)b̂+(τ/s)ζ), ζ in the unit sphere of b̂^⊥. If O is orthogonal with Ob̂ = b̂, then G_AA ↦ OG_AAOᵀ preserves the
law, maps x to Ox, and preserves a, τ, det M_A. These O act transitively on the unit sphere of b̂^⊥ (for k = 2 it has two points,
exchanged by a reflection). So given (a,τ) and the sign of det M_A, ζ is uniform on this sphere. If x > 0, then ⟨x,r_A⟩ > 0, i.e. a > 0. Hence the
probability that A supports a solution with det M_A < 0 is

  π_A^- = ∫∫_{a>0,τ>0}f_k^-(a,τ)·Π_{i∉A}Φ(-r_iu)·Π_A(a,τ) da dτ, Π_A(a,τ) = P_ζ(ab̂+τζ > 0 entrywise),   (2)

where u = s/(K√m) depends on (a,τ) and on A through m.

**Lemma 2.** For θ > 0, ℓ > 0, ε > 0 there is C = C(θ,ℓ,ε) such that for all A as above and all a > 0, τ > 0

  Π_A(a,τ) ≤ C(τ/s)^{-(k-1)}(β/e)^{k/2}exp(S[θ/(2K²)-ℓa/K²+ε])·Π_{i∈A}L(θ,uℓr_i).

*Proof.* Let H(y) = Π_{i∈A}(2π)^{-1/2}e^{-θy_i²/2+uℓr_iy_i}, so ∫_{y>0}H = Π_{i∈A}L(θ,uℓr_i). Write y = ρ_1b̂+ρ_2ζ with ρ_2 > 0, so dy = ρ_2^{k-2}dρ_1dρ_2dζ,
the sphere having total mass σ_k. As Σr_iy_i = |r_A|ρ_1 = √(mS)ρ_1, H = (2π)^{-k/2}exp(-θ(ρ_1²+ρ_2²)/2+uℓ√(mS)ρ_1) does not depend on ζ. Let
r̂_1 = a/(sK), r̂_2 = τ/(sK), R_j = √S r̂_j, so R_1²+R_2² = S/K². For δ ∈ (0,1] consider the window
ρ_1 ∈ [R_1,R_1+δ√S], ρ_2 ∈ [R_2/(1+δ),R_2]. For ρ_1,ρ_2 > 0 the event {ρ_1b̂+ρ_2ζ > 0} is {b̂_i+(ρ_2/ρ_1)ζ_i > 0 for all i}. Since b̂_i ≥ 0, if it holds
for one value of ρ_2/ρ_1 it holds for all smaller positive values (clear if ζ_i ≤ 0; if ζ_i > 0 the condition always holds). On the
window ρ_2/ρ_1 ≤ R_2/R_1 = τ/a, so its probability is ≥ Π_A(a,τ). Also |y| ≤ √S(1/K+δ) there, and
uℓ√(mS)ρ_1 ≥ uℓ√(mS)·√S a/(sK) = Sℓa/K² by (1). Hence

  Π_{i∈A}L(θ,uℓr_i) ≥ Π_A(a,τ)·σ_k(2π)^{-k/2}·δ√S·(δR_2/(1+δ))(R_2/(1+δ))^{k-2}·exp(S[-θ(1/K+δ)²/2+ℓa/K²]).

By Stirling with y = (k-1)/2, Γ((k-1)/2) ≤ C(k/2)^{k/2}e^{-k/2}, so σ_k(2π)^{-k/2}S^{k/2} ≥ cπ^{k/2}(2e/k)^{k/2}(S/(2π))^{k/2} = c(e/α)^{k/2}. Since
√S·R_2^{k-1} = S^{k/2}r̂_2^{k-1}, we get
 Π_A ≤ Cδ^{-2}(1+δ)^k(α/e)^{k/2}r̂_2^{-(k-1)}exp(S[θ(1/K+δ)²/2-ℓa/K²])Π_{i∈A}L(θ,uℓr_i),
and α^{k/2}r̂_2^{-(k-1)} = α^{k/2}K^{k-1}(τ/s)^{-(k-1)} = K^{-1}β^{k/2}(τ/s)^{-(k-1)}. Choose δ with log(1+δ)+θ(2δ/K+δ²)/2 ≤ ε. ∎

## 4. The exponent and a product measure on supports

**Parameters.** p = (θ,ℓ,z,w) ∈ (0,∞)³ x R. For s ≥ 0, u ≥ 0 let X_p(u,s) = z e^{ws²}L(θ,uℓs)e^{-s²u²/2} and

  Λ_p(ν,u) = E_ν log(Φ(-ρu)+X_p(u,ρ)),   (3)

and for q = (ν,α,u,a,m), ν ∈ 𝒦, α ∈ [0,1], u,a,m ≥ 0, β = K²α (0 log 0 = 0):

  𝓔_p(q) = Λ_p(ν,u)-α log z-wm+(α/2)log(β/e)+θ/(2K²)-ℓa/K²+(1/(2K²))[a²-(1-a)²/(1+γ)]-G(α).   (4)

Since Φ(-s) ≥ ce^{-s²} and by the closed form of L, |log(Φ(-su)+X_p(u,s))| ≤ C(1+s²) uniformly for (p,u) in compact sets. So by (CP) and (Q3)
𝓔_p(q) is jointly continuous in (p,q).

For r with ν_S ∈ 𝒦 define a probability measure on the subsets of {1,…,S}: every i belongs to A independently with probability
π_i = X_p(u,r_i)/(Φ(-r_iu)+X_p(u,r_i)). Its weights are

  P_{p,u}(A) = z^{|A|}e^{w|r_A|²}Π_{i∈A}L(θ,uℓr_i)e^{-r_i²u²/2}·Π_{i∉A}Φ(-r_iu)·e^{-SΛ_p(ν_S,u)}.   (5)

**Lemma 3.** For p and ε > 0 there is C = C(p,ε) such that for all S, all r with ν_S ∈ 𝒦, all A with |A| = k ≥ 2 and r_A ≠ 0, and all a,τ > 0, with
m, u as in Section 3 and q = (ν_S,k/S,u,a,m),

  f_k(a,τ)Π_{i∉A}Φ(-r_iu)Π_A(a,τ) ≤ C(1+τ)τ^{-1}e^{S[𝓔_p(q)+2ε]}P_{p,u}(A).   (6)

*Proof.* By definition e^{Sg_α} = (τ/s)^kexp(-(S/(2K²))[(1-a)²/(1+γ)+τ²]). By (1), Sτ²/(2K²) = Smu²/2-Sa²/(2K²) and Smu² = Σ_{i∈A}r_i²u², so
 e^{Sg_α} = (τ/s)^kexp((S/(2K²))[a²-(1-a)²/(1+γ)])·Π_{i∈A}e^{-r_i²u²/2}.
Insert this in the second bound of (Q4) and multiply by Lemma 2. The powers are (1+τ)sτ^{-2}(τ/s)^k(τ/s)^{-(k-1)} = (1+τ)/τ. The remaining factors are
Π_{i∈A}L(θ,uℓr_i)e^{-r_i²u²/2}·Π_{i∉A}Φ(-r_iu) = z^{-k}e^{-wSm}e^{SΛ_p(ν_S,u)}P_{p,u}(A), by (5), and
exp(S[(α/2)log(β/e)+θ/(2K²)-ℓa/K²+(a²-(1-a)²/(1+γ))/(2K²)-G(α)+2ε]). The product is the right side of (6). ∎

(The quantity |r_A|² enters f_k only through a product over species. The coordinate m and the tilt w are needed only in Section 6, where
the sign of the determinant depends on |r_A|².)

**Lemma 4.** For each p and U there is D = D(p,U) such that P_{p,u}(A) ≤ e^{DS|u-u'|}P_{p,u'}(A) for all u,u' ∈ [0,U], all S, A and r with ν_S ∈ 𝒦.

*Proof.* Let ϱ_i = X_p(u,r_i)/Φ(-r_iu). Then ∂_u log π_i = (1-π_i)∂_u log ϱ_i and ∂_u log(1-π_i) = -π_i∂_u log ϱ_i, both at most |∂_u log ϱ_i| in modulus.
Now ∂_u log ϱ_i = ℓr_i v̄_i-r_i²u+r_iφ(r_iu)/Φ(-r_iu), where v̄_i is the mean of v under the weight e^{-θv²/2+uℓr_iv} on (0,∞). With λ = uℓr_i/√θ,
v̄_i = (λ+φ(λ)/Φ(λ))/√θ ≤ (λ+1)/√θ. With Mills' bound, |∂_u log ϱ_i| ≤ C(p,U)(1+r_i²). Sum over i: Σ(1+r_i²) ≤ (1+m̄)S. ∎

## 5. The exponent is negative except at one point

Let f_1(s) = E(g+s)_+ = sΦ(s)+φ(s), F(s) = E(g+s)_+² = (1+s²)Φ(s)+sφ(s) = Φ(s)+sf_1(s), s ≥ 0; F' = 2f_1. For ν ∈ 𝒦 put

  F_ν(u) = E_νF(ρu), P_ν(u) = E_νΦ(ρu), so F_ν-P_ν = uE_ν[ρf_1(ρu)] = uF_ν'(u)/2.   (7)

Differentiation under E_ν is allowed: F_ν'(u) = 2E_ν[ρf_1(ρu)], P_ν'(u) = E_ν[ρφ(ρu)], with integrands O(1+ρ²) locally uniformly in u.

**Lemma 5 (unique cavity point, all laws).** κ_ν(u) = √F_ν(u)/(F_ν(u)+γP_ν(u)) is strictly decreasing on [0,∞), κ_ν(0) = √2/(1+γ), κ_ν(∞) = 0. So there is
exactly one u_* = u_*(ν) > 0 with κ_ν(u_*) = K. The map ν ↦ u_*(ν) is continuous on 𝒦, and its range lies in a compact subset of (0,∞).

*Proof.* F_ν ≥ P_ν > 0 and |γ| < 1, so the denominator is positive. F(0) = Φ(0) = 1/2 gives κ_ν(0). Write F, P, F', P' for F_ν(u), … . Then
(log κ_ν)' = F'/(2F)-(F'+γP')/(F+γP) has the sign of F'(F+γP)-2F(F'+γP') = -[FF'+γ(2FP'-F'P)]. By (7) and as ν ≠ δ_0,
 FF'+(2FP'-F'P) = F'(F-P)+2FP' > 0,
 FF'-(2FP'-F'P) = F(F'-2P')+F'P > 0,
because F-P ≥ 0, P' > 0, F' > 0, and F'-2P' = 2E_ν[ρ(f_1-φ)(ρu)] = 2E_ν[ρ²uΦ(ρu)] ≥ 0. So |2FP'-F'P| < FF' and the bracket is positive.
For the limit, P ≤ F gives κ_ν ≤ 1/((1-|γ|)√F_ν), and F_ν(u) ≥ E_ν[ρ²u²Φ(ρu)] ≥ m_low u²/2. This also bounds u_* above, uniformly on 𝒦.
By (CP) (ν,u) ↦ κ_ν(u) is continuous. If ν_j → ν, each limit point u' of the bounded sequence u_*(ν_j) satisfies κ_ν(u') = K, so u' = u_*(ν).
So u_* is continuous and positive on the compact set 𝒦. ∎

**The star.** For ν ∈ 𝒦, with u_* = u_*(ν), put
 α_* = P_ν(u_*), β_* = K²α_*, z_* = K√F_ν(u_*), a_* = z_*-β_*/z_*, m_* = E_ν[ρ²Φ(ρu_*)], q_*(ν) = (ν,α_*,u_*,a_*,m_*).
All are continuous in ν by (CP).

**Lemma 6.** β_* < (1+γ)^{-2}, z_* = z(β_*), a_* = a_0(β_*) ∈ (0,1), α_* ≥ 1/2. The number b_0(ν) := a_*-γ_+K²m_*u_*²/z_* is positive. By continuity
max_𝒦β_* < (1+γ)^{-2} and b̄ := min_𝒦b_0 > 0.

*Proof.* κ_ν(u_*) = K reads K(F_ν+γP_ν) = √F_ν at u_*. So z_*²-z_*+γβ_* = K²F_ν-K²(F_ν+γP_ν)+γK²P_ν = 0, that is P_{β_*}(z_*) = 0. By (7) z_*² = K²F_ν > K²P_ν = β_*.
If √β_* ≥ 1/(1+γ) (> 1/2), then P_{β_*}(√β_*) = √β_*((1+γ)√β_*-1) ≥ 0 and P_{β_*}'(y) = 2y-1 > 0 for y ≥ √β_*, so P_{β_*} has no root in (√β_*,∞), a contradiction.
So β_* < (1+γ)^{-2}, and (Q3) gives z_* = z(β_*) and a_* = a_0(β_*) ∈ (0,1). α_* ≥ 1/2 as Φ ≥ 1/2 on [0,∞).
For γ ≤ 0, b_0 = a_* > 0. For γ > 0, a_*z_* = z_*²-β_* = K²(F_ν-P_ν) = K²u_*E_ν[ρf_1(ρu_*)] > K²u_*²E_ν[ρ²Φ(ρu_*)] = K²m_*u_*², because f_1(s) > sΦ(s)
and P(ρ>0) > 0. As 0 < γ < 1, b_0 > 0. ∎

**Lemma 7.** (i) Let q = (ν,α,u,a,m) with ν ∈ 𝒦, α ∈ [0,1], u,a,m ≥ 0. If q ≠ q_*(ν), there is p ∈ (0,∞)³ x R with 𝓔_p(q) < 0. If q = q_*(ν), then
𝓔_p(q) ≤ 0 for p = (z_*²,z_*,z_*,0).
(ii) There are C_0, c_0 > 0 with 𝓔_{(2,1,1,0)}(q) ≤ C_0+C_0u-c_0u² whenever ν ∈ 𝒦, 0 ≤ m ≤ E_νρ², 0 ≤ a ≤ K√m u, α ∈ [0,1], u ≥ 0.

*Proof.* (i) **α = 0.** Then β = 0, G(0) = 0, and for w = 0
 𝓔_p(q) = Λ_p(ν,u)+(1/(2K²))[θ-2ℓa+a²-(1-a)²/(1+γ)].
If a > 0 take θ = a², ℓ = a: the bracket is -(1-a)²/(1+γ) ≤ 0. If a = 0 take θ = ℓ² = 1/(2(1+γ)): the bracket is negative. In both cases let z → 0 with
θ,ℓ fixed. The logarithm in (3) decreases to log Φ(-ρu) and is bounded by C(1+ρ²) for z ≤ 1, so Λ_p → E_ν log Φ(-ρu) ≤ -log 2. So 𝓔_p(q) < 0 for z small.

**α > 0.** Let y be the positive root of y(y-a) = β. As a ≥ 0, y ≥ √β, and a = y-β/y. For p = (y²,y,yz',0), z' > 0, we have
L(y²,uys) = y^{-1}e^{u²s²/2}Φ(us), so X_p(u,s) = z'Φ(us). The other terms of (4) are -α log z' and
-α log y+(1/(2K²))[β log β-β+y²-2ya+a²-(1-a)²/(1+γ)]-G(α), where α log y = (β/(2K²))log y² and (y-a)² = β²/y². So

  𝓔_{(y²,y,yz',0)}(q) = J(z')+W/(2K²), J(z') = E_ν log(Φ(-ρu)+z'Φ(ρu))-α log z',   (8)
  W = -β log y²+β log β-β+β²/y²-(1-a)²/(1+γ)-2K²G(α).

J(1) = 0, and J'(1) = P_ν(u)-α (the z'-derivative of the logarithm is at most 2 for z' ≥ 1/2). So:

  (*) if W < 0, or if W ≤ 0 and α ≠ P_ν(u), then 𝓔 < 0 for z' = 1 or for some z' near 1.

*The function W.* For y ≥ √β and a(y) = y-β/y let ω(y) = -β log y²+β log β-β+β²/y²-(1-a(y))²/(1+γ). With a' = 1+β/y²,
 ω'(y) = -2β/y-2β²/y³+2(1-a)a'/(1+γ) = a'(-2β/y+2(1-a)/(1+γ)) = (2a'/((1+γ)y))[y(1-y+β/y)-β(1+γ)] = -(2a'/((1+γ)y))P_β(y).   (9)

*Case β < (1+γ)^{-2}.* By (9) and (Q3) ω is strictly increasing on [√β,z(β)] and strictly decreasing on [z(β),∞). At y = z = z(β), a = a_0, and
τ_0²/(a_0²+τ_0²) = (β/z)(z-β/z)/(a_0z) = β/z². So 2K²g_α(a_0,τ_0) = β log(β/z²)-(1-a_0)²/(1+γ)-β+β²/z² = ω(z). As G(α) ≥ g_α(a_0,τ_0),
W ≤ ω(y)-ω(z) ≤ 0, with W < 0 unless y = z(β). By (*) we are left with y = z(β), α = P_ν(u).
There consider p = (y²,y,y,0). The bracket in (3) equals Φ(-ρu)+Φ(ρu) = 1, and 𝓔_p(q) ≤ 0. For the θ-derivative,
∂_θX_p(u,s) = -(1/2)ye^{-s²u²/2}∫_0^∞(2π)^{-1/2}v²e^{-y²v²/2+uysv}dv = -(1/(2y²))F(us) (substitute v = t/y). The θ-derivative of the logarithm is minus half
a mean of v² times a factor in [0,1], so it is O(1+ρ²) for θ near y², and
 ∂_θ𝓔_p(q) = -F_ν(u)/(2y²)+1/(2K²).
If y² ≠ K²F_ν(u), a small change of θ gives 𝓔 < 0. If y² = K²F_ν(u), then y = y²+γβ = K²(F_ν(u)+γP_ν(u)) because P_β(y) = 0 and β = K²P_ν(u); with
y = K√F_ν(u) this is κ_ν(u) = K. So u = u_*, α = α_*, y = z_*, a = a_*. Then ∂_w𝓔_p(q) at w = 0 is E_ν[ρ²Φ(ρu_*)]-m = m_*-m (the w-derivative of the logarithm is
at most ρ² in modulus). If m ≠ m_*, a small change of w gives 𝓔 < 0. If m = m_*, then q = q_*(ν), and 𝓔_{(z_*²,z_*,z_*,0)}(q) ≤ 0 as claimed.

*Case β ≥ (1+γ)^{-2}.* As K² < 2/(1+γ)², α = β/K² > 1/2. By (Q3) -2K²G(α) ≤ 1/(1+γ), so W ≤ ω(y)+1/(1+γ). As √β ≥ 1/(1+γ) > 1/2, P_β(√β) ≥ 0 and P_β' > 0 on
[√β,∞), so by (9) ω is strictly decreasing on [√β,∞), and ω(√β) = -1/(1+γ) since a(√β) = 0. So W ≤ 0, with W < 0 unless y = √β, i.e. a = 0. By (*) we are
left with a = 0, α = P_ν(u). As P_ν(0) = 1/2 < α, u > 0. At p = (y²,y,y,0), 𝓔_p(q) ≤ 0, and
∂_ℓX_p(u,s) = ye^{-s²u²/2}us∫_0^∞(2π)^{-1/2}ve^{-y²v²/2+uysv}dv = (us/y)f_1(us), so ∂_ℓ𝓔_p(q) = (u/y)E_ν[ρf_1(ρu)]-a/K² = (u/y)E_ν[ρf_1(ρu)] > 0 (the ℓ-derivative of
the logarithm is at most uρ times a mean of v, so O(1+ρ²) locally uniformly in ℓ). A small decrease of ℓ gives 𝓔 < 0.

(ii) L(2,us) ≤ e^{u²s²/4} and Φ(-us) ≤ (1/2)e^{-u²s²/2}, so Φ(-us)+X_p(u,s) ≤ (3/2)e^{-u²s²/4} and Λ_p(ν,u) ≤ log(3/2)-u²E_νρ²/4. Next
 a²-(1-a)²/(1+γ) = (γa²+2a-1)/(1+γ) ≤ γ_+a²/(1+γ_+)+2a/(1+γ), and a² ≤ K²mu² ≤ K²u²E_νρ².
The remaining terms of (4), (α/2)log(β/e), θ/(2K²), -ℓa/K², -G(α), are bounded above. So
 𝓔 ≤ C+Cu-u²E_νρ²[1/4-γ_+/(2(1+γ_+))] = C+Cu-u²E_νρ²(1-γ_+)/(4(1+γ_+)), and E_νρ² ≥ m_low. ∎

## 6. A negative determinant is exponentially costly near the star

**Lemma 8.** There are r_0 > 0, c_3 > 0, C with f_k^-(a,τ) ≤ Ce^{-c_3S}f_k(a,τ) for all S, 2 ≤ k ≤ S, ν ∈ 𝒦, a ∈ R, τ > 0 with
|k/S-α_*(ν)| ≤ r_0, |a-a_*(ν)| ≤ r_0, τ² ≤ K²m_*(ν)u_*(ν)²+r_0.

*Proof.* As f_k^- ≤ f_k we may take S ≥ S0. By (Q2) f_k^-/f_k = Ψ_k^-/Ψ_k, and we study M̃ = [[a,vᵀ],[τe,M']], M' = I-KG_{k-1}.

*Constants.* Let r_0 ≤ 1/8 be so small that K²(max_𝒦α_*+2r_0) < (1+γ)^{-2}. Then a and τ range over bounded sets, τ² ≤ T² say, and for S large (k-1)/S lies in
[1/4,max_𝒦α_*+2r_0], so (Q5) and (Q6) apply to M' uniformly. Put β' = K²(k-1)/S; |β'-β_*| ≤ K²(r_0+1/S). As z is continuous and positive, for r_0
small and S large
 a-γτ²/z(β') ≥ a-γ_+τ²/z(β') ≥ a_*-r_0-γ_+(K²m_*u_*²+r_0)/z(β') ≥ b_0(ν)-b̄/4 ≥ 3b̄/4,   (10)
uniformly in ν, k, a, τ in the stated range.

*The sign.* If M' is invertible, det M̃ = B det M', B = a-τvᵀM'^{-1}e = a-γτ²eᵀM'^{-1}e-τK√(1-γ²)hᵀM'^{-1}e. By (Q5) e.l. s_min(M') ≥ κ and det M' > 0. By (Q6) e.l.
|γ|T²|eᵀM'^{-1}e-1/z(β')| ≤ b̄/8. Given M' with s_min(M') ≥ κ, hᵀM'^{-1}e is centred Gaussian with variance ≤ 1/(κ²S), so e.l. the last term of B is
≤ b̄/8 in modulus. With (10), e.l. B ≥ b̄/2 and det M̃ > 0.

*The inverse.* M̃^{-1} = [[B^{-1},-B^{-1}vᵀM'^{-1}],[-B^{-1}τM'^{-1}e, M'^{-1}+B^{-1}τM'^{-1}evᵀM'^{-1}]]. E.l. |h| ≤ 2, so |v| is bounded, and there is a constant Λ_0 with
‖M̃^{-1}‖ ≤ Λ_0 e.l. Let 𝓑 = {det M̃ > 0, ‖M̃^{-1}‖ ≤ Λ_0}. Everything is uniform in the stated range, so P(𝓑^c) ≤ Ce^{-4c_3S} for some c_3 > 0.

*The size.* For δ > 0 let Q_δ = (1/2)log det(M̃M̃ᵀ+δ²I) = (1/2)Σ_{i≤k}log(s_i²+δ²), s_i the singular values of M̃. Its gradient in M̃ has Hilbert-Schmidt norm
(Σ_is_i²/(s_i²+δ²)²)^{1/2} ≤ √k/(2δ). By (Q1) M̃ is an affine function of the standard Gaussian vector (√SΓ,√Sh), where G_{k-1} = pΓ+qΓᵀ, with Lipschitz constant ≤ √2K/√S. So
Q_δ is K/δ-Lipschitz in this vector. Concentration gives E e^{2Q_δ} ≤ C_δe^{2EQ_δ} and P(Q_δ < EQ_δ-C_δ) ≤ 1/4. Since |det M̃| ≤ e^{Q_δ}, Cauchy-Schwarz gives
 Ψ_k^- ≤ (E e^{2Q_δ})^{1/2}P(𝓑^c)^{1/2} ≤ C_δe^{EQ_δ-2c_3S}.
On 𝓑, s_i ≥ 1/Λ_0, so e^{Q_δ} = |det M̃|Π_i(1+δ²/s_i²)^{1/2} ≤ |det M̃|e^{Sδ²Λ_0²/2}. For S large P(𝓑) ≥ 3/4, so with probability ≥ 1/2 both 𝓑 and Q_δ ≥ EQ_δ-C_δ hold, and
Ψ_k ≥ (1/2)exp(EQ_δ-C_δ-Sδ²Λ_0²/2). With δ²Λ_0² = 2c_3 we get Ψ_k^- ≤ Ce^{-c_3S}Ψ_k. ∎

## 7. E N_- is exponentially small

By Section 3, E N_- = Σ_Aπ_A^- over A with |A| ≥ 2, r_A ≠ 0, with π_A^- from (2).

**Choice of constants.** Take r_0, c_3 from Lemma 8. By Lemma 7(ii) there is U ≥ 1 with 𝓔_{(2,1,1,0)}(q) ≤ -3-c_0u²/2 for u ≥ U and q as there. Let

  𝒬 = 𝒦 x [0,1] x [0,U] x [0,K√m̄U] x [0,m̄], a compact metrizable space.

To each q̄ = (ν̄,ᾱ,ū,ā,m̄') ∈ 𝒬 we attach a parameter p, an open neighbourhood Q of q̄ in 𝒬, and a type.
- *Type I: q̄ ≠ q_*(ν̄).* By Lemma 7(i) and continuity there are p, η > 0, Q with 𝓔_p ≤ -η on Q. Shrink Q so that D(p,U)|u-ū| ≤ η/4 on Q (Lemma 4).
- *Type II: q̄ = q_*(ν̄).* Take p = (z_*²,z_*,z_*,0) at ν̄, and Q such that on Q: 𝓔_p ≤ c_3/8, D(p,U)|u-ū| ≤ c_3/8, and
 |α-α_*(ν)| ≤ r_0, |a-a_*(ν)| ≤ r_0, K²mu² ≤ K²m_*(ν)u_*(ν)²+r_0. This is possible since the star is continuous in ν.
Finitely many (Q_j,p_j,u_j), j ≤ n, cover 𝒬, where u_j is the u-coordinate of the centre. They depend on (γ,K,𝒦) only. Let η_0 be the smallest η of type I
(η_0 = 1 if there is none) and ε = min(η_0,c_3,1)/8. In (6) with this ε and p ∈ {p_1,…,p_n,(2,1,1,0)} one constant C serves. Let C_1 = 1+1/(2K²(1+γ)), τ_m = e^{-(C_1+2)S}.

**(o) τ ≤ τ_m.** Use f_k^- ≤ f_k, and bound the probabilities in (2) by 1. By the first bound of (Q4) with ε = 1, g_{α'} ≤ -(1-a)²/(2K²(1+γ)) and
-G ≤ 1/(2K²(1+γ)), f_k ≤ Ce^{C_1S}(1+τ)s^{-1}e^{-(1-a)²/(2K²(1+γ))}. For 0 < τ ≤ 1, ∫_R(a²+τ²)^{-1/2}e^{-(1-a)²/(2K²(1+γ))}da ≤ C(1+log(1/τ)). Integrating over τ ≤ τ_m and
summing over at most 2^S sets A: the contribution is ≤ C2^Se^{C_1S}τ_m(2+log(1/τ_m)) ≤ CS2^Se^{-2S} ≤ Ce^{-S}.

**(i) τ > τ_m, u ≥ U.** Here q = (ν_S,k/S,u,a,m) satisfies the conditions of Lemma 7(ii) by (1). By (6) with p = (2,1,1,0), P_{p,u}(A) ≤ 1 and 2ε ≤ 1, the integrand
of (2) is ≤ C(1+τ)τ^{-1}e^{-2S-Sc_0u²/2}. By (1) u² ≥ s²/(K²m̄) = (a²+τ²)/(K²m̄). So the integral is
≤ Ce^{-2S}∫∫_{a>0,τ>τ_m}(1+τ)τ^{-1}e^{-c_0(a²+τ²)/(2K²m̄)}da dτ ≤ CSe^{-2S}, and the sum over at most 2^S sets is ≤ Ce^{-S}.

**(ii) τ > τ_m, u ≤ U.** Then 0 < a,τ ≤ s ≤ K√m̄U and q = q(A,a,τ) = (ν_S,k/S,u,a,m) ∈ 𝒬. Fix (a,τ) and j, and let 𝒜_j(a,τ) be the family of A with q(A,a,τ) ∈ Q_j.
The value u = s/(K√m) depends on A, but by Lemma 4, P_{p_j,u}(A) ≤ e^{D(p_j,U)S|u-u_j|}P_{p_j,u_j}(A), and Σ_AP_{p_j,u_j}(A) = 1.
- *Type I.* By f_k^- ≤ f_k and (6), the sum over A ∈ 𝒜_j(a,τ) of the integrands of (2) is
 ≤ C(1+τ)τ^{-1}e^{S(-η+2ε+η/4)}Σ_AP_{p_j,u_j}(A) ≤ C(1+τ)τ^{-1}e^{-ηS/2}, as 2ε ≤ η/4.
- *Type II.* As τ² ≤ s² = K²mu² ≤ K²m_*(ν_S)u_*(ν_S)²+r_0, Lemma 8 applies with ν = ν_S. With (6) the sum over A ∈ 𝒜_j(a,τ) is
 ≤ C(1+τ)τ^{-1}e^{S(-c_3+c_3/8+2ε+c_3/8)} ≤ C(1+τ)τ^{-1}e^{-c_3S/2}, as 2ε ≤ c_3/4.
Each A lies in some 𝒜_j(a,τ). Sum over j ≤ n and integrate over 0 < a ≤ K√m̄U, τ_m < τ ≤ K√m̄U: the factor is ≤ C(1+log(1/τ_m)) ≤ CS. The contribution
is ≤ CSe^{-min(η_0,c_3)S/2}.

So E N_- ≤ Ce^{-cS}. With Lemma 1 and (Q7), P(N_r ≠ 1) ≤ P(𝓗)+E N_- ≤ Ce^{-cS}. ∎

## 8. Consequences and scope

- **Many rate vectors at once.** If ℛ is a set of at most e^{cS/2} vectors r with ν_S ∈ 𝒦, chosen independently of G, then with probability
 ≥ 1-Ce^{-cS/2} the equation has exactly one solution for every r ∈ ℛ (union bound). The same estimate holds for random r independent of G with ν_S ∈ 𝒦 (condition on r).
- **Convergent rates.** If ν_S → ν ≠ δ_0 with second moments, take 𝒦 = {ν}∪{ν_S : ν_S ≠ δ_0}. For r = 0 the solution x = 0
 always exists, and it is the only one off 𝓗, so (Q7) covers these sizes.
- No condition on the laws beyond compactness and δ_0 ∉ 𝒦 is needed. Zero rates and unbounded rates are allowed. The range K < √2/(1+γ) does not depend on ν.
- r = 1 is 𝒦 = {δ_1}. For γ = 0 the condition κ_ν(u_*) = K is F_ν(u_*) = 1/K².
- r ≥ 0 is used in Lemma 1 (degree of x-r_+ at a point with r ≥ 0), in (2) (a > 0), in Lemma 2 (monotonicity in ρ_2/ρ_1) and in Lemmas 4 to 7. Rates of both signs,
 K ≥ √2/(1+γ), |γ| = 1, other entry laws, and rates chosen depending on G are not covered.
