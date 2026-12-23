# No uninvadable equilibrium above the limit, for unequal growth rates

**Setting.** γ ∈ (-1,1), q = 1+γ, K > √2/q. G is the S x S centred Gaussian matrix with Var G_ij = 1/S, Cov(G_ij,G_ji) = γ/S for i ≠ j,
Var G_ii = q/S, all other pairs independent. 𝒦 is a set of laws on [0,∞) that is compact for weak convergence with second moments and does
not contain δ_0. For r ∈ [0,∞)^S let ν_S = S^{-1}Σδ_{r_i}.

**Theorem.** There are C < ∞, c > 0 depending only on (γ,K,𝒦) such that for all S ≥ 1 and all deterministic r ∈ [0,∞)^S with ν_S ∈ 𝒦,
with probability at least 1-Ce^{-cS} the equation x = (r+KGx)_+ has no solution x ∈ [0,∞)^S. On this event no solution of
ẋ_i = x_i(r_i-x_i+K(Gx)_i) with x(0) ∈ (0,∞)^S converges.

Below the limit there is exactly one solution, with probability at least 1-Ce^{-cS}, for the same rates (uniqueness-general.md). So √2/(1+γ) is a
sharp threshold, and it does not depend on the law of the rates.

**Corollary 1 (weak mean interaction and other small perturbations).** There are δ_0, C, c > 0 depending on (γ,K,𝒦) such that the theorem holds with G+D in place
of G, uniformly in all deterministic D with Σ_ijD_ij² ≤ δ_0. In particular it holds if all entries of KG, including the
diagonal, have the mean -m/S with a fixed real m, |m| ≤ K√δ_0 (D_ij = -m/(KS), ΣD_ij² = m²/K²).

**Notation.** As in [uniqueness-general.md](uniqueness-general.md), which is cited as [U]: φ, Φ; ρ has law ν; α = k/S, β = K²α; M_A = I-KG_AA; r_A;
L(θ,λ) = ∫_0^∞(2π)^{-1/2}e^{-θv²/2+λv}dv; f_1(s) = sΦ(s)+φ(s), P_ν(u) = E_νΦ(ρu); g_α, G(α); P_β(y) = y²-y+γβ. 0 < m_low ≤ E_νρ² ≤ m̄ on 𝒦; also E_νρ ≥ ρ_low > 0 on 𝒦 (continuity and δ_0 ∉ 𝒦).
C, c > 0 depend on (γ,K,𝒦) and on named parameters.

**What is used from [U].** That document assumes K < √2/(1+γ). The following parts of it do not use this assumption, and hold for every K > 0: (Q2) the density f_k(a,τ) of
a = ⟨x,b⟩/|x|², τ, for x = M^{-1}b; (Q3) the properties of G(α); (Q4) the density bound (these three are proved in Sections 1 and 2 of [uniqueness-correlated.md](uniqueness-correlated.md)); the continuity principle (CP);
Lemmas 2, 3 and 7(ii); parts (o) and (i) of Section 7. Not used: (Q5), (Q6), (Q7) and Lemmas 1, 5, 6, 7(i), 8.

## 1. A shift in the direction r rᵀ

For c ∈ R let 𝒜_c be the set of matrices G for which there are x ∈ [0,∞)^S, x ≠ 0, and t ∈ R with

  x = (tr+KGx)_+, t ≥ c⟨r,x⟩/S.   (1)

A solution of x = (r+KGx)_+ is not 0, since r ≥ 0, r ≠ 0. So it gives G ∈ 𝒜_0 (t = 1).
Let h > 0 and G' = G+(h/S)rrᵀ. As KGx = KG'x-(Kh/S)⟨r,x⟩r, (x,t) satisfies (1) for G and c if and only if (x,t-Kh⟨r,x⟩/S) satisfies (1) for G' and c-Kh.
So 1{G ∈ 𝒜_{Kh}} = 1{G' ∈ 𝒜_0}. Let P_h be the law of G'. For symmetric V the Cameron-Martin norm of V is (S/q)^{1/2}|V|_HS: Cov(G_ij,⟨V,G⟩) = (V_ij+γV_ji)/S = (q/S)V_ij,
also for i = j. So ∫(dP_0/dP_h)²dP_h = exp((S/q)(h/S)²|r|⁴) ≤ exp(h²m̄²S/q), and by Cauchy-Schwarz

  P(𝒜_0) ≤ P_h(𝒜_0)^{1/2}e^{h²m̄²S/(2q)} = P(𝒜_{Kh})^{1/2}e^{h²m̄²S/(2q)}.   (2)

**Proposition 1.** There are h_0, c_6 > 0 depending on (γ,K,𝒦), and C_h, with P(𝒜_{Kh}) ≤ C_he^{-c_6hS} for 0 < h ≤ h_0.

With h = min(h_0, c_6q/(2m̄²)), (2) gives P(𝒜_0) ≤ C exp(-S(c_6h/2-h²m̄²/(2q))) ≤ C exp(-c_6hS/4). This is the first claim of the Theorem.
*Second claim.* If x(t) → x^∞, x(0) ∈ (0,∞)^S, then x^∞ is a rest point: x_i^∞ = 0 or r_i-x_i^∞+K(Gx^∞)_i = 0. If x_i^∞ = 0 and r_i+K(Gx^∞)_i > 0, then x_i(t) > 0
increases for large t, a contradiction. So x^∞ = (r+KGx^∞)_+, which has no solution. ∎
*Corollary 1.* On matrices with independent pairs the Cameron-Martin norm is at most (S/(1-|γ|))^{1/2}|D|_HS. So P(G+D ∈ 𝒜_0) ≤ P(G ∈ 𝒜_0)^{1/2}e^{Sδ_0/(2(1-|γ|))}
(Cauchy-Schwarz with ∫(dP_D/dP_0)²dP_0 = e^{‖D‖²}). ∎

## 2. Reduction to one support

Let G ∈ 𝒜_{Kh}, with x, t, and let A be the support of x, k = |A|. Then M_Ax_A = tr_A, and a.s. det M_A ≠ 0 for all A ≠ ∅. So tr_A ≠ 0, ⟨r,x⟩ = ⟨r_A,x_A⟩ > 0, and
t ≥ Kh⟨r,x⟩/S > 0. Dividing x by t we may take t = 1:

  x_A = M_A^{-1}r_A > 0, r_i+K(Gx)_i ≤ 0 (i ∉ A), ⟨r,x⟩ ≤ S/(Kh).   (3)

*k = 1.* Given G_AA the events for i ∉ A are independent of probability ≤ 1/2 each. So these A contribute at most S2^{1-S}.
*k ≥ 2.* Put m = |r_A|²/S ∈ (0,m̄], u = √S/(K|x|), a = ⟨x,r_A⟩/|x|² > 0, s = √(a²+τ²) = |r_A|/|x| = K√m u, and b = a/u ∈ (0,K√m]. As ⟨r,x⟩ = a|x|² = aS/(K²u²), the last
condition in (3) reads ha ≤ Ku², that is

  hb ≤ Ku.   (4)

As in Section 3 of [U], the probability that A satisfies (3) is at most
  π_A = ∫∫_{a>0,τ>0, (4)} f_k(a,τ)Π_{i∉A}Φ(-r_iu)Π_A(a,τ) da dτ, Π_A(a,τ) = P_ζ(a b̂+τζ > 0 entrywise), b̂ = r_A/|r_A|,   (5)
ζ uniform on the unit sphere of b̂^⊥.

**Lemma 1.** For θ_0, λ_0, ε > 0 there is C such that for θ ∈ [1/θ_0,θ_0], |λ| ≤ λ_0, all A with 2 ≤ k and r_A ≠ 0, a, τ > 0:
  Π_A(a,τ) ≤ C(τ/s)^{-(k-1)}(β/e)^{k/2}exp(S[θ/(2K²)-λb/K²+ε])Π_{i∈A}L(θ,λr_i).
*Proof.* This is Lemma 2 of [U] with λ in place of uℓ. In its proof H(y) = Π_{i∈A}(2π)^{-1/2}e^{-θy_i²/2+λr_iy_i} has on the window ρ_1 ∈ [R_1,R_1+δ√S], R_1 = √S a/(sK), the linear term
λ√(mS)ρ_1 ≥ λ√(mS)R_1-λ_0√m̄ δS, and √(mS)R_1 = S√m a/(sK) = Sb/K² by s = K√m u. The additional error is absorbed by the choice of δ. The rest is unchanged, and all
constants are uniform in θ ∈ [1/θ_0,θ_0]. ∎

**The exponent.** For p = (θ,λ,z) ∈ (0,∞) x R x (0,∞), X_p(u,s) = zL(θ,λs)e^{-s²u²/2} and 𝔮 = (ν,α,u,b), ν ∈ 𝒦, α ∈ [0,1], u,b ≥ 0, a = bu, let
  𝓔_p(𝔮) = E_ν log(Φ(-ρu)+X_p(u,ρ))-α log z+(α/2)log(β/e)+θ/(2K²)-λb/K²+(1/(2K²))[a²-(1-a)²/q]-G(α).   (6)
It is jointly continuous in (p,𝔮) by (CP). Let P_{p,u} be the law of the random set that contains i independently with probability X_p(u,r_i)/(Φ(-r_iu)+X_p(u,r_i)).

**Lemma 2.** For p in a compact set, ε > 0, there is C with: for k ≥ 2, r_A ≠ 0, a,τ > 0, 𝔮 = (ν_S,k/S,u,b),
  f_k(a,τ)Π_{i∉A}Φ(-r_iu)Π_A(a,τ) ≤ C(1+τ)τ^{-1}e^{S[𝓔_p(𝔮)+2ε]}P_{p,u}(A).
For u,u' ∈ [0,U]: P_{p,u}(A) ≤ e^{DS|u-u'|}P_{p,u'}(A), D = D(U).
*Proof.* The first part is the proof of Lemma 3 of [U] with w = 0 and Lemma 1 above. Second part: with λ fixed, ϱ_i = X_p(u,r_i)/Φ(-r_iu) has |∂_u log ϱ_i| = |-r_i²u+r_iφ(r_iu)/Φ(-r_iu)| ≤ C(U)(1+r_i²),
and ∂_u log P_{p,u}(A) is at most Σ_i|∂_u log ϱ_i| ≤ C(1+m̄)S in modulus. ∎

## 3. The exponent is negative except at one point

Let β_0 = K²/2, so √β_0 > 1/q > 1/2, and b_ν = K²φ(0)E_νρ/√β_0 = √2Kφ(0)E_νρ. b_ν is continuous in ν and ≥ b_low := √2Kφ(0)ρ_low > 0.

**Lemma 3.** (i) If 𝔮 ≠ (ν,1/2,0,b_ν), there is p with 𝓔_p(𝔮) < 0.
(ii) There are c_4 > 0 and a neighbourhood of {(ν,1/2,0,b_ν): ν ∈ 𝒦} on which some p = p(𝔮), with values in a compact set, satisfies 𝓔_p(𝔮) ≤ -c_4bu.

*Proof.* (i) *α = 0.* β = 0, G(0) = 0. With λ = ℓu the terms without the logarithm are (1/(2K²))[θ-2ℓa+a²-(1-a)²/q]. If a > 0 take θ = a², ℓ = a, which gives -(1-a)²/(2K²q) ≤ 0. If a = 0
take θ = 1/(2q), λ = 0 if u = 0 or b = 0 (a = 0 means one of them); if u = 0, λb = 0. This is negative. Let z → 0: the logarithm tends to E_ν log Φ(-ρu) ≤ -log 2.

*α > 0.* Let y ≥ √β be the root of a = y-β/y, and p = (y²,yu,yz'). As in (8) of [U], 𝓔_p(𝔮) = J(z')+W/(2K²), J(z') = E_ν log(Φ(-ρu)+z'Φ(ρu))-α log z', J(1) = 0, J'(1) = P_ν(u)-α, and
W = ω(y)-2K²G(α), ω(y) = -β log y²+β log β-β+β²/y²-(1-a)²/q, ω'(y) = -(2(1+β/y²)/(qy))P_β(y).
  (*) If W < 0, or W ≤ 0 and α ≠ P_ν(u), some z' near 1 gives 𝓔 < 0.

*β < q^{-2}.* As in [U], W ≤ 0. And α ≠ P_ν(u), because P_ν(u) ≥ 1/2, while α = β/K² < 1/(K²q²) < 1/2. So (*) applies.

*β ≥ q^{-2}.* By (Q3) -2K²G(α) ≤ 1/q. √β ≥ 1/q > 1/2, so P_β(√β) = √β(q√β-1) ≥ 0, P_β' > 0 on [√β,∞), and ω decreases strictly on [√β,∞) from ω(√β) = -1/q. So W ≤ 0, with equality only if y = √β, i.e. a = 0.
By (*) let a = 0, α = P_ν(u). 
 If u > 0, then b = 0. Take p = (y²,ℓu,y), y = √β. At ℓ = y, 𝓔_p ≤ 0 by (8) of [U], and ∂_ℓ𝓔_p = (u/y)E_ν[ρf_1(ρu)] > 0, as computed there. A small decrease of ℓ gives 𝓔 < 0.
 If u = 0, then α = 1/2, β = β_0. Take p = (β,λ,√β). At λ = 0, Φ(0)+X_p(0,ρ) = 1/2+√β L(β,0) = 1, so 𝓔_p(𝔮) = W/(2K²) = 0, and as ∂_λL(β,λρ) = ρ∫_0^∞(2π)^{-1/2}ve^{-βv²/2}dv = ρφ(0)/β at λ = 0, ∂_λ𝓔_p = φ(0)E_νρ/√β_0-b/K² = (b_ν-b)/K². If b ≠ b_ν, a small λ of the right sign gives 𝓔 < 0.

(ii) Take p = (y²,yu,y), so 𝓔_p(𝔮) = W/(2K²) ≤ (ω(y)+1/q)/(2K²) for β ≥ q^{-2}. Since dω/da = -2P_β(y)/(qy) and P_β(y) ≥ P_β(√β) = √β(q√β-1), which is bounded below by a positive constant for β near β_0, and y is bounded for
a ≤ 1 (take the neighbourhood open, with b bounded and a ≤ 1), ω(y)+1/q ≤ -ca = -cbu. ∎

## 4. Proof of Proposition 1

By Lemma 7(ii) of [U] with p = (2,1,1,0) there (λ = u here) there is U ≥ 1 with 𝓔 ≤ -3-c_0u²/2 for u ≥ U, whenever 0 ≤ b ≤ K√m, m ≤ E_νρ². Let 𝒬 = 𝒦 x [0,1] x [0,U] x [0,K√m̄] (compact), and 𝒬_h its closed subset hb ≤ Ku.

**Lemma 4.** There are c_5, h_0 > 0 with inf_p𝓔_p(𝔮) ≤ -c_5h for all 𝔮 ∈ 𝒬_h, 0 < h ≤ h_0.
*Proof.* Let V be the intersection of the neighbourhood of Lemma 3(ii) with {b > b_low/2}. It is an open set that contains all points (ν,1/2,0,b_ν). For 𝔮 ∈ V∩𝒬_h, u ≥ hb/K, so 𝓔_{p(𝔮)}(𝔮) ≤ -c_4b²h/K ≤ -c_4b_low²h/(4K). On the compact set 𝒬\V, by Lemma 3(i) and continuity of
𝓔_p, inf_p𝓔_p ≤ -η_0 for some η_0 > 0. Take h_0 small. ∎

Fix h ≤ h_0. By compactness of 𝒬_h there are finitely many open sets Q_j covering 𝒬_h, parameters p_j, and u_j with (choose p_j such that 𝓔_{p_j} < -3c_5h/4 at the centre of Q_j) 𝓔_{p_j} ≤ -c_5h/2 and D|u-u_j| ≤ c_5h/16 on Q_j. Let ε = c_5h/32 (≤ 1/2). The number of sets and the constants depend on h.
Split (5) as in Section 7 of [U], with τ_m = e^{-C'S}:
- τ ≤ τ_m: sum over A at most Ce^{-S} (part (o) of [U], which uses (Q4) only).
- τ > τ_m, u ≥ U: at most Ce^{-S} (part (i) of [U], with Lemmas 2 and 3 of [U] for ℓ = 1, which hold for every K > 0).
- τ > τ_m, u ≤ U: then a, τ ≤ K√m̄U, and by (4) 𝔮 ∈ 𝒬_h. For fixed (a,τ) and j the sum over the sets A with 𝔮 ∈ Q_j of the integrand is, by Lemma 2 and Σ_AP_{p_j,u_j}(A) = 1, at most
 C_h(1+τ)τ^{-1}exp(S[-c_5h/2+c_5h/16+c_5h/16]) ≤ C_h(1+τ)τ^{-1}e^{-c_5hS/4}. Integration over a and τ gives a factor ≤ CS.
Together P(𝒜_{Kh}) ≤ S2^{1-S}+Ce^{-S}+C_hSe^{-c_5hS/4} ≤ C_he^{-c_6hS} with c_6 = c_5/8 and h_0 small. ∎

## 5. Remarks

- For r = 1 this is a second proof of the sharp threshold at equal rates (explosion.md, Theorem 1 for γ < 1). It needs no computer-assisted inequality and no limit law of singular values. It also gives μ, C, c > 0 such that with probability ≥ 1-Ce^{-cS} every
 Nash point of KG-I has value ≥ μ/S: a Nash point y with value λ solves y = (-λ1+KGy)_+ with ⟨1,y⟩ = 1, so λ ≤ μ/S gives G ∈ 𝒜_{-μ}, and as in (2), with the shift 2h and μ = Kh, P(𝒜_{-Kh}) ≤ P(𝒜_{Kh})^{1/2}e^{2h²S/q}, which is exponentially small for h < c_6q/4.
- r must not depend on G. For each G with a vector x > 0 such that x-KGx ≥ 0, the rates r = x-KGx have the equilibrium x.
- K = √2/(1+γ) and |γ| = 1 are not covered, nor rates of both signs.
