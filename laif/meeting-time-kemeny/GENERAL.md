# All chains: a constant below 3/2

*29 December 2026*

The notation is that of [README.md](README.md); V is the set of states. For every finite irreducible reversible chain and all states x and y it was proved in [1, Proposition 4.4] that m(x,y) ≤ (3/2)·K.

**Theorem 5.** m(x,y) ≤ (3/2 - 1/180000)·K for every finite irreducible reversible chain and all x and y. More precisely, let s ∈ [0,1] be defined by M = ½(1-s²)K. Then

&emsp;m(x,y) ≤ (1 - s² + 4s)·K and m(x,y) ≤ (3/2 - s³/351)·K.

The first bound is at most (3/2 - 1/64)K for s ≤ 1/8, and the second is at most (3/2 - 1/179712)K for s ≥ 1/8, which gives the first statement. The number s is defined because M ≤ K/2 [1, Proposition 4.1]. The gain over 3/2 is tiny. It shows that 3/2 is not the best constant.

## 1. Notation

We scale time so that K = 1. Let 0 < λ_1 ≤ ... ≤ λ_(n-1) be the nonzero eigenvalues of -Q and t_k = Σ_(j≤k) 1/λ_j, so t_(n-1) = 1. All quantities below depend continuously on Q, so we may assume that the eigenvalues are different. Let φ be the eigenfunction for λ_1. For a function a on V let π(a) = Σπ_za(z) and ν(a) = Σν_za(z). With the scalar product <.,.> of L²(π×π) let

&emsp;D(a,b) = -Σ_xπ_xa(x)Qb(x), D_2(f,h) = -<f,(Q_1+Q_2)h>, G(x,y) = ∫_0^∞(p_t(x,y)-1)dt, w(x,y) = m(x,y) + ½G(x,y).

The following facts are in the proof of [1, Proposition 4.3], where M = ½(1-s²) is used in the second one:

&emsp;D_2(f,w) = Σ_z(π_z-ν_z)f(z,z) for all f, D_2(w,w) = ½ - M = s²/2. (1)

So Σ_z(π_z-ν_z)f(z,z) ≤ (s/√2)·D_2(f,f)^(1/2) for all f. (2)

Also D(a∧c,a∧c) ≤ D(a,a∧c) for a∧c = min(a,c), and likewise for D_2. (3)

**Levels.** Let μ_k = μ_k^x be the laws of [1, proof of Proposition 4.4]: μ_(n-1) = δ_x, μ_0 = π and μ_kQ = λ_k(μ_(k-1)-μ_k). Let μ'_k = μ_k^y, h_k = Σ_uμ_k(u)F(u), and h'_k the same for μ'_k. The function γ_k = Σ_uμ_k(u)G(u,.) satisfies h_k = M - ν(γ_k) and γ_k = Σ_(j≤k)(ρ_j-1)/λ_j with ρ_j(z) = μ_j(z)/π_z.

**Lemma 1.** h_k ≤ M + s√t_k.

*Proof.* Let f(u,v) = min(γ_k(u),γ_k(v)). As π(γ_k) = 0, (1) gives h_k - M = D_2(f,w). By [1, (7)] D_2(f,f) ≤ Σπ_uπ_v|γ_k(u)-γ_k(v)|. Since Σπ_uπ_v|ρ_j(u)-ρ_j(v)| ≤ 2, this is at most 2t_k. Now use (2). ∎

For k = n-1 this is F(x) ≤ M + s. By Theorem 4 m(x,y) ≤ 2F(x) + 2F(y) - 2M ≤ 2M + 4s = 1 - s² + 4s, the first bound of Theorem 5.

## 2. The gain at each level

Let a_(k,l) = Σμ_k(u)μ'_l(v)m(u,v). As (Q_1+Q_2)m(u,v) = -1 + 1{u=v}ν_u/π_u²,

&emsp;λ_k(a_(k-1,l)-a_(k,l)) + λ_l(a_(k,l-1)-a_(k,l)) = -1 + Σ_zν_zρ_k(z)ρ'_l(z) ≥ -1. (4)

Let two independent level processes run down from n-1 to 0, where level k is left at rate λ_k. Let T_1 and T_2 be the times at which they reach 0, and let R ≥ 1 be the level of the other process at the time T_1∧T_2. Given R, the other process needs a further time of mean t_R, so E|T_1-T_2| = E t_R and E(T_1∧T_2) = 1 - ½E t_R. By (4), m(x,y) = a_(n-1,n-1) is at most the mean of T_1∧T_2 plus the mean of the value h_R or h'_R at that time.

Moreover R = 1 holds exactly if both processes are at level 1 at some time. There (4) is an equation: with ρ = ρ_1 and ρ' = ρ'_1

&emsp;a_(1,1) = ½t_1 + ½(h_1+h'_1) - ½t_1·ν(ρρ').

Let gain_R be 1/2 + ½t_R minus the mean of h_R or h'_R given R, so that m(x,y) ≤ 3/2 - E gain_R. By Lemma 1, for every value of R,

&emsp;gain_R ≥ ½ + ½t_R - M - s√t_R = ½(s-√t_R)² ≥ 0, (5)

and for R = 1 we may take gain_1 = g_1 := ½(1+t_1) - ½(h_1+h'_1) + ½t_1·ν(ρρ'). Let ζ = s/√t_1, U = 1 - ν(ρ) and U' = 1 - ν(ρ'). Since γ_1 = t_1(ρ-1), we have h_1 = M + t_1U and

&emsp;g_1 = ½t_1[ζ² + 1 - U - U' + ν(ρρ')].

**Proposition 2.** Let c be a real number with ρ = 1 + cφ ≥ 0, and U = 1 - ν(ρ). Then Γ := ζ² + 1 - 2U + ν(ρ²) ≥ 1/27.

**Corollary.** g_1 ≥ t_1/54.

*Proof.* We have ρ - 1 = cφ and ρ' - 1 = c'φ, and we may assume |c'| ≤ |c|. Put r = |c'/c|, or r = 0 if c = 0. By Lemma 1 U and U' are at most ζ. If c and c' have opposite signs, or if c' = 0, then one of U and U' is ≤ 0, and g_1 ≥ ½t_1(ζ²+1-ζ) ≥ (3/8)t_1. If they have the same sign, then U' = rU and ρ' = 1 - r + rρ, so ν(ρρ') ≥ rν(ρ²). If U ≤ 0, then g_1 ≥ ½t_1. Otherwise the lower bound ½t_1[ζ² + 1 - (1+r)U + rν(ρ²)] is linear in r. It is at least (3/8)t_1 for r = 0, and it is ½t_1Γ for r = 1. ∎

## 3. Proof of Proposition 2

If U ≤ 0, then Γ ≥ 1. Let U > 0. By continuity we may make |c| a little smaller and assume ρ > 0. Let μ = ρπ, a probability vector with μQ = λ_1(π-μ), and define α ∈ [0,1) by

&emsp;1 - α = Σμ_uμ_v·min(ρ_u,ρ_v)/max(ρ_u,ρ_v).

**(i)** U ≤ ζ√(1-α/2).

Let f(u,v) = min(ρ_u,ρ_v). By (3) and symmetry D_2(f,f) ≤ 2Σ_vπ_vD(ρ,ρ∧ρ_v) = λ_1Σπ_uπ_v(ρ_u+ρ_v-2)f(u,v). As (a+b)min(a,b) = ab + min(a,b)², the right side is λ_1(1 + <f,f> - 2<f,1>), and <f,f> = 1 - α. So D_2(f,f) ≤ 2λ_1(1-α/2). By (2) U = π(ρ) - ν(ρ) ≤ (s/√2)D_2(f,f)^(1/2), and s√λ_1 = ζ.

**(ii)** There is a value L of ρ with Σ_uμ_u·min(ρ_u/L, L/ρ_u) ≥ 1 - α, because 1 - α is the mean of such sums over L = ρ_v, where v has law μ.

**(iii)** We kill the walk X at rate λ_1/ρ(X), at the time σ_X. As μ(Q-λ_1/ρ) = λ_1(π-μ) - λ_1π = -λ_1μ, we have P_μ(σ_X > t) = e^(-λ_1t). Let W be the set of states u with P_u(σ_X > t_1/9) ≥ 2/3. By Markov's inequality μ(V\W) ≤ 3(1-e^(-1/9)) ≤ 1/3. Let X and Y be independent and killed independently, and let σ be the first of the two killing times. For u ∈ W

&emsp;E_(u,u)σ = ∫P_u(σ_X > t)²dt ≥ (t_1/9)(4/9) = 4t_1/81.

**(iv)** Let S be the first time with X = Y ∈ W, and Φ(u,v) = E_(u,v)[ρ(X_S)²; S < σ]. The pair is killed at rate κ(u,v) = λ_1/ρ_u + λ_1/ρ_v, and (Q_1+Q_2-κ)(ρ_uρ_v) = -2λ_1ρ_uρ_v ≤ 0. So Φ(u,v) ≤ ρ_uρ_v, with equality for u = v ∈ W. Let ψ = -(Q_1+Q_2-κ)Φ. Outside {(u,u): u ∈ W} we have ψ = 0. At (u,u) with u ∈ W the function Φ(u,v)-ρ_uρ_v takes its maximum 0, so there ψ ≥ 2λ_1ρ_u² > 0. Let Ψ = <ψ,1>. As m is 0 where ψ > 0,

&emsp;0 ≤ <κΦ,m> = <(Q_1+Q_2)Φ,m> = <Φ,(Q_1+Q_2)m> = -<Φ,1> + Σ_zν_zΦ(z,z).

The killed pair is reversible for π×π, so <Φ,1> = <ψ,E.σ>. With (iii) we get ν(ρ²) ≥ Σν_zΦ(z,z) ≥ <Φ,1> ≥ (4t_1/81)Ψ.

**(v)** Let f = min(Φ,L²)/L. By (3) D_2(f,f) ≤ L^(-2)<ψ-κΦ,min(Φ,L²)> ≤ Ψ. The diagonal values f(u,u) are at most min(ρ_u²,L²)/L ≤ ρ_u, so Σν_uf(u,u) ≤ 1 - U. For u ∈ W we have π_uf(u,u) = μ_u·min(ρ_u/L, L/ρ_u), so by (ii) and (iii) Σπ_uf(u,u) ≥ 2/3 - α. With (2) this gives U - 1/3 - α ≤ s(Ψ/2)^(1/2), and by (iv)

&emsp;ν(ρ²) ≥ (8/81)·(max(U-1/3-α, 0))²/ζ².

**(vi)** Suppose that Γ < 1/27, and let δ = 1 - U = ν(ρ) ≥ 0. By (i) ζ² + 1 - 2U ≥ U²(1+α/2) + 1 - 2U = δ² + (1-δ)²α/2. So δ < 0.193 and α < 0.12. Also ζ² < 1/27 - 1 + 2U ≤ 28/27. As 2/3 - δ - α > 0, (v) gives

&emsp;ν(ρ²) ≥ (2/21)(2/3-δ-α)² ≥ 8/189 - (8/63)(δ+α).

Since (1-δ)²/2 > 0.32 > 8/63, it follows that Γ ≥ 8/189 + δ² - (8/63)δ ≥ 8/189 - (4/63)² > 0.0382 > 1/27, a contradiction. ∎

## 4. Low levels are reached often enough

Let k be the largest level with t_k ≤ 0.7s², and k = 1 if there is none.

**(a)** If R ≤ k, then gain_R ≥ s²/78. If t_R ≤ 0.7s², then (5) gives gain_R ≥ ½(1-√0.7)²s² > 0.0133s². Otherwise R = 1 and t_1 > 0.7s², and the corollary gives gain_1 ≥ t_1/54 > 0.0129s².

**(b)** P(R ≤ k) ≥ s/4.5. This is clear for k = n-1. Let k < n-1, d = t_k and β = 1/λ_(k+1). Let H and H' be the times at which the two processes reach level k, and let B be the time that the first of them then needs from level k to 0. If B > |H-H'|, then both processes are at levels ≤ k at the time T_1∧T_2, so R ≤ k. Here B is independent of H and H'.

The density of H-H' is symmetric and log-concave, so H-H' is unimodal. Its variance is 2Σ_(j>k)λ_j^(-2) ≤ 2β(1-d). Gauss's inequality for a symmetric unimodal law with variance a² says P(|H-H'| < r) ≥ min(r/(√3a), 2/3). The time B is a sum of independent exponential times with mean d in total, so E f(B) ≥ E f(dξ) for every concave function f, where ξ is exponential with mean 1. With η = d/√(6β(1-d)) we get

&emsp;P(R ≤ k) ≥ E min(ηξ, 2/3) = η(1-e^(-2/(3η))).

The right side increases with η. We have β ≤ 1/λ_1 ≤ d. If t_1 > 0.7s², then d ≥ 0.7s². Otherwise d + β = t_(k+1) > 0.7s². So d ≥ 0.35s² and η ≥ √(d/6) ≥ 0.241s. As s ≤ 1, it follows that P(R ≤ k) ≥ 0.241s(1-e^(-2.7)) > s/4.5.

By (a), (b) and (5) m(x,y) ≤ 3/2 - (s²/78)(s/4.5) = 3/2 - s³/351. ∎

## Scope

The proof is not formalized. `sim/general.py` tests both bounds of Theorem 5, Lemma 1, the formula for a_(1,1) and Proposition 2 on random chains with up to 6 states; the proof does not depend on it. In these tests Γ stays far above 1/27 and m(x,y) stays at or below K, so the constant of Theorem 5 is not close to the truth.

## Reference

1. Z. Loevseth. The mean coalescence time of reversible random walks is less than the maximal commute time. Hexagon preprint 2612.06349, version 2, 2026.
