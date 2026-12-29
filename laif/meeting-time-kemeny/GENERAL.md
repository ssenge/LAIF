# All chains: a constant below 3/2

*29 December 2026*

The notation is that of Theorem 4 in [README.md](README.md); V is the set of states and n their number. For every finite irreducible reversible chain and all states x and y it was proved in [1, Proposition 4.4] that m(x,y) ≤ (3/2)·K.

**Theorem 5.** We have m(x,y) ≤ (3/2 - 1/200)·K = 1.495·K for every finite irreducible reversible chain and all x and y.

The proof combines two bounds. The first (Section 3) follows the two walks until their laws are nearly bounded with respect to π. The second (Sections 4 to 6) starts from the level laws of [1]. Both depend only on two numbers, s and θ, which are defined below. That one of the two bounds is good enough for each pair (s,θ) is a finite statement (Section 7), and this step is proved by a computer program in ball arithmetic. All other steps are proved by hand.

For n = 1 there is nothing to prove, and for n = 2 we have m(x,y) = K if x ≠ y. So let n ≥ 3.

## 1. Notation and basic facts

Let 0 < λ_1 ≤ ... ≤ λ_(n-1) be the nonzero eigenvalues of -Q, with multiplicity. Then K = Σ_j 1/λ_j. We scale time so that K = 1, and put

&emsp;t_k = Σ_(j≤k) 1/λ_j, θ = t_1 = 1/λ_1, so that t_(n-1) = 1 and 0 < θ < 1.

For a function a on V let π(a) = Σ_zπ_za(z), ν(a) = Σ_zν_za(z) and Var(a) = π(a²) - π(a)². For functions f, h on V×V let <f,h> = Σ_(u,v)π_uπ_vf(u,v)h(u,v), and let (a⊗b)(u,v) = a(u)b(v). Let

- D(a,b) = -Σ_xπ_xa(x)Qb(x) = ½Σ_(x,y)π_xQ(x,y)(a(x)-a(y))(b(x)-b(y)), D_2(f,h) = -<f,(Q_1+Q_2)h>,
- G(x,y) = ∫_0^∞(p_t(x,y)-1)dt, w = m + ½G, and s ≥ 0 with M = ½(1-s²).

The function p_t is symmetric, by reversibility, and (d/dt)p_t(x,.) = Qp_t(x,.). By the definition of ν

&emsp;(Q_1+Q_2)m(u,v) = -1 + 1{u=v}ν_u/π_u² ≥ -1. (1)

**The number s.** Since Q_1G(x,y) = Q_2G(x,y) = 1 - 1{x=y}/π_x, (1) gives -(Q_1+Q_2)w(x,y) = 1{x=y}(π_x-ν_x)/π_x². Hence

&emsp;D_2(f,w) = Σ_z(π_z-ν_z)f(z,z) for every f. (2)

We have E_xH_y = G(y,y) - G(x,y), because the right side is 0 for x = y and Q_1 maps it to -1 for x ≠ y. As Σ_yπ_yG(x,y) = 0, this gives K = Σ_yπ_yG(y,y) = ∫_0^∞Σ_je^(-λ_jt)dt = Σ_j1/λ_j, as said above. Theorem 4 and its proof give 0 = m(x,x) = M - Σ_zν_z∫(p_t(x,z)²-1)dt. We take the mean over x with law π, use Σ_xπ_xp_t(x,z)² = p_(2t)(z,z), and get Σ_zν_zG(z,z) = 2M. Since m(z,z) = 0, (2) now gives

&emsp;D_2(w,w) = ½Σ_z(π_z-ν_z)G(z,z) = ½(1-2M).

The left side is ≥ 0, so M ≤ ½. This is [1, Proposition 4.1], and (1), (2) and the value of D_2(w,w) are also in the proofs of Propositions 4.1 and 4.3 there. So s is defined, 0 ≤ s ≤ 1, and D_2(w,w) = s²/2. The Cauchy-Schwarz inequality for D_2 gives

&emsp;|Σ_z(π_z-ν_z)f(z,z)| ≤ (s/√2)·D_2(f,f)^(1/2) for every f. (3)

**Cutting.** For real numbers u, v, c the differences min(u,c)-min(v,c) and u-v do not have opposite signs, and the first is not larger in absolute value. With a∧c = min(a,c) it follows that

&emsp;D(a∧c,a∧c) ≤ D(a,a∧c), and likewise for D_2. (4)

**Lemma 1.** Let A ≥ 0 and g ≥ 0 be functions on V with -QA ≤ g and π(g) ≤ 1. Then π(A) - ν(A) ≤ s√π(A).

*Proof.* As in the proof of [1, Proposition 4.3], let f(u,v) = min(A(u),A(v)). By symmetry and (4)

&emsp;D_2(f,f) = 2Σ_vπ_vD(A∧A(v),A∧A(v)) ≤ 2Σ_vπ_vD(A,A∧A(v)) ≤ 2Σ_vπ_vπ(g·(A∧A(v))) ≤ 2Σ_vπ_vA(v) = 2π(A).

Now use (3) with f(z,z) = A(z). ∎

## 2. Level laws

For a state x let μ_(n-1) = δ_x and μ_(k-1) = μ_k + μ_kQ/λ_k for k = n-1, ..., 1. So μ_k = δ_xΠ_(j>k)(1+Q/λ_j). The μ_k are probability laws, and μ_0 = π; this is used in [1, proof of Proposition 4.4]. Here the total mass is 1 because the rows of Q have sum 0, and μ_0 = π because the product over all j removes all eigenfunctions except the constants.

If some eigenvalues are equal, μ_k ≥ 0 follows from the case of different eigenvalues by continuity. Indeed, fix π. The discriminant of the characteristic polynomial of Q is a polynomial in the conductances π_xQ(x,y), x < y. It is not the zero polynomial, because the eigenvalues of a birth-death chain are different. So Q is a limit of irreducible reversible generators with the same π and different eigenvalues, and the ordered eigenvalues depend continuously on Q.

Let ρ_k(z) = μ_k(z)/π_z. By reversibility

&emsp;Qρ_k = λ_k(ρ_(k-1)-ρ_k) for k ≥ 1, ρ_0 = 1, ρ_(n-1) = 1{.=x}/π_x. (5)

Let h_k = Σ_uμ_k(u)F(u).

**Lemma 2.** We have h_k ≤ M + min(t_k, s√t_k). In particular F(x) ≤ M + s for every x.

*Proof.* Let A_k = Σ_(1≤j≤k)ρ_j/λ_j ≥ 0. Then π(A_k) = t_k, and QA_k = ρ_0 - ρ_k = 1 - ρ_k by (5). By the proof of Theorem 4 F(u) = M - Σ_zν_zG(u,z), so h_k = M - ν(γ) with γ(z) = Σ_uμ_k(u)G(u,z). Here Qγ = 1 - ρ_k and π(γ) = 0, and A_k - t_k has the same two properties. So γ = A_k - t_k and

&emsp;h_k = M + t_k - ν(A_k). (6)

As ν(A_k) ≥ 0, we get h_k ≤ M + t_k. As -QA_k ≤ ρ_k and π(ρ_k) = 1, Lemma 1 gives t_k - ν(A_k) ≤ s√t_k. For k = n-1 we have h_k = F(x) and t_k = 1. ∎

## 3. The mass above a level

Fix a number L > 1. For the walk from x let X_t = min(p_t(x,.),L) and r_t = Σ_zπ_z(p_t(x,z)-L)^+, where c^+ = max(c,0). So π(X_t) = 1 - r_t. Put

&emsp;η = (s/2 + √(s²/4 + (M+2s)/(4(L-1))))².

**Lemma 3.** The function r_t does not increase, and ∫_0^∞r_tdt ≤ η.

*Proof.* Let J(u) = (u-L)^+ and A(z) = ∫_0^∞J(p_t(x,z))dt. The integral is finite, because p_t → 1 < L. As J is convex, QJ(p_t) ≥ J'(p_t)Qp_t = (d/dt)J(p_t) for almost all t, where p_t = p_t(x,.) and J' is the right derivative. Taking the mean with respect to π gives 0 ≥ (d/dt)r_t, the first claim. Integration over t gives QA ≥ -J(p_0). The function J(p_0) is 0 outside x, and π(J(p_0)) ≤ π_x/π_x = 1. So Lemma 1 applies to A. With R = π(A) = ∫r_tdt it gives R ≤ s√R + ν(A). Since (u-c)^+ ≤ u²/(4c) for c > 0, taking u = p_t(x,z)-1 and c = L-1 gives

&emsp;ν(A) ≤ Σ_zν_z∫_0^∞(p_t(x,z)-1)²dt/(4(L-1)) = (2F(x)-M)/(4(L-1)) ≤ (M+2s)/(4(L-1)),

by the proof of Theorem 4 and Lemma 2. Solving the quadratic inequality for √R gives R ≤ η. ∎

**Lemma 4.** We have ∫_0^∞Var(X_t)dt ≤ θ(L-½).

*Proof.* Let J(u) = ∫_0^u min(v,L)dv for u ≥ 0. Then (d/dt)π(J(p_t)) = π(X_tQp_t) = -D(X_t,p_t) ≤ -D(X_t,X_t) ≤ -λ_1Var(X_t) by (4) and the spectral gap. Moreover π(J(p_0)) ≤ L·π(p_0) = L, and π(J(p_t)) ≥ J(1) = ½, because J is convex and π(p_t) = 1. ∎

**Lemma 5.** Let X and X' be functions on V with means c = π(X) and c' = π(X') in [0,1]. Then

&emsp;<X⊗X',m> ≤ cc'M + (s/√2)·√(θ(Var(X)+Var(X')+½Var(X)Var(X'))) + ½θ√(Var(X)Var(X')).

*Proof.* Let Y = X - c and Y' = X' - c'. Then X⊗X' - cc' = c'(Y⊗1) + c(1⊗Y') + Y⊗Y'. The three terms are orthogonal and lie in three subspaces that Q_1+Q_2 maps to themselves. On the first two the eigenvalues of -(Q_1+Q_2) are at least λ_1, on the third at least 2λ_1. So X⊗X' - cc' = -(Q_1+Q_2)f for a function f with

&emsp;D_2(f,f) ≤ θ(c'²Var(X)+c²Var(X')) + ½θVar(X)Var(X').

We have <X⊗X'-cc',w> = D_2(f,w) ≤ (s/√2)D_2(f,f)^(1/2) by the Cauchy-Schwarz inequality, and the mean <1,w> is M. Finally m = w - ½G, and -½<X⊗X',G> = -½<Y⊗Y',G> ≤ ½θ√(Var(X)Var(X')), because the operator with kernel G(u,v)π_v has the eigenvalues 0 and 1/λ_j ≤ θ. ∎

**Proposition 6.** Let L > 1, S > η and ω = θ(L-½)/S. Then for all x and y

&emsp;m(x,y) ≤ B(s,θ;L,S) := M + [½S + (s/√2)√(θ(2ω+½ω²)) + ½θω]/(1-η/S)².

*Proof.* Let m* be the maximum of m, attained at (x,y). Let X_t and r_t belong to x, and X'_t and r'_t to y. By (1), for every t ≥ 0,

&emsp;m(x,y) ≤ t + <p_t(x,.)⊗p_t(y,.),m>.

The function p_t(x,.)⊗p_t(y,.) - X_t⊗X'_t is ≥ 0 and has the mean 1 - c_t, where c_t = (1-r_t)(1-r'_t) ∈ [0,1]. There we use m ≤ m*, and for X_t⊗X'_t we use Lemma 5. Let ω_t = ½(Var(X_t)+Var(X'_t)). Since √(Var(X_t)Var(X'_t)) ≤ ω_t, this gives

&emsp;m* - M ≤ t + (1-c_t)(m*-M) + (s/√2)√(θ(2ω_t+½ω_t²)) + ½θω_t.

Take the mean over t ∈ [0,S]. By Lemma 3 the functions 1-r_t and 1-r'_t do not decrease, so by Chebyshev's inequality for two monotone functions the mean of c_t is at least the product of their means, and this is at least (1-η/S)². Note that m* ≥ M. By Lemma 4 the mean of ω_t is at most ω. The function √(2v+½v²) = √(½((v+2)²-4)) is concave and increasing for v ≥ 0, so the mean of the square root is at most its value at ω. Hence

&emsp;(1-η/S)²(m*-M) ≤ ½S + (s/√2)√(θ(2ω+½ω²)) + ½θω. ∎

## 4. The gain at the levels

Let x and y be two states. Denote by μ_k, ρ_k, h_k the objects of Section 2 for x, and by μ'_k, ρ'_k, h'_k those for y. Let a_(k,l) = <ρ_k⊗ρ'_l,m> = Σ_(u,v)μ_k(u)μ'_l(v)m(u,v). By (5) and (1), for k, l ≥ 1,

&emsp;λ_k(a_(k-1,l)-a_(k,l)) + λ_l(a_(k,l-1)-a_(k,l)) = <ρ_k⊗ρ'_l,(Q_1+Q_2)m> = -1 + ν(ρ_kρ'_l) ≥ -1. (7)

As in the remark after the proof of [1, Proposition 4.4], let two independent level processes run down from level n-1 to 0, where level k is left at rate λ_k, to level k-1. Let T_1 and T_2 be the times at which they reach 0, and let R ≥ 1 be the level of the other process at the time T_1∧T_2. Given R, the other process needs a further time of mean t_R. So E|T_1-T_2| = E t_R. As E T_1 = E T_2 = 1, we have E(T_1∧T_2) = 1 - ½E t_R.

We have R = 1 exactly if both processes are at level 1 at some time. We stop the pair at this time, or at T_1∧T_2 if there is no such time. From (1,1) the time to T_1∧T_2 has the mean θ/2. The value of a at the stopping time is a_(1,1), or one of a_(0,R) = h'_R and a_(R,0) = h_R. By (7) m(x,y) = a_(n-1,n-1) is at most the mean stopping time plus the mean of this value. So

&emsp;m(x,y) ≤ 3/2 - E gain_R, (8)

where gain_1 = ½ + θ - a_(1,1), and for k ≥ 2 gain_k = ½ + ½t_k minus a mean of h_k and h'_k. Let

&emsp;ψ(t) = ½(s²-t) for 0 ≤ t ≤ s², ψ(t) = ½(√t-s)² for t ≥ s².

**Lemma 7.** We have gain_k ≥ ψ(t_k) for all k ≥ 1. The function ψ is convex and ≥ 0, and ψ(t) ≥ ½(s²-t) for all t ≥ 0.

*Proof.* As M = ½(1-s²), Lemma 2 gives, for k ≥ 2, gain_k ≥ ½s² + ½t_k - min(t_k,s√t_k) = max(½(s²-t_k), ½(√t_k-s)²). By (7) for k = l = 1 we have a_(1,1) ≤ ½θ + ½(h_1+h'_1), so gain_1 ≥ ½ + ½θ - ½(h_1+h'_1), and the same bound follows. For t ≥ 0 we have t ≤ s√t exactly if t ≤ s². So the maximum of ½(s²-t) and ½(√t-s)² = ½(t-2s√t+s²) is ψ(t). Both functions are convex, so ψ is convex. ∎

**The law of R.** Let

&emsp;ξ = λ_1·(Σ_(j≥2)λ_j^(-2))^(1/2), erfcx(ξ) = e^(ξ²)(2/√π)∫_ξ^∞e^(-v²)dv.

As Σ_(j≥2)λ_j^(-2) ≤ θΣ_(j≥2)1/λ_j = θ(1-θ), we have 0 < ξ² ≤ (1-θ)/θ. Let κ_j = Π_(1≤i<j)(2i+1)/(2i), so κ_1 = 1 and κ_2 = 3/2. Let ℓ(ξ) = ξ²/(1+ξ) for 0 ≤ ξ < 1, and ℓ(ξ) = κ_j - 1 for integers j ≥ 2 and j-1 ≤ ξ² < j. The function ℓ does not decrease. From here on, π in 1/π, 2/√π and under a root is the number 3.14159...

**Lemma 8.** Let P = P(R=1) and τ = E t_R.

- (a) P ≥ erfcx(ξ).
- (b) τ ≤ θ√(4(1+ξ²)/π) ≤ √(4θ/π).
- (c) τ ≥ θ(1+ℓ(ξ)).

*Proof.* The difference T_1-T_2 is a sum of independent terms (e_j-e'_j)/λ_j, where e_j and e'_j are exponential with mean 1. The characteristic function of e_j-e'_j is 1/(1+v²) = E e^(-v²e_j). So e_j-e'_j has the law of √(2e_j)N with a standard normal N independent of e_j. Hence, given all e_j, the difference T_1-T_2 can be taken to be centred normal with variance 2Σ_je_jλ_j^(-2). As E|N| = √(2/π),

&emsp;τ = E|T_1-T_2| = (2/√π)·E√(Σ_je_jλ_j^(-2)). (9)

(a) Let H and H' be the times at which the two processes reach level 1. Then R = 1 exactly if the first process that reaches level 1 is still there when the other one comes. So P = E e^(-λ_1|H-H'|). In the same way H-H' is, given Y = Σ_(j≥2)e_jλ_j^(-2), centred normal with variance 2Y. For a normal N we have E e^(-a|N|) = e^(a²/2)(2/√π)∫_(a/√2)^∞e^(-v²)dv. So P = E erfcx(λ_1√Y). Now

&emsp;erfcx(√v) = (1/π)∫_0^∞e^(-vu)u^(-1/2)(1+u)^(-1)du

is a convex function of v ≥ 0, and λ_1²E Y = ξ². Jensen's inequality gives (a).

(b) By (9) and Jensen's inequality τ ≤ (2/√π)(Σ_jλ_j^(-2))^(1/2) = (2/√π)θ√(1+ξ²), and θ²(1+ξ²) ≤ θ.

(c) By (9) τ = W(λ_1^(-2),...,λ_(n-1)^(-2)) with W(v) = (2/√π)E√(Σe_jv_j). The function W is concave, symmetric and increasing in each v_j. On the polytope of all v with 0 ≤ v_j ≤ θ² and Σv_j = θ²(1+ξ²) it takes its minimum at a vertex. There at most one v_j is different from 0 and θ². If ξ < 1, the coordinates of the vertex which are not 0 are θ² and, for ξ > 0, θ²ξ². Then the minimum is E|θN_1+θξN_2| with independent N_1, N_2 with the law of e_1-e'_1. For different a, b > 0

&emsp;1/((1+a²v²)(1+b²v²)) = [a²/(1+a²v²) - b²/(1+b²v²)]/(a²-b²),

so E|aN_1+bN_2| = (a³-b³)/(a²-b²) = (a²+ab+b²)/(a+b). For a = θ, b = θξ this is θ(1+ξ²/(1+ξ)). If ξ² ≥ j-1 with an integer j ≥ 2, then at least j coordinates of the vertex are θ². So τ ≥ (2/√π)θE√(e_1+...+e_j) = θ(2/√π)Γ(j+½)/Γ(j) = θκ_j. ∎

## 5. Level 1

**Proposition 9.** We have gain_1 ≥ (7/100)θ.

*Proof.* Let ρ = ρ_1 and ρ' = ρ'_1. By (5) Q(ρ-1) = -λ_1(ρ-1), and π(ρ-1) = 0. If λ_1 < λ_2, then ρ = 1 + cφ and ρ' = 1 + c'φ, where φ is an eigenfunction for λ_1 with π(φ²) = 1. If λ_1 = λ_2, then μ_1 = δ_xΠ_(j≥2)(1+Q/λ_j) = π, because the product also removes the eigenfunctions for λ_1. So then the same holds with c = c' = 0. By exchanging x and y we may assume |c'| ≤ |c|.

Let ζ = s/√θ, U = 1 - ν(ρ) = -cν(φ) and U' = 1 - ν(ρ') = -c'ν(φ). As ρ ≥ 0, U ≤ 1. By (6) h_1 = M + θU, and Lemma 2 gives U ≤ ζ. The same holds for U'. From (7) for k = l = 1, with ν(ρρ') and s² = θζ²,

&emsp;gain_1 = ½θ[ζ² + 1 - U - U' + ν(ρρ')]. (10)

*Different signs, or c' = 0.* Then one of U and U' is ≤ 0 and the other is at most min(1,ζ), and ν(ρρ') ≥ 0. The bracket is at least ζ² + 1 - min(1,ζ) ≥ ¾.

*Equal signs.* Then c' = δc with 0 < δ ≤ 1, U' = δU, ρ' = 1 - δ + δρ and ν(ρρ') ≥ δν(ρ²). If U ≤ 0, the bracket is at least 1. If U > 0, it is at least ζ² + 1 - (1+δ)U + δν(ρ²). This is linear in δ. For δ = 0 it is at least ζ² + 1 - min(1,ζ) ≥ ¾. For δ = 1 it is

&emsp;Γ = ζ² + 1 - 2U + ν(ρ²).

So it suffices to show that Γ ≥ 0.14 if U > 0.

**The case ζ ≤ 1.** Here Γ ≥ 1. The function f = θ[½c²φ⊗φ + c(φ⊗1) + c(1⊗φ)] satisfies -(Q_1+Q_2)f = ρ⊗ρ - 1, and D_2(f,f) = <f,ρ⊗ρ-1> = θ(½c⁴+2c²). Moreover <ρ⊗ρ,G> = c²θ. As m = w - ½G, <1,w> = M and s ≤ √θ,

&emsp;<ρ⊗ρ,m> ≤ M + (s/√2)√(θ(½c⁴+2c²)) - ½c²θ = M + ½s√θ·√(c⁴+4c²) - ½c²θ ≤ M + ½s√θ(c²+2) - ½c²θ ≤ M + s√θ.

The derivation of (10) also holds for y = x, where ρ' = ρ and a_(1,1) = <ρ⊗ρ,m>. So ½θΓ = ½ + θ - <ρ⊗ρ,m>, and

&emsp;½θΓ ≥ ½ + θ - M - s√θ = ½θ(ζ²+2-2ζ) ≥ ½θ.

**The case ζ > 1.** The numbers U and Γ depend continuously on c. So we may make |c| a little smaller and assume that ρ = 1 + cφ > 0 and U = 1 - ν(ρ) > 0; what follows uses only that φ is an eigenfunction for λ_1. The numbers π_uρ(u) form a probability law, which we call ρπ. Define α ∈ [0,1) by

&emsp;1 - α = Σ_(u,v)π_uρ(u)π_vρ(v)·min(ρ(u),ρ(v))/max(ρ(u),ρ(v)).

*(i) U² ≤ ζ²(1-α/2).* Let f(u,v) = min(ρ(u),ρ(v)). By symmetry and (4)

&emsp;D_2(f,f) ≤ 2Σ_vπ_vD(ρ,ρ∧ρ(v)) = λ_1Σ_(u,v)π_uπ_v(ρ(u)+ρ(v)-2)f(u,v).

As (a+b)min(a,b) = ab + min(a,b)², the right side is λ_1(1+<f,f>-2<f,1>), and <f,f> = 1 - α. So D_2(f,f) ≤ λ_1(2-α). By (3) U = π(ρ) - ν(ρ) ≤ (s/√2)√(λ_1(2-α)) = ζ√(1-α/2).

*(ii)* There is a value b of ρ with Σ_uπ_uρ(u)·min(ρ(u)/b, b/ρ(u)) ≥ 1 - α, because 1 - α is the mean of such sums over b = ρ(v), where v has law ρπ.

*(iii) A function Φ.* Consider the functions f on V×V with

&emsp;8λ_1f - (Q_1+Q_2)f ≥ 0 everywhere, and f(z,z) ≥ ρ(z)² for all z.

They are ≥ 0: at a pair where f is minimal (Q_1+Q_2)f ≥ 0, so f ≥ 0 there. One of them is

&emsp;Z(u,v) = ρ(u)ρ(v) + (ρ(u)+ρ(v))/9 + 1/36.

Indeed (Q_1+Q_2)(ρ(u)ρ(v)) = λ_1(ρ(u)+ρ(v)-2ρ(u)ρ(v)) and (Q_1+Q_2)(ρ(u)+ρ(v)) = λ_1(2-ρ(u)-ρ(v)), so 8λ_1Z - (Q_1+Q_2)Z = λ_1[10ρ(u)ρ(v) + (ρ(u)+ρ(v))(8/9-1+1/9) + 8/36 - 2/9] = 10λ_1ρ(u)ρ(v) ≥ 0. Let Φ be the pointwise infimum of all these functions. The first condition says at each pair that a positive multiple of the value of f there is at least a combination of the other values of f with coefficients ≥ 0. So both conditions pass to the infimum, and Φ is the smallest of these functions. Hence 0 ≤ Φ ≤ Z and

&emsp;ρ(z)² ≤ Φ(z,z) ≤ ρ(z)² + 2ρ(z)/9 + 1/36 ≤ (ρ(z)+1/6)².

Let χ = 8λ_1Φ - (Q_1+Q_2)Φ ≥ 0. If χ > 0 at a pair (u,v), then u = v and Φ(u,u) = ρ(u)². Otherwise we could make the value of Φ at this pair a little smaller: this decreases χ only at this pair, and both conditions still hold, a contradiction. So <χ,m> = 0. Let Ψ = <χ,1>. As <(Q_1+Q_2)Φ,1> = 0, <Φ,1> = θΨ/8. By (1)

&emsp;0 ≤ 8λ_1<Φ,m> = <(Q_1+Q_2)Φ,m> = <Φ,(Q_1+Q_2)m> = -<Φ,1> + Σ_zν_zΦ(z,z).

With the bound for Φ(z,z), which is at most Z(z,z), and ν(ρ) = 1 - U,

&emsp;ν(ρ²) + (2/9)(1-U) + 1/36 ≥ θΨ/8. (11)

*(iv)* Let f = min(Φ,b²)/b. By (4) D_2(f,f) ≤ b^(-2)<χ-8λ_1Φ,min(Φ,b²)> ≤ Ψ. As Φ(z,z) ≥ ρ(z)², Σ_zπ_zf(z,z) ≥ Σ_zπ_z·min(ρ(z)²,b²)/b = Σ_zπ_zρ(z)·min(ρ(z)/b,b/ρ(z)) ≥ 1 - α. As min(a²,b²)/b ≤ a for a ≥ 0, f(z,z) ≤ ρ(z) + 1/6, so Σ_zν_zf(z,z) ≤ 1 - U + 1/6. With (3) U - α - 1/6 ≤ s√(Ψ/2). If the left side is ≥ 0, then (11) and s² = θζ² give

&emsp;ν(ρ²) ≥ (U-α-1/6)²/(4ζ²) - (2/9)(1-U) - 1/36. (12)

*(v) The bound for Γ.* Let d = 1 - U ∈ [0,1), γ = ζ² - 1 > 0 and Δ = ζ² - U² = γ + 2d - d² ≥ γ. Then Γ = Δ + d² + ν(ρ²). If Δ ≥ 0.14, we are done. Let Δ < 0.14. Then U² > 0.86, so d < 0.073. By (i) α ≤ 2Δ/ζ² ≤ 2Δ ≤ 2γ + 4d. Put ε = 5d + 2γ. Then ε = 2Δ + d + 2d² < 0.4 and U - α - 1/6 ≥ 5/6 - ε > 0. As 1/ζ² = 1/(1+γ) ≥ 1 - γ, (12) gives

&emsp;Γ ≥ γ + 2d + ¼(1-γ)(5/6-ε)² - 2d/9 - 1/36.

We insert 5d = ε - 2γ, that is, γ + 16d/9 = (16/45)ε + (13/45)γ, and ¼(5/6-ε)² = 25/144 - (5/12)ε + ¼ε². This gives

&emsp;Γ ≥ 7/48 - (11/180)ε + ¼ε² + γ[83/720 + (5/12)ε - ¼ε²].

The square bracket is positive, since ¼ε² < 0.04 < 83/720. So Γ ≥ 7/48 - (11/180)² > 0.142 > 0.14. ∎

## 6. The bound from the levels

Let g = max(ψ(θ), (7/100)θ). By Lemma 7 and Proposition 9 gain_1 ≥ g, and gain_k ≥ ψ(t_k) for k ≥ 2.

**Lemma 10.** Let q = erfcx(ξ). There is a number β ∈ [θ,1] with τ = qθ + (1-q)β and E gain_R ≥ qg + (1-q)ψ(β). Moreover E gain_R ≥ ψ(τ).

*Proof.* As n ≥ 3, we have ξ > 0, so q < 1, and also P < 1. Let β' be the mean of t_R given R ≥ 2. Then θ ≤ β' ≤ 1 and τ = Pθ + (1-P)β'. As ψ is convex, E gain_R ≥ Pg + (1-P)ψ(β'). By Lemma 8(a) q ≤ P. Let

&emsp;β = [(P-q)θ + (1-P)β']/(1-q).

This is a mean of θ and β', so β ∈ [θ,1], and τ = qθ + (1-q)β. By convexity (1-q)ψ(β) ≤ (P-q)ψ(θ) + (1-P)ψ(β'). As ψ(θ) ≤ g, qg + (1-q)ψ(β) ≤ Pg + (1-P)ψ(β'). Finally gain_R ≥ ψ(t_R) always, and Jensen's inequality gives the last claim. ∎

## 7. The finite statement and the end of the proof

**Proposition 11.** Let M = ½(1-s²), let ψ depend on s as in Section 4, and let g = max(ψ(θ), (7/100)θ). For all real numbers s ∈ [0,1] and θ ∈ (0,1] at least one of the following holds.

- (B) There are numbers L > 1 and S > η with B(s,θ;L,S) ≤ 3/2 - 1/200, where η and B are given by the formulas of Section 3.
- (J) ½(s² - √(4θ/π)) ≥ 1/200.
- (L) For all ξ with 0 < ξ² ≤ (1-θ)/θ, with q = erfcx(ξ), and all β ∈ [θ,1] with θ(1+ℓ(ξ)) ≤ qθ + (1-q)β ≤ θ√(4(1+ξ²)/π) we have qg + (1-q)ψ(β) ≥ 1/200.

**Proposition 11 implies Theorem 5.** Take the numbers s and θ of the chain. In the case (B) use Proposition 6. In the case (J) we have E gain_R ≥ ψ(τ) ≥ ½(s²-τ) ≥ 1/200 by Lemmas 10, 7 and 8(b). In the case (L) take the numbers ξ, q of the chain and β of Lemma 10. By Lemma 8 they satisfy the conditions in (L), so E gain_R ≥ 1/200. In the last two cases m(x,y) ≤ 3/2 - 1/200 by (8). As K = 1, this is Theorem 5. ∎

**Proof of Proposition 11.** This step is done by the program `sim/certify.py`. It cuts the closed square [0,1]×[0,1] into finitely many closed boxes s_1 ≤ s ≤ s_2, θ_1 ≤ θ ≤ θ_2, whose ends are binary fractions, and proves for each box that one of the three cases holds for all its points with θ > 0. The boxes together cover the square, including its sides. On a box the program uses these bounds.

- *Case (B).* The numbers L and S are fixed for the box. The number M decreases in s. For fixed M the numbers η and B increase in s, and B increases in θ and in η. So M is taken at s_1, and all other terms at (s_2,θ_2). If this gives η < S and the bound for B, then (B) holds in the whole box.
- *Case (J).* The left side is smallest at (s_1,θ_2).
- *Case (L)*, only for θ_1 > 0. The number g is at least max(½(s_1²-θ_2), (7/100)θ_1). The range of ξ is contained in [0,√((1-θ_1)/θ_1)], and it is cut into closed intervals ξ_1 ≤ ξ ≤ ξ_2. In place of q = erfcx(ξ) the program uses a lower bound q_0 > 0 of erfcx(ξ_2); erfcx decreases, so q_0 ≤ q. This is allowed: with β_0 = [(q-q_0)θ+(1-q)β]/(1-q_0) we have β_0 ∈ [θ,1] and q_0θ + (1-q_0)β_0 = qθ + (1-q)β, and q_0g + (1-q_0)ψ(β_0) ≤ qg + (1-q)ψ(β) as in the proof of Lemma 10. The conditions in (L) and θ ≥ θ_1 give β_1 ≤ β_0 ≤ β_2 with

&emsp;β_1 = θ_1 + θ_1ℓ(ξ_1)/(1-q_0), β_2 = min(1, θ_1 + (θ_2√(4(1+ξ_2²)/π) - θ_1)/(1-q_0)).

&emsp;For β_1 this uses that β_0 ≥ θ + θℓ(ξ)/(1-q_0). For β_2 it uses that β_0 = (v-q_0θ)/(1-q_0) with v = qθ+(1-q)β ≤ θ_2√(4(1+ξ_2²)/π). Then ψ(β_0) is at least ½(s_1²-β_2) if β_2 ≤ s_1², at least ½(√β_1-s_2)² if β_1 ≥ s_2², and at least 0 otherwise. The program checks q_0g + (1-q_0)ψ ≥ 1/200 with these lower bounds.

A box or an interval on which no case can be proved is halved. The program ends with every box settled. All numbers are balls with 80 bits that contain the true values, by the library Arb in python-flint, and a comparison counts only if it holds for all points of the balls. So rounding cannot affect the result. ∎

## 8. Scope

The proof is not formalized. It uses a computer for Proposition 11 and for nothing else; the run takes a few seconds. `sim/general.py` tests Theorem 5, the lemmas and Propositions 6 and 9 in floating point on random chains with 3 to 6 states; the proof does not depend on it. In these tests m(x,y) stays at or below K up to rounding.

## Reference

1. Z. Loevseth. The mean coalescence time of reversible random walks is less than the maximal commute time. Hexagon preprint 2612.06349, version 2, 2026.
