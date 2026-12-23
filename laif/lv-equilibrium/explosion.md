# Above the limit: no equilibrium, and explosion in finite time for a fixed number of species

Setting. x_i' = x_i(r_i-x_i+K(Gx)_i), G an S x S Gaussian elliptic matrix, γ ∈ (-1,1], q = 1+γ: Var G_ij = 1/S, Cov(G_ij,G_ji) = γ/S, Var G_ii = q/S. M := KG-I. Δ = {y ≥ 0, Σy_i = 1}. "e.l." = with probability ≥ 1-Ce^{-cS} for all S, C, c > 0 depending on γ, K only.
A *Nash point* of M is y ∈ Δ with (My)_i ≤ λ for all i, λ := y·My. Then (My)_i = λ on J = supp y. λ is its value. A Nash point exists for every M (Nash 1951, symmetric games).

**Theorem 1.** Let γ ∈ (-1,1], K > √2/(1+γ). There is μ = μ(γ,K) > 0 such that e.l. every Nash point of M has value λ ≥ μ/S.
For γ < 1 a second proof of Theorem 1, without the computer-assisted inequality below, is in [no-equilibrium-rates.md](no-equilibrium-rates.md), Section 5; that document also treats unequal rates.
At least one Nash point exists. So Theorem 1 gives directions y ≥ 0 in which the community grows.

**Theorem 2 (explosion, all species present).** Let γ ∈ (-1,1), K > √2/(1+γ). E.l. the following holds for all r ∈ ℝ^S at once: there are starts x(0) with x_i(0) > 0 for ALL i whose solutions cease to exist in finite time. They contain an injectively immersed manifold of dimension ≥ S-|J|+1, J the support of a Nash point, and along them x(t)(T*-t) → y/λ as t → T*.

**Theorem 3 (a subcommunity in which every start explodes).** Same γ, K. E.l. there is a set J' of species, |J'| ≥ c_1S, such that for all r ∈ [0,∞)^S EVERY solution with x_i(0) > 0 for i ∈ J' and x_i(0) = 0 for i ∉ J' ceases to exist in finite time, at the latest at time (S/μ)Π_{i∈J'}x_i(0)^{-w_i}, with weights w ≥ 0, Σw_i = 1 that depend on G only. (This set of starts is open in the face of J'.)

**Corollary 4.** Same γ, K, equal rates r_i = ρ ≥ 0. E.l. there is no uninvadable equilibrium x* ≠ 0 (x* = (ρ1+KGx*)_+), and for ρ > 0 no solution with a positive start converges.
For K < √2/(1+γ), γ ∈ (-1,1), ρ = 1, there is e.l. exactly one uninvadable equilibrium ([U]). So for equal positive rates √2/(1+γ) is a sharp threshold for its existence, for every γ ∈ (-1,1). The value K = √2/(1+γ) itself is not covered.
[U] = uniqueness-general.md, Theorem.

For γ ∈ (0,1) this covers every K > √2/(1+γ). Growth from typical starts is proved in this whole range for γ ≤ γ_0 ([growth-small-correlation.md](growth-small-correlation.md)); for larger γ see [growth-lower-threshold.md](growth-lower-threshold.md) and [growth-positive-correlation.md](growth-positive-correlation.md).
Not claimed: explosion from starts independent of G, or (for γ < 1) from a nonempty open set of starts with all species present.

## 1. From Nash points to explosion (deterministic, a.s.)

**Proof of Theorem 2 from Theorem 1.** Let y* be a Nash point with value λ > 0, support J. A.s. (My*)_j ≠ λ for j ∉ J: for each fixed J the point y*_J is determined by G_JJ (a.s. M_JJ is invertible and y*_J ∝ M_JJ^{-1}1), and (G_{jJ}y*_J), j ∉ J, is a nondegenerate Gaussian variable independent of G_JJ. So (My*)_j < λ for j ∉ J.
Let θ = Σx_i, y = x/θ, u = 1/θ, dσ = θdt, Q = y·My, r̄ = r·y. Then, on the invariant hyperplane Σy_i = 1,
 y_i' = y_i((My)_i-Q+u(r_i-r̄)), u' = -u(Q+u r̄) (derivatives in σ). (1)
This is a polynomial system near Δ x {0}, with the rest point (y*,0). Its linearization in the coordinates (y_J ; y_j (j ∉ J), u) is block triangular: the equations of the second group linearize to y_j' = ((My*)_j-λ)y_j, u' = -λu, with negative coefficients. So the spectral subspace E^s of eigenvalues with negative real part projects onto the whole space of the second group. By the stable manifold theorem for fixed points that need not be hyperbolic (G. Teschl, Ordinary Differential Equations and Dynamical Systems, Theorem 9.4; the rest of the spectrum may have real part ≥ 0) there is a smooth manifold W tangent to E^s at (y*,0) whose solutions converge exponentially to (y*,0). It projects onto a neighbourhood of 0 in the second group, so it contains points with u > 0 and all y_j > 0 small (j ∉ J), and there y_J is close to y*_J > 0. For such a start Q → λ, so u(σ) = e^{-λσ+O(1)}, and the time t = ∫_0^∞u dσ is finite while θ → ∞. Also u_t = -(Q+u r̄) → -λ, so u ~ λ(T*-t). dim W ≥ (S-|J|)+1. The set {u>0, y>0} is invariant, and the flow carries W along. Neither y*, λ nor the event depend on r; the starts do. ∎

**Proof of Theorem 3 from Theorem 1.** Gᵀ has the law of G. So e.l. Mᵀ has a Nash point w with value λ ≥ μ/S. J' = supp w. For x supported on J' let L = Σw_i log x_i. Then L' = w·r+Σ_{i∈J'}w_i(Mx)_i = w·r+(Mᵀw)·x = w·r+λθ ≥ λθ, and by Jensen L ≤ log Σw_ix_i ≤ log θ. So L' ≥ λe^L, and the solution ends at the latest at e^{-L(0)}/λ.
Size: w·KGw = |w|²+λ > |w|², so K‖(G_{J'J'}+G_{J'J'}ᵀ)/2‖ > 1. By the small-set estimate (unbounded-growth.md, Section 2, for independent entries; an elliptic G has the law of aX+bXᵀ with independent entries of X, a²+b² = 1, 2ab = γ, so ‖G_JJ‖ ≤ √2‖X_JJ‖) e.l. ‖G_JJ‖ ≤ 1/(2K) for all |J| ≤ c_1S. ∎

**Proof of Corollary 4.** If x* = (ρ1+KGx*)_+, x* ≠ 0, then y = x*/|x*|_1 satisfies My = -ρ/|x*|_1 on its support and ≤ this off it: a Nash point of value ≤ 0. A solution with positive start that converges has an uninvadable limit (growth rates at the limit ≤ 0, = 0 on the support), and 0 is invadable if ρ > 0. ∎

## 2. Theorem 1: reduction to a shifted matrix
For h ∈ ℝ let P_h be the law of G+(h/S)11ᵀ, P_0 the law of G. Cov(G_ij,1ᵀG1) = q/S for all i, j and Var(1ᵀG1) = qS, so by Cameron-Martin dP_h/dP_0 = exp((h/q)1ᵀG1-h²S/(2q)) and ∫(dP_0/dP_h)²dP_h = e^{h²S/q}.  (2)
On Δ the matrix 11ᵀ is constant: G and G+(h/S)11ᵀ have the same Nash points, and the value of M moves by Kh/S. For real m let E_m = {G : M has a Nash point of value ≤ m/S}. So P_h(E_m) = P_0(E_{m-Kh}).

**Proposition 5.** There are c_2 = c_2(γ,K) > 0, h_0 > 0 such that for 0 < h ≤ h_0: P_0(E_{-Kh}) ≤ C_h e^{-c_2hS}.

*Proof of Theorem 1.* By Cauchy-Schwarz and (2), with μ = Kh,
 P_0(E_{Kh}) ≤ P_{2h}(E_{Kh})^{1/2}e^{(2h)²S/(2q)} = P_0(E_{-Kh})^{1/2}e^{2h²S/q} ≤ C exp(-S(c_2h/2-2h²/q)).
The gain is linear in h and the cost quadratic. Take h ≤ min(h_0, c_2q/8). ∎
(Without the shift the bound of Section 3 for the expected number of Nash points with λ ≤ 0 has exponent 0.)

## 3. Proposition 5: the first moment
Let M have a Nash point y of value λ ≤ -Kh/S, support J, |J| = k. Put u = y/|λ|. Then
 u_J = (I-KG_JJ)^{-1}1 > 0, K(Gu)_j ≤ -1 for j ∉ J, |u|_1 ≤ S/(Kh). (3)
Given G_JJ, (Gu)_j (j ∉ J) are independent N(0,|u|²/S). With σ := √S/(K|u|):
 P_0(E_{-Kh}) ≤ Σ_J p_J, p_J = E[1{u_J > 0, |u|_1 ≤ S/(Kh)}Φ(-σ)^{S-k}]. (4)
For k ≤ S/5: p_J ≤ 2^{-(S-k)}, and Σ_{k≤S/5}C(S,k)2^{-(S-k)} ≤ (S+1)e^{S(0.501+0.139-0.693)}: exponentially small (rate 0.05, larger than c_2h for small h). Now k ≥ S/5, α = k/S ∈ [1/5,1], n = k-1.

**Direction.** For a rotation O of ℝ^J with O1 = 1, OG_JJOᵀ has the law of G_JJ. So the law of u is invariant under these O: u = |u|(c·1/√k+√(1-c²)ω), with ω uniform on the unit sphere of 1^⊥ and independent of (|u|,c). For u > 0: c ∈ [1/√k,1] (as |u|_1 ≥ |u|). Let Π_k(c) = P(c·1/√k+√(1-c²)ω > 0). Also |u|_1 = √k|u|c, so the last condition in (3) reads σ ≥ h√α c.

**Law of (c,|u|).** Orthonormal basis f_1 = 1/√k, f_2, …, κ = K/√S, √S G_JJ = [[N_11, hᵀ],[g, N']], N' elliptic of size n with entries of variance 1 (diagonal q), g ~ N(0,I_n) and N_11 ~ N(0,q) independent of N', h = γg+√(1-γ²)h', h' an independent copy of g. With u = (u_1,u'), u_1 > 0, z := u'/(κu_1), the equation (I-KG_JJ)u = √k f_1 is
 B'z = g, B' := I-κN';  √k/u_1 = 1-κN_11-κ²h·z. (5)
|z| = t/κ, where t = tan(angle(u,1)) = √(1-c²)/c. By the change of variables g = B'z for fixed N',
 E[F(z,g)] = ∫dz E[|det B'|φ_n(B'z)F(z,B'z)], φ_n the standard Gaussian density. (6)
Put a = ẑ·N'ẑ/√S ~ N(0,q/S), b = N_11/√S ~ N(0,q/S). Then g·z = z·B'z = |z|²(1-Ka), and h'·z = |z|√S ξ, ξ ~ N(0,1/S) independent of N', N_11. As κ²|z|² = t²:
 √k/u_1 = 1-Kb-γt²(1-Ka)-√(1-γ²)Kt ξ; and √k/u_1 = √k/(c|u|) = √αKσ/c. (7)
|B'z|² = |z|²((1-Ka)²+κ²|ν|²), ν ~ N(0,I_{n-1}) the part of N'ẑ orthogonal to ẑ, independent of a. So
 E_ν φ_n(B'z) = (2π)^{-n/2}(1+t²)^{-(n-1)/2}exp(-St²(1-Ka)²/(2K²)). (8)

**Determinant.** For ε > 0: |det B'| ≤ e^f, f = ½log det(B'B'ᵀ+ε²). As a function of N', f has gradient κ(B'B'ᵀ+ε²)^{-1}B' of Hilbert-Schmidt norm ≤ √nκ/(2ε) ≤ K/(2ε), and N' is a linear image of standard Gaussians with norm ≤ √2. So for δ > 0: P(f > Ef+δS) ≤ e^{-c(δ,ε)S²}. For almost every ζ ∈ ℂ the singular value law of N'/√n-ζ converges, and its limit gives the logarithmic potential of the elliptic law at ζ (Naumov; Nguyen, O'Rourke, arXiv:1208.5883, proof of Theorem 1.5). Singular values are 1-Lipschitz in ζ, so the limit law exists for every ζ and depends continuously on it. Hence, for R = K√α, k/S → α,
 lim_S Ef/S = α·½∫log(s²+ε²)dν_R(s) ↓ α∫log|1-w|dm_R(w) =: αU_R as ε ↓ 0,
m_R uniform on the ellipse with half axes (1±γ)R. The potential identity ∫log s dν_R = ∫log|1-w|dm_R(w) holds at the point 1 itself: as functions of the point both sides are subharmonic (the left side is a decreasing limit, as ε ↓ 0, of limits of (2n)^{-1}log det(BB*+ε²)), and they agree almost everywhere. The limit is uniform in k ≥ S/5, since it holds along every sequence with k/S → α, and by Dini's theorem the limit ε ↓ 0 is uniform in α ∈ [1/5,1].
 U_R ≤ log R-½+1/(2qR²). (9)
Inside the ellipse the potential at real x is exactly log R-½+x²/(2qR²). Outside (x > qR) its derivative is 2/(x+√(x²-4γR²)) ≤ x/(qR²), with equality at x = qR, so (9) holds for all R. Hence for each δ > 0 there is ε with: for large S, all k ≥ S/5, outside an event of probability e^{-cS²},
 |det B'| ≤ exp(S(α log(K√α)-α/2+1/(2qK²)+δ)). (10)
The exceptional event adds to (6) at most the volume of {|z| ≤ √k/κ} (≤ e^{CS log S}) times E[e^f; f > Ef+δS] ≤ e^{CS-cS²}. This is negligible.

**Collecting.** Write dz = ω_{n-1}|z|^{n-1}d|z| dω, |z| = t√S/K, ω_{n-1} = 2π^{n/2}/Γ(n/2). The integral over ω gives Π_k(c). (2π)^{-n/2}ω_{n-1}(√S/K)^n ≤ e^{δS}(e/(αK²))^{αS/2}, and t^{n-1}(1+t²)^{-(n-1)/2} = (1-c²)^{(n-1)/2}. With (8), (10) the powers of α and K cancel:
 p_J ≤ e^{-cS²}+e^{3δS}∫_0^{√k}dt (1-c²)^{(n-1)/2}Π_k(c)e^{S/(2qK²)}·E_{a,b,ξ}[e^{-St²(1-Ka)²/(2K²)}Φ(-σ)^{S-k}1{σ ≥ h√αc}]. (11)

*The Gaussian part.* The exponent in (a,b,ξ) is -S/(2K²) times (1-A)²/q+(1-B)²/q+Y²+t²A², A = 1-Ka, B = 1-Kb, Y = Kξ, and (7) reads s := √αKσ/c = B-γt²A-√(1-γ²)tY. The minimum under this constraint is (Lagrange; checked symbolically in check.py)
 1/q-2c²s/q+s²c⁴(1+qt²)/q. (12)
A Gaussian integral of three variables, disintegrated along σ, has exactly this exponent, the total mass factor (1+qt²)^{-1/2} ≤ 1 and the density factor (S/(2πv))^{1/2}, 1/v = α ρ_c, ρ_c := c²/q+1-c² = 1-γc²/q ∈ [½, max(1,1/q)]. As c⁴(1+qt²)/q·K²α/c²/(K²) = αρ_c, the terms 1/(2qK²) cancel, and with (12)
 (11) expectation times e^{S/(2qK²)} ≤ C√S∫_{h√αc}^∞ exp(S[(1-α)log Φ(-σ)+σ√αc/(qK)-½ασ²ρ_c])dσ. (13)

*The orthant.* Let Q(a) = log Φ(a)+a²/2, I(c) = sup_a(ac-Q(a))-log 2 ≥ 0, Ī = min(I,1). For ε', δ > 0, S large, c ∈ (0,1-ε']:
 (1-c²)^{k/2}Π_k(c) ≤ e^{δS}2^{-k}e^{-kĪ(c)}. (14)
Proof. Π_k is nondecreasing in c. Let X ~ N(0,I_k), c_X = 1·X/(√k|X|), with density C_k(1-x²)^{(k-3)/2}, C_k ≥ c√k for k ≥ 4. For η' = ε'/k: P(X > 0, c_X ∈ [c,c+η']) ≥ cη'(1-c²)^{k/2}Π_k(c), as ((1-(c+η')²)/(1-c²))^{k/2} ≥ c > 0. X/|X| and |X| are independent, so the left side is ≤ C√k P(the same, |X|² ∈ [k,k+√k]). There |ΣX_i-kc| ≤ C√k. So for |a| ≤ a_*: it is ≤ C√k e^{-akc+C a_*√k}(E[1{X_1>0}e^{aX_1}])^k = C√k e^{Ca_*√k}e^{-k(ac-Q(a))}. sup over |a| ≤ a_* of ac-Q(a)-log 2 is ≥ Ī(c)-δ for a_* large, uniformly in c ∈ [0,1] (Dini, for increasing continuous functions with limit ≥ Ī). ∎
For c > 1-ε' use (1-c²)^{(n-1)/2} ≤ (2ε')^{(n-1)/2}: as α ≥ 1/5, ε' small makes this part ≤ e^{-S} after summation over J. Define for α ∈ [1/5,1], c ∈ [0,1], σ ≥ 0
 F(α,c,σ) = H(α)-α log 2-αĪ(c)+(1-α)log Φ(-σ)+σ√αc/(qK)-½ασ²ρ_c, H(α) = -α log α-(1-α)log(1-α).
F ≤ C+Cσ-ασ²/4, so ∫e^{SF}dσ ≤ e^{(S-1)sup F}·C. With C(S,k) ≤ e^{SH(α)}, for each δ > 0 and large S
 Σ_{k≥S/5}C(S,k)p_J ≤ e^{δS}exp(S·sup{F : α ∈ [1/5,1], c ∈ [0,1], σ ≥ h√αc})+e^{-cS}. (15)
(c in this e^{-cS} does not depend on h.)

## 4. The inequality for F
**Proposition 6.** Let F_0 be F with qK replaced by √2. Then F_0 ≤ 0 for σ ≥ 0, α ∈ [1/5,1], c ∈ [0,1], with equality only at α = ½, c = c_0 := √(2/π), σ = 0.

*Proof of Proposition 5 from it.* F = F_0-δ_Kσ√αc, δ_K = 1/√2-1/(qK) > 0. F_0 is upper semicontinuous and tends to -∞ as σ → ∞, uniformly. At the only zero αc² = 1/π. So there is m_0 > 0 with F_0 ≤ -m_0 whenever αc² ≤ 1/10. If αc² ≥ 1/10 and σ ≥ h√αc, then F ≤ -δ_Khαc² ≤ -δ_Kh/10. So the sup in (15) is ≤ -δ_Kh/10 for small h. Take δ = δ_Kh/20, c_2 = δ_K/20. ∎

*Proof of Proposition 6.* (log Φ(-σ))'' = -H_z(H_z-σ), H_z = φ(σ)/Φ(-σ) the hazard rate; it decreases in σ (convexity of the hazard rate) from -2/π. So log Φ(-σ) ≤ -log 2-c_0σ-σ²/π for σ ≥ 0, and
 F_0 ≤ -(log 2-H(α))-αĪ(c)+σd-σ²A ≤ -(log 2-H(α))-αĪ(c)+d_+²/(4A), (16)
 d = √(α/2)c-c_0(1-α), A = αρ_c/2+(1-α)/π. Always 4A ≥ 1.
Let y = c-c_0 ∈ [-0.798,0.2022]. *I(c) ≥ 1.07y²:* Q'(0) = c_0, and Q'' = 1+(log Φ)'' is increasing, Q''(0) = 1-2/π < 0.364, Q''(0.405) < 0.462. For y ≤ 0: I ≥ y²/(2·0.364). For y ≥ 0 take a = 2y ≤ 0.405: I ≥ 2y²-½·0.462·4y² ≥ 1.07y². As 1.07y² < 1, Ī satisfies this too.
Put p = c_0(√(α/2)-1+α), so d = p+√(α/2)y. With r = √α: p = c_0(r-1/√2)(r+√2), and x := α-½ = (r-1/√2)(r+1/√2). log 2-H(α) ≥ 2x².
(a) α ≤ ½. Then p ≤ 0, so d > 0 only if y > 0, and then d ≤ √(α/2)y, d²/(4A) ≤ αy²/2. (16) ≤ -2x²-½αy².
(b) α ≥ ½ and (y ≤ 0.1 or γ ≤ 0). Then ρ_c ≥ 0.5968 (1-c²γ/q ≥ 1-c²/2 for γ ∈ (0,1], c ≤ 0.898; ρ_c ≥ 1 for γ ≤ 0), so 4A ≥ 1.193. Minimize 1.07αy²-(p+√(α/2)y)²/(4A) over y ∈ ℝ: the minimum is -p²/(4A-1/2.14) ≥ -p²/0.725. And p² = (2/π)(r-1/√2)²(r+√2)², 2x² = 2(r-1/√2)²(r+1/√2)², 2(r+1/√2)²/(r+√2)² ≥ 8/9 for r ≥ 1/√2, (2/π)/(8/9) < 0.7163 < 0.725. So (16) < 0 if x ≠ 0. If x = 0, then p = 0 and (16) ≤ -½y²(1.07-1/(2·1.193)) < 0 for y ≠ 0.
(c) α ≥ ½, γ > 0, y ∈ [0.1,1-c_0]. This rectangle is away from the zero, and the lower bounds of I used there are < 1, so they hold for Ī. There (16) < 0 is proved by computer in exact rational arithmetic (sim/explosion_box_exact.py): 1376 boxes that tile the rectangle of (α,y), with ρ_c ≥ 1-c²/2, log 2-H(½+x) ≥ 2x²+4x⁴/3+32x⁶/15, I(c) ≥ ac-Q(a)-log 2 at a = 2.5y with a step bound of Q'', and rational enclosures of π and of square roots. The script also proves Q''(0.405) < 0.462. A second proof with interval arithmetic gives (16) ≤ -4.7·10^{-4} (sim/explosion_box_interval.py).
At (½,c_0) d = 0 and (16) before the maximization over σ is -σ²A, so σ = 0. ∎

For γ ≤ 0 the only number taken from the script is the bound Q''(0.405) < 0.462. For γ > 0 the proof also uses the boxes of (c).

## 5. A dichotomy for all positive starts at once
**Proposition 7.** Equal rates ρ ≥ 0, K > √2/(1+γ). E.l. for every start x(0) with all x_i(0) > 0: either the solution ends in finite time, or (σ = ∫_0^tθ ds → ∞ and) there are c > 0, a species i and σ_n → ∞ with
 ȳ_i(σ_n)·(-log y_i(σ_n))/σ_n ≥ c, ȳ(σ) = σ^{-1}∫_0^σy.
So a solution that lives for ever has a species whose mean share up to σ_n is ≥ some c' > 0 although its share at σ_n is ≤ e^{-c'σ_n}: epochs whose length grows in proportion to the elapsed logarithmic time. In particular no solution whose shares y_i are bounded below by a positive constant lives for ever, and the same holds if y converges.
*Proof.* θ_t ≥ -Cθ², so σ → ∞ if the solution is global. By (1) σ^{-1}log(y_i(σ)/y_i(0)) = (Mȳ)_i-Q̄, Q̄ = σ^{-1}∫_0^σQ. If the second alternative fails, all products tend to 0. Let (ȳ,Q̄) → (y^∞,Q^∞) along a sequence. As log y_i ≤ 0: (My^∞)_i ≤ Q^∞, with equality if y^∞_i > 0. So y^∞ is a Nash point of value Q^∞ ≥ μ/S. Hence liminf Q̄ ≥ μ/S, log θ = log θ(0)+ρt+σQ̄(σ) ≥ (μ/2S)σ-C, and t = ∫dσ/θ < ∞: the solution is not global. (If y converges, y → y^∞, a species with y^∞_i > 0 has bounded log y_i, and for the others ȳ_i → 0 while log y_i/σ is bounded.) ∎

## 6. The symmetric case γ = 1 (outside the range above): an open set of starts
**Proposition 8.** γ = 1, K > 1/√2, r ∈ [0,R_0]^S. E.l. there is a nonempty open set of positive starts whose solutions cease to exist in finite time.
*Proof.* M is symmetric. By Theorem 1 for γ = 1 e.l. the maximum of y·My on Δ, which is attained at a Nash point (Kuhn-Tucker conditions), is ≥ μ/S > 0. By continuity there are β > 0 and y ∈ Δ with all y_i > 0 and y·My ≥ 5β. Φ = r·x+½x·Mx has Φ' = Σx_ig_i² ≥ (θ')²/θ, g_i the growth rates, θ' = x·g = 2Φ-r·x. While Φ > 0, θ' > 0: (log(Φ/θ²))' ≥ θ'(θ'-2Φ)/(θΦ) ≥ -R_0θ'/Φ. Let x(0) = θ_0y; so Φ/θ² > 2β at the start. While Φ/θ² ≥ β: θ' ≥ 2βθ²-R_0θ > 0 for θ ≥ θ_0 large, and the total loss of log(Φ/θ²) is ≤ ∫R_0θ'/(βθ²)dt ≤ R_0/(βθ_0) < log 2. So θ' ≥ βθ² for ever: explosion. The conditions at the start are open. ∎

## 7. Scope
- The interactions have mean 0. A mean -m/S of all entries of the interaction matrix KG, diagonal included, replaces each value λ by λ-m/S. So with m > 0 the statements hold for m < μ (with μ-m in place of μ in Theorem 3), and for larger m nonzero uninvadable equilibria can exist.
- Theorems 1 to 3 and Corollary 4: K > √2/(1+γ) strictly. The starts depend on G. C, c not explicit (the limit of Ef/S has no rate here).
- Quoted: existence of symmetric Nash points (J. Nash, Ann. of Math. 54 (1951)); the stable manifold theorem; the convergence of singular value laws for elliptic Gaussian matrices with its potential; convexity of the normal hazard rate; the small-set estimate.
- Proposition 6 is computer assisted, in exact rational arithmetic. No statement rests on floating point numbers.
