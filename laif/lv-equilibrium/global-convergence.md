# Global convergence beyond the positive definite range, and the exact limit of logarithmic Lyapunov functions

## 0. Setting and statements

γ ∈ (-1,1), q = 1+γ ∈ (0,2), 0 < K < √2/q. G is the S x S centred Gaussian matrix with Var G_ij = 1/S, Cov(G_ij,G_ji) = γ/S (i ≠ j), Var G_ii = q/S.
Rates are r = 1. Dynamics: ẋ_i = x_i(1-x_i+K(Gx)_i). [UG] = [uniqueness-general.md](uniqueness-general.md), [LS] = [law-stability-general.md](law-stability-general.md). φ, Φ normal density and distribution function, g, n
independent N(0,1), y_± = max(±y,0). "E.l." (exponentially likely): the complement has probability ≤ Ce^{-cS}; C, c depend on (γ,K) only.

**Star** (r = 1). m_1 = E[X] and m_2 = E[X²] throughout. f_1(s) = E(g+s)_+ = sΦ(s)+φ(s), F(s) = E(g+s)_+² = Φ(s)+sf_1(s) for all real s; F' = 2f_1. u > 0 is the unique solution of √F(u)/(F(u)+γΦ(u)) = K. Put
 α = Φ(u), z = K√F(u), X = (g+u)_+/(uz), W = (g+u)_-/u. Then XW = 0, α = P(X>0), and
 m_1 = E[X] = f_1(u)/(uz), m_2 = E[X²] = F(u)/(uz)² = 1/(K²u²), z²-z+γK²α = 0.   (1)
By [LS, Theorem 1] X is the limit law of the coordinates of the unique uninvadable equilibrium x*. (z is z_*.)

**Threshold.** ω = ω(K) = 2qK²α. K_old = 1/√(2q) (positive definite range K < K_old).

**Lemma 0.** ω is strictly increasing in K ∈ (0,√2/q), from 0 to 2/q > 1. So there is exactly one K_loc = K_loc(γ) with ω(K_loc) = 1, i.e. 2(1+γ)K²α(K) = 1. K_old < K_loc < min(1/√q, √2/q).

*Proof.* K ↦ u is a decreasing bijection onto (0,∞) [UG, Lemma 5]. As a function of u, ω = 2qΦF/(F+γΦ)². Then
(log ω)' = φ/Φ+2f_1/F-2(2f_1+γφ)/(F+γΦ); multiplied by F+γΦ this is
 φF/Φ+γφ+2f_1+2γΦf_1/F-4f_1-2γφ = -(2f_1Φ-φF)(1/Φ-γ/F).
1/Φ > |γ|/F since F ≥ Φ. And 2f_1Φ-φF = f_1(2Φ-uφ)-φΦ ≥ φ(2Φ-uφ)-φΦ = φ(Φ-uφ) > 0 (f_1 ≥ φ, uφ < 1/4 < Φ). So ω decreases in u. At u = 0 it is 2q(1/4)/(q/2)² = 2/q; as u → ∞ it tends to 0.
At K_loc, 2qK² = 1/α ∈ (1,2) as 1/2 < α < 1. ∎

For y ∈ R^S and an uninvadable equilibrium x* let w = -(1-x*+KGx*) ≥ 0; w_i = 0 on A = supp x*, and define

  Q(y) = |y|²-K y·Gy+w·y.   (2)

For d ∈ (0,∞)^S let V_d(x) = Σ_i d_i(x_i-x*_i-x*_i log(x_i/x*_i)) (second and third terms absent if x*_i = 0), V = V_1.

**Theorem 1 (γ ≤ 0, whole range up to K_loc).** Let γ ∈ (-1,0] and K < K_loc(γ). There are C, c > 0 such that with probability ≥ 1-Ce^{-cS}: there is exactly one uninvadable equilibrium x*, and
 Q(y) ≥ c|y|² for all y ∈ R^S with y ≥ -x*.   (3)
Consequently (i) d/dt V(x(t)) ≤ -c|x(t)-x*|² along every solution in (0,∞)^S, and every solution with x(0) ∈ (0,∞)^S (all of them simultaneously, also starts depending on G) is global, bounded, and converges to x*.
(ii) (time uniform in S) For each C_0, ε there is T = T(ε,C_0,γ,K), not depending on S, such that for all starts with Σx_i(0) ≤ C_0S, Σ(log x_i(0))² ≤ C_0S:
 S^{-1}Σ|x_i(t)-x*_i| ≤ ε for ALL t ≥ T; ∫_T^∞|x(t)-x*|²dt ≤ εS; in particular |x(t)-x*| ≤ ε√S for all t ≥ T outside a set of times of measure ≤ ε, and for some t ≤ T+1.
This contains starts that are iid with E x_i(0) < ∞, E(log x_i(0))² < ∞, independent of G or not (with probability → 1).

**Theorem 2 (all γ ∈ (-1,1)).** The conclusions of Theorem 1 hold if K < K_loc(γ) and condition (E) holds:
 (ρ²+t²m_1)² > ρ²{ κ²α+q²t²(α-m_1²/m_2)+E[(κn-qt(1+W))_+²; X = 0] } for all (t,ρ) ∈ (R x [0,∞))\{0}, κ² = q(2-q)t²/u²+2qK²ρ². (E)
(E) holds on a neighbourhood of K_old(γ), for every γ ∈ (-1,1). So for each γ there is ε(γ) > 0 such that convergence of all positive starts holds with probability ≥ 1-Ce^{-cS} for K_old ≤ K < K_old+ε(γ).
A closed sufficient condition for (E): with ω' = 2qK², c_1 = q(2-q)/u², m_W = E[1+W; X=0] = 1-α+f_1(-u)/u,
 Δ = 2m_1-c_1-q²(E(1+W)²-m_1²/m_2), a = 1-ω'(1+α)/2, N = √(2/π) q m_W, b = Δ+(1-α)c_1/2-N√c_1, d = N√ω':
 a > 0, b > 0, d² < 4ab.   (E')

**Theorem 3 (criterion).** The conclusions of Theorem 1 hold if K < K_loc(γ) and (V) holds: 𝒟(t,ρ) > 0 for all t ≥ -1, ρ ≥ 0, (t,ρ) ≠ 0, with 𝒟 the explicit function (9).

**Theorem 4 (K_loc is the end for logarithmic Lyapunov functions, all γ).** Let γ ∈ (-1,1), K_loc < K < √2/q. With probability ≥ 1-Ce^{-cS} there is no d ∈ (0,∞)^S, even depending on G, for which V_d is nonincreasing along the
dynamics in some neighbourhood of x* in (0,∞)^A x {0}^{A^c} (nor in a neighbourhood of x* in [0,∞)^S).

**Theorem 5 (no diagonal scaling on R^S beyond K_old).** Let K > K_old(γ). E.l. there is no d ∈ (0,∞)^S with D(I-KG)+(I-KG)ᵀD ≥ 0, D = diag(d).

So for γ ≤ 0 and K ≠ K_loc: a function V_d that decreases near x* exists w.h.p. iff K < K_loc; and then d = 1 works globally.

**Numbers** (floating point evaluation, not interval arithmetic). γ: K_old, K_loc, K_unique = √2/q:
 -0.9: 2.2361, 2.7290, 14.14 | -0.5: 1.0000, 1.1355, 2.8284 | 0: 0.7071, 0.7908, 1.4142 | 0.5: 0.5774, 0.6556, 0.9428 | 0.9: 0.5130, 0.6261, 0.7443.
In general ω = 1 is F²-2ΦF+γ²Φ² = 0 with F ≥ Φ, so u at K_loc is the root of u²+uφ(u)/Φ(u) = √(1-γ²), and K_loc = (2(1+γ)Φ(u))^{-1/2}. For γ = 0, u = 0.840.
(E) on a grid holds up to K_E: γ = 0.1: 0.698; 0.3: 0.640; 0.5: 0.594; 0.7: 0.557; 0.9: 0.526. (E') up to 0.691, 0.631, 0.584, 0.546, 0.514.

## 1. From (3) to the dynamics

Let x* be the equilibrium, y = x-x*. As 1-x*+KGx* = -w, 1-x_i+K(Gx)_i = -w_i-y_i+K(Gy)_i. Along a solution in (0,∞)^S
 V̇ = Σ_i(x_i-x*_i)(1-x_i+K(Gx)_i) = -Q(y), and y ≥ -x*.   (4)
Assume (3) and ‖G‖ ≤ 5, |x*|² ≤ CS (e.l., [UG, Q1], [LS, Theorem 1]).

(i) V̇ ≤ -c|y|² ≤ 0. V ≥ 0 is coercive on (0,∞)^S (it tends to ∞ if some x_i → ∞), so x is bounded and global. ∫_0^∞|y|²dt ≤ V(x(0))/c < ∞ and ẏ is bounded, so y → 0.

(ii) *Start.* For i ∈ A the term of V(x(0)) is ≤ x_i(0)+x*_i(log_+x*_i+|log x_i(0)|); log_+x* ≤ x*. By Cauchy-Schwarz V(x(0)) ≤ C_1S. So ∫_0^∞|y|²dt ≤ C_1S/c.
*Upper bound of V.* Let h_i be the i-th term of V, ϱ = x_i/x*_i. If i ∉ A, h_i = |y_i|. If i ∈ A and ϱ ≥ 1/2, then log ϱ ≥ 1-1/ϱ gives h_i ≤ x*_i(ϱ-1)²/ϱ ≤ |y_i|, as |ϱ-1|/ϱ ≤ 1. If i ∈ A and ϱ < 1/2, then |y_i| ≥ x*_i/2 and
 h_i ≤ x*_i log(x*_i/x_i) ≤ 2|y_i|(x*_i+|log x_i(0)|+|L_i(t)|), L_i(t) = log x_i(t)-log x_i(0) = -∫_0^t((I-KG)y)_i ds.
Σ_{i∈A}L_i(t)² ≤ t∫_0^t|(I-KG)y|²ds ≤ CtS. By Cauchy-Schwarz V(x(t)) ≤ C|y(t)|√S(1+t)^{1/2}.
*Dyadic choice.* Let e_j = S^{-1}∫_{2^j}^{2^{j+1}}|y|²dt, j ≥ 0; Σe_j ≤ C_1/c. For J ≥ 1 some j ≤ J has e_j ≤ C_1/(cJ). There is t ∈ [2^j,2^{j+1}] with |y(t)|² ≤ Se_j2^{-j}. Then V(x(t)) ≤ CS√(e_j2^{-j}(1+2^{j+1})) ≤ C'S J^{-1/2}. V is nonincreasing, so
V(x(t)) ≤ C'SJ^{-1/2} for all t ≥ 2^{J+1}.
*Conclusion.* So for each δ there is T(δ) with V ≤ δS for t ≥ T. Then ∫_T^∞|y|² ≤ δS/c. For ϱ ≥ 1, ϱ-1-log ϱ ≥ (ϱ-1)²/(2ϱ) (equality at 1, and the derivatives satisfy 1-1/ϱ ≥ (1-ϱ^{-2})/2); for ϱ ≤ 1 it is ≥ (1-ϱ)²/2. So h_i ≥ y_i²/(2max(x_i,x*_i))
(also for i ∉ A), and with s = Σ|y_i|: s² ≤ 2V·Σmax(x_i,x*_i) ≤ 2V(s+Σx*_i) ≤ 2δS(s+CS), so s ≤ C√δ S for δ ≤ 1. Take δ small. ∎

(The bound |y(t)| ≤ ε√S is not claimed for every t ≥ T. For fixed S it holds for t ≥ T(S) by (i).)

It remains to prove (3).

## 2. Passing to a conditioned matrix

For (x,w) ∈ ([0,∞)^S)² with x_iw_i = 0, x ≠ 0, let P_{x,w} be the law of G conditioned on KGx = x-1-w. If x is a solution of x = (1+KGx)_+ and w = -(1-x+KGx), then x_iw_i = 0 and KGx = x-1-w.
Let 𝒩_ε be the set of (x,w), x_iw_i = 0, with W_2(S^{-1}Σδ_{(x_i,w_i)}, law(X,W)) ≤ ε, ||A|/S-α| ≤ ε, A = supp x, and w_i > 0 off A.

**Lemma 1.** (a) For each ε it is e.l. that the solution x* has (x*,w) ∈ 𝒩_ε. (b) For all C_1,c_1 > 0 there is ε_0 > 0: if 0 < ε ≤ ε_0 and 𝖡 is a measurable (Borel) set of triples with P_{x,w}((G,x,w) ∈ 𝖡) ≤ C_1e^{-c_1S} for all (x,w) ∈ 𝒩_ε, then P((G,x*,w) ∈ 𝖡) ≤ Ce^{-cS}.

*Proof.* Fix A, |A| = k ≥ 2 and M_A = I-KG_AA. A solution with support A is x_A = M_A^{-1}1_A > 0 with v_i := 1+K(Gx)_i ≤ 0 off A, w = -v. By the formula used in [LS, Section 10] and independence of (G_ij)_{i∉A,j∈A} and G_AA, for F ≥ 0
 E[Σ_{sol. with support A}F(G,x,w)] = ∫_{x>0}p_{M_Ax}(1_A) E_v{ 1{v ≤ 0} E[F |det M_A| | M_Ax = 1_A, v] }dx,   (5)
where v = (v_i)_{i∉A} has iid coordinates N(1,K²|x|²/S), independent of G_AA; given M_Ax = 1_A and v, G has the law P_{x,w}, w = -v.
(a) By [LS, Theorem 1] it is e.l. that the empirical law of x* is ε'-close to the law of X in W_2, and |A|/S and √S/(K|x*|) are ε'-close to α and u. By [LS, Lemma 2] the expected number of solutions with (|A|/S,√S/(K|x|),a,m) ϱ-close to the star
(and τ > τ_m) is ≤ C_ηe^{ηS}, ϱ = ϱ(η); all others have expected number ≤ Ce^{-cS} [LS, Lemma 1]. By (5) with F depending on x and w only, given A, x and v ≤ 0 the w_i, i ∉ A, are iid with the law of (g+u')_-/u' given g+u' < 0, u' = √S/(K|x|) near u, independent of G_AA. These laws have
uniformly Gaussian tails, so by Hoeffding's inequality for finitely many bounded Lipschitz functions and Bernstein's inequality for the squares, the probability that their empirical law is not ε'-close in W_2 to the law of W given W > 0 is ≤ Ce^{-c(ε')S}
(W_2-closeness follows from finitely many bounded Lipschitz test functions and the second moment, as in [LS, Lemma 7]). Take η < c(ε')/2. As x_iw_i = 0, the empirical law of (x_i,w_i) is the mixture of the two parts with weights |A|/S, 1-|A|/S. This gives (a).
(b) For (x,w) ∈ 𝒩_ε the numbers k/S, u' = √S/(K|x|), a = Σx_i/|x|² and k/|x|² are close to their star values for ε small, so (k,a,τ) ∈ 𝒢 of [LS, Section 7], and the estimates in the proof of [LS, Lemma 16] apply: with Q_δ = (1/2)log det(M_AM_Aᵀ+δ²I)
 |det M_A| ≤ e^{Q_δ}, E[e^{2Q_δ} | M_Ax=1_A] ≤ C_δe^{2m_δ}, E[|det M_A| | M_Ax=1_A] ≥ (1/2)exp(m_δ-C_δ-Sδ²/(2κ_2²)), m_δ = E[Q_δ | M_Ax=1_A].
G_AA is independent of v. By Cauchy-Schwarz E[1_𝖡|det M_A| | M_Ax=1_A,v] ≤ (C_δe^{2m_δ})^{1/2}(C_1e^{-c_1S})^{1/2} ≤ Ce^{-c_1S/4}E[|det M_A| | M_Ax=1_A], if δ²/(2κ_2²) = c_1/4 (δ fixed).
Insert this in (5) with F = 1_𝖡1_{𝒩_ε}: the sum over A of the expectations is ≤ Ce^{-c_1S/4} times the expected number of solutions with (x,w) ∈ 𝒩_ε, which is ≤ Ce^{ηS}+Ce^{-cS} with η = c_1/8, for ε small. With (a) and uniqueness of the solution the claim follows. Supports with |A| ≤ 1 are excluded as in [LS, Section 1]. ∎

**Lemma 2 (the form under P_{x,w}).** Let e = x/|x|. Under P_{x,w} there are a standard Gaussian vector ζ in R^S and an elliptic matrix G' (law of G), independent, such that for all t ∈ R and p ⊥ x, with y = tx+p,
 Q(y) = |p|²+t²Σx_i+w·p+qt p·(1+w)-N(p), N(p) = tK√(1-γ²)|x| ζ·p/√S+K p·G'p.   (6)

*Proof.* For p ⊥ e, Ge, and e·Gp, p·Gp are jointly Gaussian. For a vector b, Cov(b·Ge,e·Gp) = S^{-1}[(b·e)(e·p)+γ(b·p)|e|²] = γ(b·p)/S; Cov(b·Ge,p·Gp') = 0 = Cov(e·Gp,p'·Gp'') for p,p',p'' ⊥ e, as each term has a factor e·p. So given Ge = η, e·Gp = γp·η+√(1-γ²)ζ·p/√S and
p·Gp' is independent, with the law for G. (Cov(e·Gp,e·Gp') = S^{-1}(p·p') , minus γ²(p·p')/S from the regression on Ge restricted to e^⊥.) With KGx = x-1-w and x·w = 0, x·p = 0:
 K y·Gy = t y·KGx+tK|x| e·Gp+K p·Gp = t y·(x-1-w)+tγp·(x-1-w)+N(p) = t²|x|²-t²Σx_i-t(1+γ)p·(1+w)+N(p).
Subtract from |y|²+w·y = t²|x|²+|p|²+w·p. ∎

**Lemma 3 (Gaussian comparison).** Let 𝒯 ⊂ {p: p ⊥ x, |p| = ρ√S} be compact and b ∈ R^S. Under P_{x,w}, with n a standard Gaussian vector in R^S and κ_x² = K²(1-γ²)t²|x|²/S+2qK²ρ²,
 E sup_{p∈𝒯}S^{-1}(N(p)-b·p) ≤ E sup_{p∈𝒯}S^{-1}(κ_xn·p-b·p),
and the left supremum deviates from its mean by more than η with probability ≤ 2exp(-c η²S/(ρ²(t²|x|²/S+ρ²))).

*Proof.* The Sudakov-Fernique inequality in the form with a common mean (R. A. Vitale 2000): if (Z_p), (Z'_p) are a.s. bounded, continuous Gaussian processes on a compact set with E Z_p = E Z'_p and E(Z_p-Z_{p'})² ≤ E(Z'_p-Z'_{p'})², then E sup Z ≤ E sup Z'.
E(p·G'p)(p'·G'p') = q(p·p')²/S. So the increments of the second part of S^{-1}N are
 K²qS^{-3}(2ρ⁴S²-2(p·p')²) = 2K²qS^{-3}(ρ²S-p·p')(ρ²S+p·p') ≤ 4K²qρ²S^{-2}(ρ²S-p·p') = 2qK²ρ²|p-p'|²/S²,
the increments of √(2q)Kρ n·p/S. The ζ part is equal in both processes. For the concentration: G' = c_1Γ+c_2Γᵀ with Γ standard Gaussian/√S, c_1²+c_2² = 1; so S^{-1}N(p) is a Lipschitz function of the Gaussians with constant ≤ C(ρ²+ρ|t||x|/√S)/√S, and so is the supremum. ∎

## 3. Theorem 3: the criterion

For μ > 0, λ ∈ R, t ≥ -1, ρ ≥ 0, L ≥ 0, κ² = q(2-q)t²/u²+2qK²ρ² put for a ≥ 0, b ≥ 0
 H(a,b) = H_{μ,λ,t,ρ,L}(a,b) = E_n sup_{P ≥ -La}(BP-μP²/2), B = κn-b-qt(1+b)-λa.   (8)
It is jointly continuous in all variables, and |H| ≤ C(1+a²+b²) locally uniformly in the parameters. Let
 𝒟(t,ρ) = sup_{μ>0,λ∈R} 𝒟_{μ,λ}(t,ρ), 𝒟_{μ,λ}(t,ρ) = ρ²+t²m_1-μρ²/2-E H_{μ,λ,t,ρ,1+t}(X,W).   (9)
As μ → ∞, E H → 0 for ρ = 0, so 𝒟(t,0) ≥ t²m_1.

**Three regions.** By Lemma 1 it is enough to find, for (x,w) ∈ 𝒩_ε with ε small, that P_{x,w}(Q(y) < c|y|² for some y ≥ -x) ≤ Ce^{-cS}. Under P_{x,w} e.l. ‖G‖ ≤ C (by Lemma 2 and |Ge| ≤ C), and |x|,|w| ≤ C√S. Let 0 < δ < R, to be chosen.

*(I) |y| ≥ R√S.* First, for the unconditioned G: K < 1/√q by Lemma 0, and e.l. v·(I-KG)v ≥ c'|v|² for all v ∈ [0,∞)^S: by the argument of Lemma 3 for |v| = √S, v ≥ 0 without conditioning, E sup K v·Gv/S ≤ √(2q)K E|n_+|/√S ≤ √(2q)K(1/2)^{1/2} = K√q < 1. Now let x* be the
solution and y = v-x*, v ≥ 0. e.l. Q(y) ≥ v·(I-KG)v-C√S|v|-CS ≥ c'|v|²-C√S|v|-CS ≥ (c'/2)|y|² if |y| ≥ R√S with R = R(γ,K) large. (This region needs no conditioning.)

*(II) |y| ≤ δ√S.* y ≥ -x implies y ∈ 𝒴_0 = {y: y_i ≥ 0 off A}. If y ∈ 𝒴_0\{0} and r ≥ 1, then ry ∈ 𝒴_0 and w·y ≥ 0, so
 Q(y)/|y|² = [|y|²-Ky·Gy]/|y|²+w·y/|y|² ≥ Q(ry)/|ry|².   (10)
So it is enough that Q(y) ≥ cδ²S for y ∈ 𝒴_0, |y| = δ√S. This is done in Step (IIa).

*(III) δ√S ≤ |y| ≤ R√S, y ≥ -x.*

**Cells.** Write y = tx+p, p ⊥ x. y ≥ -x gives x·(y+x) ≥ 0, i.e. t ≥ -1, and p ≥ -(1+t)x (off A: p_i = y_i ≥ 0). |y|² = t²|x|²+|p|². In (III) (t,|p|/√S) lies in a compact set; with a mesh ϑ > 0 let t ∈ [t_j,t_j+ϑ], t_j ≥ -1, |p|/√S ∈ [ρ_j,ρ_j+ϑ].
Put p̂ = p·ρ_j√S/|p| (p̂ = 0 if ρ_j = 0 or p = 0; if p = 0 then ρ_j = 0). The factor is ≤ 1, so p̂ ≥ -(1+t_j+ϑ)x, p̂ ⊥ x, |p̂| = ρ_j√S. For ŷ = t_jx+p̂, |ŷ-y| ≤ Cϑ√S, so e.l. |Q(ŷ)-Q(y)| ≤ C(R)ϑS for all these y at once. So it suffices that for the finitely many (t_j,ρ_j)
 e.l. Q(ŷ) ≥ c_δS for all ŷ = t_jx+p̂, p̂ ∈ 𝒯_j = {p ⊥ x, |p| = ρ_j√S, p ≥ -(1+t_j+ϑ)x}, with c_δ independent of ϑ,   (11)
and then ϑ is taken small. By (6), Lemma 3 with b = w+qt(1+w), and since for p ∈ 𝒯_j and any μ, λ (p ⊥ x, |p|² = ρ_j²S)
 S^{-1}(κ_xn·p-b·p) = S^{-1}Σ_i[(κ_xn_i-b_i-λx_i)p_i-μp_i²/2]+μρ_j²/2,
we get e.l., for each η > 0, for all p̂ ∈ 𝒯_j
 S^{-1}Q(ŷ) ≥ ρ_j²+t_j²S^{-1}Σx_i-μρ_j²/2-S^{-1}Σ_iH^{(κ_x)}_{μ,λ,t_j,ρ_j,1+t_j+ϑ}(x_i,w_i)-η.   (12)
For (x,w) ∈ 𝒩_ε, |x|²/S → m_2 = 1/(K²u²) as ε → 0, so κ_x → κ, and the right side converges to 𝒟_{μ,λ}(t_j,ρ_j)-(error → 0 as ε,ϑ → 0)-η, uniformly for (t,ρ) in compact sets and fixed (μ,λ) (continuity and quadratic growth of H, W_2-convergence).
𝒟_{μ,λ} is continuous in (t,ρ). Under (V), by compactness of {t ≥ -1, ρ ≥ 0, δ²/2 ≤ t²m_2+ρ² ≤ 2R²}, finitely many (μ,λ) suffice to have max_l𝒟_{μ_l,λ_l} ≥ 2c_δ > 0 on this set. This proves (11), for ε, ϑ, η small, and region (III).

**Step (IIa).** Same cells for y ∈ 𝒴_0, |y| = δ√S: now t ∈ R, |t| ≤ Cδ, ρ ≤ δ, and p is free on A, p ≥ 0 off A (p̂ has the same property). Take μ = 1, λ = -qtl. For i ∈ A sup_P gives B²/2, for i ∉ A B_+²/2. These sums converge under 𝒩_ε (|A|/S → α, S^{-1}Σx_i, S^{-1}Σx_i² converge). So the limit of the lower bound is
 (1/2){2ρ²+2t²m_1-ρ²-E[(κn-qt+qtlX)²; X>0]-E[(κn-W-qt(1+W))_+²; X=0]}
 = (1/2){(1-ω)ρ²+t²b(l)-off}, b(l) = 2m_1-αq(2-q)/u²-q²E[(1-lX)²; X>0], off = E[(κn-W-qt(1+W))_+²; X=0],   (13)
because κ²α = ωρ²+αq(2-q)t²/u². By Lemma 4 below b(z-1/q) > 0 for K < K_loc. And κ+|t| ≤ C_2δ, so for q|t| ≤ 1/2 off ≤ E[(C_2δ(1+|n|)-W/2)_+²; X=0] ≤ C_2²δ²E[(1+|n|)²1{0<W ≤ 2C_2δ(1+|n|)}] = o(δ²), as W has a bounded density on (0,∞).
Since t²m_2+ρ² = δ² (up to the cell size), (13) is ≥ c_4δ²-o(δ²). Choose δ so small that this is ≥ (c_4/2)δ², then ε, ϑ, η small. ∎ (Theorem 3, with Section 1.)

**Lemma 4 (identity).** For all γ ∈ (-1,1), K < √2/q, and b(l) from (13)
 M := b(z-1/q) = (2αq/u²)(1/ω-1)+q²φ(u)/u.   (14)
So M ≥ q²φ(u)/u > 0 for K ≤ K_loc.

*Proof.* K² = ω/(2qα). By (1): z² = K²F = ωF/(2qα); 2qz² = 2qz+(1-q)ω (as γ = q-1); hence (1-q)/z = 2q(z-1)/ω. Let E_0 = zm_1 = f_1/u = α+φ/u. F = α+uf_1 = α+u²E_0, so u²E_0/α = 2qz²/ω-1 = 2qz/ω-q = q(2z/ω-1). m_2 = F/(u²z²) = 2qα/(ωu²). E[(1-lX)²;X>0] = α-2lm_1+l²m_2.
With l = z-1/q, multiply b(l) by u²/(αq):
 2m_1 ↦ (2/z)(2z/ω-1) = 4/ω-2/z; -αq(2-q)/u² ↦ -(2-q); -q²α ↦ -qu²;
 2q²lm_1 ↦ 2q²·(q(z-1/q)/z)(2z/ω-1)/q = 2(q²-q/z)(2z/ω-1) = 4q²z/ω-2q²-4q/ω+2q/z;
 -q²l²m_2 ↦ -(2/ω)(qz-1)² = -(2/ω)(q²z²-2qz+1).
The sum is 2/ω-2(1-q)/z+4q²z/ω-2q²-4q/ω-2+q-qu²-2q²z²/ω+4qz/ω. Insert 2(1-q)/z = 4q(z-1)/ω and 2q²z² = q(2qz+(1-q)ω):
 = 2/ω-2+2q²z/ω-q²-qu² = 2(1/ω-1)+q[q(2z/ω-1)-u²] = 2(1/ω-1)+qu²(E_0/α-1) = 2(1/ω-1)+quφ/α. Multiply by αq/u². ∎

## 4. Theorem 1: (V) holds for γ ≤ 0, K_old ≤ K < K_loc

For K < K_old the symmetric part of I-KG is ≥ cI e.l. and (3) is immediate from w·y ≥ 0. Let γ ≤ 0, i.e. q ≤ 1, and K_old ≤ K < K_loc, i.e. α ≤ ω < 1. As in (13), but with the constraint P ≥ -(1+t)X on {X>0}: for μ = 1, λ = -qtl,
sup_{P≥-c}(BP-P²/2) = B²/2-((-B-c)_+)²/2 for c ≥ 0. So, with t' = qt and n replaced by -n in the last term,
 2𝒟_{1,λ}(t,ρ) = (1-ω)ρ²+t²b(l)-off+loss,   (15)
 off = E[(κn-t'-(1+t')W)_+²; X=0], loss = E[(κn+t'(1-lX)-(1+t)X)_+²; X>0].
With |g+u| = h, on {X=0} W = h/u, on {X>0} X = h/(uz):
 off = ∫_0^∞φ(h+u)E(a_O)_+²dh, a_O = κn-t'-(1+t')h/u, loss = ∫_0^∞φ(h-u)E(a_L)_+²dh, a_L = κn+t'-[t'l+1+t]h/(uz).

**Facts.** (F1) z ≥ 1, as z²-z = -γK²α ≥ 0. (F2) qz ≤ 1: v = qz is the positive root of 2v²-2qv-q(1-q)ω = 0, and at v = 1 the left side is ≥ 2-2q-q(1-q) = (1-q)(2-q) ≥ 0. (F3) u ≤ 1.035. *Proof.* From the proof of Lemma 4 u²+uφ/α = u²E_0/α = 2qz/ω-q, and 2qz = q+√(q²+2q(1-q)ω). With ξ = 1/ω ∈ [1,1/α],
this is qξ-q+√(q²ξ²+2q(1-q)ξ), increasing in ξ, and increasing in q ∈ (0,1] (ξ-1 ≥ 0; the q-derivative of the radicand is 2ξ(qξ+1-2q) ≥ 2ξ(1-q) ≥ 0). So it is ≤ its value 2/α-1 at ξ = 1/α, q = 1. Hence F(u) = u²Φ+Φ+uφ ≤ 2, and F(1.035) = 2.0015… > 2, F increasing. ∎
(F4) With ψ = f_1(u)/F(u): ψ ≥ u/2. *Proof.* F = Φ+uf_1, uF = uΦ+u²f_1 ≤ (1+u²)f_1 ≤ 2f_1 for u ≤ 1. For 1 < u ≤ 1.035: f_1(u) ≥ f_1(1) > 1.083, uF ≤ 1.035·F(1.035) < 2.08 < 2f_1. ∎

**Case t ≥ 0.** l = z-1/q. Then t'l = qtz-t, a_L = κn+t'-(1/z+t')h/u ≥ a_O by (F1), and φ(h-u) ≥ φ(h+u). So loss ≥ off and 2𝒟 ≥ (1-ω)ρ²+t²M > 0 for (t,ρ) ≠ 0.

**Case -1 ≤ t < 0.** Let s = -t, s' = qs ∈ (0,1], and l = z-1/q+θ, θ = m_1/m_2. b is a quadratic polynomial, and with l_0 = z-1/q ≤ 0 (F2)
 b(l_0+θ) = M+q²(2θm_1-2θl_0m_2-θ²m_2) ≥ M+q²m_1²/m_2 ≥ q²(φ(u)/u+f_1(u)²/F(u)).   (16)
Here a_O = κn+s'-(1-s')h/u, and a_L = κn-s'+s'lX-(1-s)X with s'l_0X = (s'z-s)X, s'θX = s'ψh (as θX = f_1uz/F·h/(uz)), so
 a_L = κn-s'-(1/z-s')h/u+s'ψh ≥ κn-s'-(1-s')h/u+s'ψh.
Put k = κ/s', σ = (1-s')/(s'u) ≥ 0, β = kn-σh. Then a_O = s'(β+1), a_L ≥ s'(β-1+ψh), and φ(h±u) = φ(u)e^{-h²/2}e^{∓uh}. So off-loss ≤ s'²φ(u)I,
 I = ∫_0^∞e^{-h²/2}E Z dh, Z = e^{-uh}(β+1)_+²-e^{uh}(β-1+ψh)_+².   (17)
Also k² ≥ q(2-q)/(q²u²) = (2-q)/(qu²) ≥ 1/u².   (18)

**Lemma 5.** I ≤ 1/u+(Φ(-u)/φ(u))(1/2+u/(3√(2π))).

*Proof.* Let Z_0 = 4β_+-2uhβ_+².
*Step 1: Z ≤ Z_0+e^{-uh}1{β ≥ 0}+e^{-uh}(1+β)_+²1{β<0}.* Write y = uh.
 - β < 0: Z_0 = 0, drop the second term of Z.
 - β ≥ 0, β-1+ψh > 0: with η = 1-ψh, Z = -2sinh(y)β²+2β(e^{-y}+ηe^y)+e^{-y}-η²e^y. As sinh y ≥ y, Z-Z_0 ≤ 2β(2cosh y-2-ψhe^y)+e^{-y}. By the power series 2cosh y-2 ≤ y sinh y ≤ ye^y/2, and ψh ≥ y/2 by (F4). So Z-Z_0 ≤ e^{-y}.
 - β ≥ 0, β ≤ 1-ψh: then β ≤ 1-y/2, so y ≤ 2. Z-Z_0 = e^{-y}(1+β)²-4β+2yβ² = e^{-y}(1-β)²-4β(1-e^{-y})+2yβ². As 1-e^{-y} ≥ y-y²/2 = y(1-y/2) ≥ yβ, we have 4β(1-e^{-y}) ≥ 4yβ² ≥ 2yβ². So Z-Z_0 ≤ e^{-y}(1-β)² ≤ e^{-y}.
*Step 2: ∫_0^∞e^{-h²/2}E Z_0dh ≤ 1/u.* Let m be N(0,1) independent of n. The integral is √(2π)E[(4(kn-σm)_+-2um(kn-σm)_+²)1{m>0}]. In polar coordinates n = r cos θ, m = r sin θ, with T = √(k²+σ²), k = T sin ϕ, σ = T cos ϕ, ϕ ∈ (0,π/2]: kn-σm = Tr sin(ϕ-θ), positive with m > 0 iff θ ∈ (0,ϕ).
The angle is uniform with density 1/(2π), independent of r, E r = √(π/2), E r³ = 3√(π/2). ∫_0^ϕsin(ϕ-θ)dθ = 1-cos ϕ, ∫_0^ϕsin θ sin²(ϕ-θ)dθ = (1-cos ϕ)²/3 (substitute; both sides vanish at ϕ = 0, and the convolution J = sin * sin² solves J''+J = sin²ϕ, J(0) = J'(0) = 0, as does (1-cos ϕ)²/3). So the integral equals
 √(2π)√(π/2)(2π)^{-1}[4T(1-cos ϕ)-2u·3T²(1-cos ϕ)²/3] = 2Y-uY² ≤ 1/u, Y = T(1-cos ϕ) = T-σ.
*Step 3: the rest.* P(β ≥ 0) ≤ 1/2 as σh ≥ 0. β has a density ≤ 1/(k√(2π)), so E[(1+β)_+²; β<0] ≤ 1/(3k√(2π)) ≤ u/(3√(2π)) by (18). And ∫_0^∞e^{-h²/2-uh}dh = Φ(-u)/φ(u). ∎

By (15), (16), (17) and Lemma 5
 2𝒟 ≥ (1-ω)ρ²+s²q²·gap(u), gap(u) = f_1(u)²/F(u)-Φ(-u)(1/2+u/(3√(2π))).
f_1²/F is nondecreasing: (log)' = 2Φ/f_1-2f_1/F ≥ 0, as f_1² ≤ ΦF by Cauchy-Schwarz. Φ(-u)(1/2+u/(3√(2π))) is decreasing on [0,∞): its derivative is Φ(-u)/(3√(2π))-φ(u)(1/2+u/(3√(2π))), and Φ(-u) ≤ √(π/2)φ(u) gives Φ(-u)/(3√(2π)) ≤ φ(u)/6. At u = 0 the values are φ(0)²/(1/2) = 1/π > 0.318 and 1/4. So gap ≥ 1/π-1/4 > 0.
Hence 𝒟(t,ρ) > 0 for all (t,ρ) ≠ 0, t ≥ -1. This is (V), and Theorem 1 follows from Theorem 3. ∎

## 5. Theorem 2

*(E) implies (3).* Region (I) is as before. For all other y ≥ -x we have y ∈ 𝒴_0 (a cone), and w·y ≥ 0, so it suffices that y·(I-KG)y ≥ c|y|² for y ∈ 𝒴_0, |y| = √S (this covers every scale, including (I)). In (6) without the term w·p = w·y, for |p| = ρ√S, p ≥ 0 off A,
Lemma 3 with b = qt(1+w) and p·x = 0 give for the mean of the supremum the bound ρ(S^{-1}E|B̄|²)^{1/2}, B̄_i = κ_xn_i-qt(1-θx_i) on A, (κ_xn_i-qt(1+w_i))_+ off A. For (x,w) → star, S^{-1}E|B̄|² tends to κ²α+q²t²E[(1-θX)²;X>0]+E[(κn-qt(1+W))_+²;X=0], and E[(1-θX)²;X>0] = α-m_1²/m_2. So by (E) and compactness
of {t²m_2+ρ² = 1} the limit of the lower bound for S^{-1}y·(I-KG)y is ≥ c > 0. Cells and Lemma 1 as in Section 3.

*(E) near K_old.* Both sides of (E) are continuous in K and homogeneous of degree 4 in (t,ρ), so it is enough to prove (E) at K = K_old. Let B = κn-qt(1+W-θX). E B² = κ²+q²t²V_0, V_0 = E(1+W-θX)² = E(1+W)²-m_1²/m_2 (as XW = 0). The brace in (E) is E B²-E[B_-²;X=0]. So (E) says
 (1-2qK²)ρ⁴+ρ²t²Δ+t⁴m_1²+ρ²E[B_-²;X=0] > 0, Δ = 2m_1-q(2-q)/u²-q²V_0.   (19)
At K_old 2qK² = 1, i.e. ω = α, and Δ has a closed form.

**Lemma 6.** At K = K_old: Δ = (q/(2u²))(2-α/z)² = u²m_1²/(2q) > 0.

*Proof.* Let E_0 = f_1(u)/u = zm_1. As E(g+u)_- = f_1(u)-u and E(g+u)_-² = 1+u²-F, with F = α+u²E_0,
 E(1+W)² = 1+2(E_0-1)+(1+u²-F)/u² = E_0+(1-α)/u². And m_1²/m_2 = f_1²/F = u²E_0²/F.
From the proof of Lemma 4 with ω = α: F = 2qz², u²E_0 = q(2z-α), 2qz² = 2qz+(1-q)α. So
 u²Δ = 2q(2z-α)/z-q(2-q)-q²[q(2z-α)+1-α-q(2z-α)²/(2z²)].
Put a = α/z; then z = 1+(1-q)a/(2q) and α = az. Dividing by q,
 u²Δ/q = 2+2q²-2a-2q²z+(q²+q)az-2q²a+q²a²/2.
Insert z: -2q²z = -2q²-q(1-q)a and (q²+q)az = (q²+q)a+(1-q²)a²/2. The coefficient of a is -2-q+q²+q²+q-2q² = -2, that of a² is (1-q²)/2+q²/2 = 1/2, the constant is 2. So u²Δ/q = 2-2a+a²/2 = (2-a)²/2. Finally q(2-a) = u²E_0/z = u²m_1 > 0. ∎

So at K_old the left side of (19) is ρ²t²Δ+t⁴m_1²+ρ²E[B_-²;X=0]. It is > 0 if t ≠ 0. If t = 0, ρ > 0, then B = κn on {X=0} and E[B_-²;X=0] = (1-α)κ²/2 > 0. This proves (E) at K_old, and near K_old by continuity and compactness. Also K_old < K_loc.
Here K < K_loc is not even needed for (3): (E) alone gives y·(I-KG)y ≥ c|y|² on 𝒴_0. ∎

*(E') implies (E).* κ² = ω'ρ²+c_1t². For t ≥ 0, B ≤ κn on {X=0}, so E[B_-²;X=0] ≥ (1-α)κ²/2. For t < 0, on {X=0} B = κn+c, c = q|t|(1+W) ≥ 0, and E_n(κn+c)_-² = κ²F(-c/κ) ≥ κ²(1/2-√(2/π)c/κ), as F is convex with F'(0) = 2φ(0) = √(2/π). So in both cases
 E[B_-²;X=0] ≥ (1-α)κ²/2-N|t|κ, κ ≤ √ω'ρ+√c_1|t|.
Hence the left side of (19) divided by ρ² is ≥ aρ²-d|t|ρ+bt², which is > 0 under (E'); for ρ = 0 (E) reads t⁴m_1² > 0. ∎

## 6. Theorems 4 and 5: the obstruction

**Duality.** Let M be a real k x k matrix. If there is a symmetric positive semidefinite 𝖷 with (M𝖷)_ii < 0 for all i, then there is no diagonal D = diag(d), d ∈ [0,∞)^k \ {0}, with DM+MᵀD ≥ 0: otherwise 0 ≤ tr((DM+MᵀD)𝖷) = 2Σd_i(M𝖷)_ii < 0.

**Lemma 7.** Let κ_0 > 0, k/S → α' with K√(2qα') ≥ 1+κ_0. Let G_k be elliptic of size k (variance scale 1/S), and let ω̄,ē ∈ R^k be orthonormal with max_i(ω̄_i²+ē_i²) ≤ 1/4, h ~ N(0,I_k/S) independent of G_k, P = I-ω̄ω̄ᵀ, and a', τ', τ'' real. For
 M = P+a'ω̄ω̄ᵀ+τ'ēω̄ᵀ+τ''ω̄ēᵀ-K(PG_kP+√(1-γ²)ω̄hᵀP)
it is e.l. (uniformly) that some 𝖷 ≥ 0 has (M𝖷)_ii < 0 for all i. The same holds for M = I-KG_k.

*Proof.* Condition on h and let 𝖫 be the orthogonal complement of span(ω̄,ē,h), ℓ = k-3, P_𝖫 its projector, Π = P-P_𝖫 (rank 2). (For M = I-KG_k take 𝖫 = R^k, Π = 0, and the argument simplifies.) For the unit vector ĥ along h-(ω̄·h)ω̄-(ē·h)ē, ĥ_i² ≤ 1/4 for all i e.l., since e.l. |h|² is bounded below and |ω̄·h|, |ē·h|, max_i|h_i| are small. So |P_𝖫e_i|² ≥ 1/2 for all i. Write G_k = 𝖧+𝖠, 𝖧 symmetric, 𝖠 antisymmetric; for Gaussian G_k they are independent (Cov(G_ij+G_ji,G_ij-G_ji) = 0). Let r = ⌈ε_1S⌉ and let 𝖷 be the projector on the span of the top r eigenvectors of P_𝖫𝖧P_𝖫 as an operator on 𝖫.
Then 𝖷ω̄ = 𝖷ē = 𝖷h = 0, so M𝖷 = 𝖷-KPG_k𝖷 = 𝖷-K(P_𝖫𝖧𝖷+P_𝖫𝖠𝖷+ΠG_k𝖷).
- *Size of 𝖷_ii.* P_𝖫𝖧P_𝖫 is orthogonally invariant on 𝖫, so 𝖷 is the projector on a uniformly distributed r-dimensional subspace, 𝖷_ii = |𝖷e_i|² = |P_𝖫e_i|²·(squared norm of the projection of a fixed unit vector). So P(𝖷_ii < r/(4k)) ≤ Ce^{-cr} ≤ Ce^{-c(ε_1)S}, and e.l. 𝖷_ii ≥ ε_1/4 for all i.
- *Symmetric part.* (P_𝖫𝖧𝖷)_ii = Σ_{a≤r}λ_av_a(i)² ≥ λ_r𝖷_ii, λ_1 ≥ λ_2 ≥ … the eigenvalues. P_𝖫𝖧P_𝖫 is a GOE matrix of size ℓ with off-diagonal variance q/(2S). By the semicircle law and Gaussian concentration (the function max-min λ_r is Lipschitz with constant C/√S), λ_r ≥ √(2qα')-η(ε_1) e.l., with η(ε_1) → 0 as ε_1 → 0.
- *Antisymmetric part.* 𝖠 is independent of (𝖷,h). Given these, (P_𝖫𝖠𝖷)_ii = (P_𝖫e_i)·𝖠(𝖷e_i) is centred Gaussian with variance ≤ C|𝖷e_i|²/S = C𝖷_ii/S. So P(|(P_𝖫𝖠𝖷)_ii| > η𝖷_ii) ≤ 2e^{-cη²S𝖷_ii} ≤ 2e^{-c(η,ε_1)S}.
- *The rank 2 part.* (ΠG_k𝖷)_ii = (Πe_i)·G_k(𝖷e_i). The entries π·G_kv, π ∈ ran Π, v ∈ 𝖫, are independent of P_𝖫G_kP_𝖫, so of 𝖷, and Gaussian with variance |π|²|v|²/S. The same bound holds.
Union bound over i ≤ k: e.l. for all i (M𝖷)_ii ≤ 𝖷_ii[1-K(√(2qα')-η(ε_1)-2η)] < 0 for ε_1, η small, as K√(2qα') ≥ 1+κ_0. ∎

*Proof of Theorem 5.* If K > K_old, K√(2q) > 1: Lemma 7 for I-KG, k = S, α' = 1. ∎

*Proof of Theorem 4.* Let x* be the solution, A its support, |A| = k. For y ∈ R^A small, x*+y ∈ (0,∞)^A x {0}, and 1-x_i+K(Gx)_i = -(M_Ay)_i for i ∈ A. So V̇_d = -Σ_{i∈A}d_iy_i(M_Ay)_i = -(1/2)y·(DM_A+M_AᵀD)y with D = diag(d_i)_{i∈A}. If V_d is nonincreasing near x* on this face, DM_A+M_AᵀD ≥ 0.
(If V_d is nonincreasing in a neighbourhood in (0,∞)^S, then by continuity of V̇_d also on the face.) So it is enough that M_A satisfies the conclusion of Lemma 7 with probability ≥ 1-Ce^{-cS}. By Lemma 1(b) it is enough to show this under P_{x,w}, (x,w) ∈ 𝒩_ε, ε small. By [LS, (7)] M_A given M_Ax = 1_A has the form in Lemma 7
with ω̄ = x/|x|, ē the unit vector of 1_A/|x|-a'ω̄, a' = Σx_i/|x|², τ' = τ, τ'' = γτ. Since (x,w) ∈ 𝒩_ε and X² is integrable, max_ix_i² ≤ ε'S with ε' → 0 as ε → 0, |x|² ≥ cS, and τ is bounded below at the star (X is not constant on {X>0}); so ω̄_i², ē_i² ≤ Cε' ≤ 1/8.
Finally k/S is close to α, and 2qK²α = ω(K) > 1 for K > K_loc by Lemma 0. ∎

## 7. Scope

- Theorem 1 is for all positive starts at once. Starts with some x_i(0) = 0 converge to the equilibrium of the subsystem and are not covered by the statement.
- Quoted: uniqueness and law of x* and the expected number of solutions ([UG], [LS]), Sudakov-Fernique inequality, Gaussian concentration, semicircle law, Hoeffding and Bernstein inequalities.
- C, c are not explicit and degenerate as K → K_loc.
- For γ > 0 the proof covers K up to the bound in (E) (or (V)), not up to K_loc. For K_loc ≤ K < √2/q convergence is not proved, and by Theorem 4 no V_d is nonincreasing on a neighbourhood of x*, so this argument cannot prove it. Other functions are not excluded.
- Unequal rates are not treated.
