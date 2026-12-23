# Correlated interactions: exactly one uninvadable equilibrium for K < √2/(1+γ)

**Theorem.** Let γ ∈ (-1,1) and 0 < K < √2/(1+γ). Let G be the S x S centred Gaussian matrix with Var G_ij = 1/S and
Cov(G_ij,G_ji) = γ/S for i ≠ j, Var G_ii = (1+γ)/S, all other pairs independent. Let N be the number of solutions
x ∈ [0,∞)^S of x = (1+KGx)_+. There are C < ∞, c > 0 depending only on (γ,K) with

  P(N ≠ 1) ≤ C e^{-cS} for all S ≥ 1.

The constants come partly from compactness and are not explicit. They are not uniform as K → √2/(1+γ) or |γ| → 1.

**Conventions.** γ and K are fixed. C, c > 0 are constants that depend only on (γ,K) and on parameters named explicitly (C_ε, …); they
may change from line to line, and never depend on S or k. It is enough to prove bounds for S ≥ S0(γ,K), by enlarging C.
"Exponentially likely" (e.l.) means: the complement has probability ≤ C e^{-cS}. φ, Φ are the standard normal density and distribution
function. H(α) = -α log α-(1-α)log(1-α), KL(α|p) = α log(α/p)+(1-α)log((1-α)/(1-p)), 0 log 0 = 0. "Elliptic matrix of size k" means a
k x k matrix G_k with the covariances above (variance scale 1/S, not 1/k). M_A = I-KG_AA. For k ≤ S: α = k/S, β = K²α.

**Classical facts used.**
- (Degree) homotopy invariance of the Brouwer degree; at a regular value it is the sum of the signs of the Jacobians.
- (Gaussian concentration) F: R^N → R λ-Lipschitz, ξ standard Gaussian: P(|F(ξ)-EF| ≥ t) ≤ 2e^{-t²/(2λ²)} and E e^{s(F-EF)} ≤ e^{s²λ²/2}.
- (Norm) for an n x n matrix Γ, n ≤ S, with independent N(0,1/S) entries, P(‖Γ‖ > 2+r) ≤ e^{-Sr²/2}.
- (Hoeffding) for Bin(S,1/2); C(S,k) ≤ e^{SH(k/S)}; Stirling's bound Γ(y) ≤ C y^{y-1/2}e^{-y} for y ≥ 1/2.

## 0. Structure

By a degree argument N = 1+2N_- off an exponentially small event, N_- being the number of solutions with det M_A < 0, A the support
(Section 6). It remains to bound E N_-. Three observations replace determinant asymptotics:

(a) The rows G_i·, i ∉ A, restricted to A, are independent of G_AA for every γ: G_ij with i ∉ A, j ∈ A is correlated only with G_ji, which
is not an entry of G_AA. So given x_A the outer inequalities have probability Φ(-√S/(K|x_A|))^{S-|A|}, as for γ = 0.

(b) The law of G_AA is invariant under orthogonal conjugation, so the law of M_A^{-1}1 is invariant under rotations fixing 1.

(c) The Kac-Rice density of M^{-1}b has total mass 1. That identity bounds the determinant expectation in it, with the sharp
exponential rate, and the bound can be put back into the density (Lemma 2).

## 1. Elliptic matrices and the exact density of M^{-1}b

**Representation.** Let p,q real with p²+q² = 1, 2pq = γ (p,q = (√(1+γ)±√(1-γ))/2). If Γ is k x k with independent N(0,1/S) entries, then
pΓ+qΓᵀ is an elliptic matrix: off-diagonal variance (p²+q²)/S, Cov = 2pq/S, diagonal variance (p+q)²/S = (1+γ)/S. Hence
‖G_k‖ ≤ (|p|+|q|)‖Γ‖ ≤ √2‖Γ‖, so ‖G_k‖ ≤ 5 is e.l. uniformly in k ≤ S. As |γ| < 1, G_k has a positive density on R^{k x k}.

**Invariance.** For vectors, E(wᵀG_kv)(w'ᵀG_kv') = (1/S)[(v·v')(w·w')+γ(w·v')(v·w')]. This is invariant under a common rotation of
v,w,v',w', so O G_k Oᵀ has the law of G_k for each orthogonal O.

**Law of Mx.** Let M = I-KG_k. For x ≠ 0, ω = x/|x|, Mx is Gaussian with mean x and covariance (K²|x|²/S)(I+γωωᵀ), which has
determinant (K²|x|²/S)^k(1+γ) and inverse (S/(K²|x|²))(I-(γ/(1+γ))ωωᵀ).

**Density of x = M^{-1}b.** Let b ∈ R^k \ {0}. Let p be the density of M. On {det M ≠ 0} (full measure: det M is a nonzero polynomial in
G_k) put x = M^{-1}b; a.s. x_1 ≠ 0. The map (x;m_2,…,m_k) ↦ (m_1,…,m_k), m_1 = (b-Σ_{j≥2}x_jm_j)/x_1, is a bijection of {x_1 ≠ 0, det M ≠ 0}
onto {det M ≠ 0, (M^{-1}b)_1 ≠ 0}, and ∂m_1/∂x_j = -m_j/x_1 for all j (also j = 1), so the Jacobian is |det M||x_1|^{-k}. For fixed x the map
M ↦ (Mx,m_2,…,m_k) has Jacobian |x_1|^k. Hence for measurable F ≥ 0

  E F(M,M^{-1}b) = ∫_{R^k} p_{Mx}(b) E[F(M,x)|det M| | Mx = b] dx.   (1)

**The conditional matrix.** For x ≠ 0 define

  a = ⟨x,b⟩/|x|², τ ≥ 0 by a²+τ² = |b|²/|x|², s = √(a²+τ²) = |b|/|x|.   (2)

Let k ≥ 2. Let O be orthogonal with first column ω and second column a unit vector orthogonal to ω such that b/|x| = aω+τO e_2.
Put M̃ = OᵀMO = I-KG̃, G̃ = OᵀGO an elliptic matrix. Mx = b means M̃e_1 = Oᵀb/|x| = (a,τ,0,…,0)ᵀ. In G̃ the first column (G̃_j1)_j is
independent of the lower right block of size k-1, and G̃_1j = γG̃_j1+√(1-γ²)h_j for j ≥ 2, h_j independent N(0,1/S), independent of all the
rest. So given Mx = b, with h replaced by -h (same law), M̃ has the law of

  M̃ = [[a, rᵀ],[τe, M']], r = γτe+K√(1-γ²)h, M' = I-KG_{k-1},   (3)

where e = (1,0,…,0)ᵀ ∈ R^{k-1}, h ~ N(0,I/S), and G_{k-1} elliptic, independent of h. (r_j = -KG̃_1j = γ(M̃_j1)+… for j ≥ 2.) Thus

  det M̃ = a det M'-γτ² Z-τK√(1-γ²)V, Z = eᵀadj(M')e, V = hᵀadj(M')e.   (4)

The conditional law of det M depends on (a,τ) only. Put Ψ_k(a,τ) = E|det M̃|, Ψ_k^-(a,τ) = E|det M̃|1{det M̃<0}.

**Polar coordinates.** Write x = |x|(cosϕ b̂+sinϕ ζ), b̂ = b/|b|, ϕ ∈ [0,π], ζ in the unit sphere of b^⊥, whose surface measure
has total mass σ_k := 2π^{(k-1)/2}/Γ((k-1)/2) (σ_2 = 2, two points). Then a = s cosϕ, τ = s sinϕ, |x| = |b|/s, and
dx = |x|^{k-1}d|x| sin^{k-2}ϕ dϕ dζ = |b|^k s^{-k-1}sin^{k-2}ϕ ds dϕ dζ = |b|^k τ^{k-2}s^{-2k} da dτ dζ, since da dτ = s ds dϕ. Also
(b-x)ᵀ(I-(γ/(1+γ))ωωᵀ)(b-x)/|x|² = (1-a)²/(1+γ)+τ². Inserting p_{Mx}(b), the powers of |b| cancel. **So for k ≥ 2 the pair (a,τ) of
x = M^{-1}b has on R x (0,∞) the density**

  f_k(a,τ) = σ_k(1+γ)^{-1/2}(S/(2πK²))^{k/2} τ^{k-2}s^{-k} exp(-(S/(2K²))[(1-a)²/(1+γ)+τ²]) Ψ_k(a,τ),   (5)

and the density of (a,τ) on the event {det M < 0} is f_k^-, the same expression with Ψ_k^-. In particular ∫∫f_k da dτ = 1.
The law does not depend on b.

For α ∈ [0,1], a ∈ R, τ > 0 let

  g_α(a,τ) = (α/2)log(τ²/(a²+τ²))-(1/(2K²))[(1-a)²/(1+γ)+τ²], G(α) = sup_{a∈R,τ>0} g_α(a,τ).   (6)

With α' = (k-2)/S, (5) reads f_k = c_{k,S} s^{-2} e^{S g_{α'}(a,τ)} Ψ_k(a,τ), c_{k,S} not depending on (a,τ).

## 2. The function G, and the density bound

**Lemma 1.** (i) G is finite, convex, nonincreasing and continuous on [0,1], and G(α) ≥ -1/(2K²(1+γ)).
(ii) Let 0 < β = K²α < (1+γ)^{-2}. Let z = z(β) be the larger root of z²-z+γβ = 0, that is the unique root in (√β,∞), and

  a_0 = z-β/z, τ_0² = a_0(1-a_0)/(1+γ).   (7)

Then a_0 ∈ (0,1), and (a_0,τ_0) is the unique maximizer of g_α. Moreover, a_0/(a_0²+τ_0²) = 1/z, 1-a_0 = (1+γ)β/z, 1+γa_0 = (1+γ)z and
τ_0² = β-β²/z².
(iii) Let 0 < β_1 < (1+γ)^{-2}. Then G(α)+1/(2K²(1+γ)) is bounded below by a positive constant for α ∈ [0,1], K²α ≤ β_1.

*Proof.* (i) g_α is affine and nonincreasing in α and g_α ≤ 0. Taking (a,τ) = (ε²,ε), ε → 0, gives G(α) ≥ -1/(2K²(1+γ)). A supremum of
affine functions is convex and lower semicontinuous, and a finite convex function on [0,1] is continuous on (0,1) and upper
semicontinuous at the end points. So G is continuous.

(ii) P(z) = z²-z+γβ has P(√β) = √β(√β(1+γ)-1) < 0, and it is a convex quadratic, so it has exactly one root in (√β,∞). Then a_0 > 0.
From z-z² = γβ: 1-a_0 = 1-z+β/z = γβ/z+β/z = (1+γ)β/z > 0 and 1+γa_0 = 1+γz-γβ/z = 1+γz-(1-z) = (1+γ)z. So
τ_0² = a_0β/z = β-β²/z² > 0 and a_0²+τ_0² = a_0(1+γa_0)/(1+γ) = a_0z.
*Existence of a maximizer.* g_α → -∞ as |a|+τ → ∞, and as τ → 0 with a bounded away from 0. As (a,τ) → (0,0), limsup g_α ≤ -1/(2K²(1+γ)).
In (iii) we show G(α) > -1/(2K²(1+γ)) (from the value at (a_0,τ_0) only). So the supremum is attained in R x (0,∞).
*Location.* If a < 0 then g_α(a,τ) < g_α(-a,τ), as (1-a)² > (1+a)². If a = 0, g_α(0,τ) < -1/(2K²(1+γ)). So a > 0 at a maximizer, and it is a
critical point: ∂_{τ²}: αa²/(τ²(a²+τ²)) = 1/K², i.e. βa² = τ²(a²+τ²); ∂_a: (1-a)/(1+γ) = βa/(a²+τ²) = τ²/a. So a < 1,
τ² = a(1-a)/(1+γ), a²+τ² = a(1+γa)/(1+γ), and (1-a)(1+γa) = β(1+γ)². On (0,1) the left side is strictly decreasing: its derivative is
γ-1-2γa, which is negative for γ ≥ 0, and for γ < 0 is < γ-1-2γ = -1-γ < 0. So there is one solution a, and by the formulas above
(1-a_0)(1+γa_0) = β(1+γ)², so it is a_0.

(iii) For 0 < β < (1+γ)^{-2} define for y ≥ √β, with a = y-β/y,

  w(y) = -β log y²+β log β-β+β²/y²-(1-a)²/(1+γ)-2K²g_α(a_0,τ_0).   (8)

*w(z) = 0:* τ_0²/(a_0²+τ_0²) = (1-a_0)/(1+γa_0) = β/z², so 2K²g_α(a_0,τ_0) = β log(β/z²)-(1-a_0)²/(1+γ)-β+β²/z², and w(z) = 0.
*Monotonicity:* a' = 1+β/y² and
 w'(y) = -2β/y-2β²/y³+2(1-a)(1+β/y²)/(1+γ) = (2(1+β/y²)/((1+γ)y))[y(1-y+β/y)-β(1+γ)] = -(2(1+β/y²)/((1+γ)y))P(y).   (9)
P < 0 on [√β,z) and P > 0 on (z,∞). So w is strictly increasing on [√β,z] and strictly decreasing on [z,∞). Thus
0 > w(√β) = -1/(1+γ)-2K²g_α(a_0,τ_0), so G(α) ≥ g_α(a_0,τ_0) > -1/(2K²(1+γ)). For α = 0, G(0) = 0 (take a = 1, τ → 0). By continuity
of G, G+1/(2K²(1+γ)) has a positive minimum on the compact set {K²α ≤ β_1}. ∎

**Lemma 2 (density bound).** For each ε > 0 there is C_ε such that for all S ≥ 1, 2 ≤ k ≤ S, a ∈ R, τ > 0, with α' = (k-2)/S, α = k/S,

  f_k(a,τ) ≤ C_ε (1+τ)s^{-1} e^{S[g_{α'}(a,τ)-G(α')+ε]} ≤ C_ε (1+τ)s τ^{-2} e^{S[g_α(a,τ)-G(α)+ε]}.   (10)

*Proof.* Let A_1 = E|det M'|, A_2 = E|Z|, A_3 = E|V|, see (4); they depend on k,S only. From (4),
 Ψ_k(a,τ) ≤ |a|A_1+|γ|τ²A_2+K√(1-γ²)τA_3.   (11)
Since h → -h preserves the law given M', and (|X+Y|+|X-Y|)/2 ≥ max(|X|,|Y|),
 Ψ_k(a,τ) ≥ E|a det M'-γτ²Z| and Ψ_k(a,τ) ≥ K√(1-γ²)τA_3.   (12)
Let Q = [a_1,a_1+δ] x [τ_1,τ_1+δ], δ ∈ (0,1], τ_1 > 0. For real Y,W and an interval J of length ℓ, ∫_J|tY-W|dt ≥ |Y|ℓ²/4 (the minimum over
W is at the midpoint). Using (12) and integrating first over a: ∫_QΨ_k ≥ δ·A_1δ²/4. Integrating first over t = τ², with dτ ≥ dt/(2(τ_1+δ)) and
the t-interval of length ≥ δ²: ∫_QΨ_k ≥ δ·|γ|A_2δ⁴/(8(τ_1+δ)). And ∫_QΨ_k ≥ K√(1-γ²)A_3δ·δ²/2. With (11), for all (a,τ),
 Ψ_k(a,τ) ≤ C_Q(|a|+τ+τ²)∫_QΨ_k ≤ 2C_Q s(1+τ)∫_QΨ_k.
Since 1 ≥ ∫_Q f_k ≥ c_{k,S}(inf_Q s^{-2})e^{S inf_Q g_{α'}}∫_QΨ_k, we get f_k = c_{k,S}s^{-2}e^{Sg_{α'}}Ψ_k ≤ C'_Q(1+τ)s^{-1}e^{S(g_{α'}(a,τ)-inf_Q g_{α'})}.
*Choice of Q.* For each α_0 ∈ [0,1] there is (a_1,τ_1) with g_{α_0}(a_1,τ_1) > G(α_0)-ε/3. By continuity of (α,a,τ) ↦ g_α(a,τ) on
[0,1]xRx(0,∞) and of G there are δ and a neighbourhood of α_0 with inf_Q g_{α'} ≥ G(α')-ε for α' in it. Finitely many neighbourhoods
cover [0,1], so finitely many Q suffice. This is the first bound. For the second, Sg_{α'} = Sg_α+log(s²/τ²), and G(α') ≥ G(α). ∎

## 3. The inverse of M

**Lemma 3.** Let 0 < β_1 < (1+γ)^{-2}. There is κ > 0 such that, uniformly in 1 ≤ k ≤ S with K²k/S ≤ β_1, it is e.l. that
s_min(I-tKG_k) ≥ κ for all t ∈ [0,1]. On that event det(I-tKG_k) > 0 for t ∈ [0,1], and G_k has no real eigenvalue ≥ 1/K.

*Proof. Step 1 (t = 1, fixed vector).* There are L,c,C with P(|M^{-1}b| ≥ L|b|) ≤ Ce^{-cS} for each b ≠ 0 and each k as stated. For k = 1,
M = 1-Kg, g ~ N(0,(1+γ)/S), and P(|M| ≤ 1/2) ≤ P(|g| ≥ 1/(2K)) ≤ 2e^{-S/(8K²(1+γ))}. Let k ≥ 2. By (2), |M^{-1}b| ≥ L|b| iff s ≤ 1/L. There |a| ≤ 1/L
and g_{α'} ≤ -(1-1/L)²/(2K²(1+γ)). By Lemma 1(iii) G(α') ≥ -1/(2K²(1+γ))+4c for some c > 0. Choose L ≥ 2 so large that
g_{α'}-G(α') ≤ -3c there, and ε = c in (10): P ≤ Ce^{-2cS}∫_{s≤1/L}(1+τ)s^{-1}da dτ ≤ Ce^{-2cS}.

*Step 2 (t = 1, norm).* Let b be uniform on the unit sphere of R^k, independent of G. If ‖M^{-1}‖ ≥ L/η, let v be a unit vector with
|M^{-1}y| ≥ ‖M^{-1}‖|v·y| for all y (right singular vector). Then |v·b| ≥ η implies |M^{-1}b| ≥ L. For 0 < η ≤ 1/√2 and k ≥ 2 write b = ξ/|ξ|,
ξ standard Gaussian, v = e_1 by invariance, ξ' = (ξ_2,…,ξ_k). If ξ_1² ≥ 4η²k and |ξ'|² ≤ 2k then b_1² ≥ 4η²k/(4η²k+2k) ≥ η². By Markov
P(|ξ'|² ≤ 2k) ≥ 1/2, and P(|ξ_1| ≥ y) ≥ 2φ(y+1) ≥ (2/√(2π))e^{-y²-1}. So P(|v·b| ≥ η) ≥ c'e^{-4η²k} (for k = 1 it is 1). Hence
P(‖M^{-1}‖ ≥ L/η) ≤ (1/c')e^{4η²S}Ce^{-cS}, and η with 4η² ≤ c/2 gives s_min(M) ≥ η/L e.l.

*Step 3 (all t).* For t ∈ (0,1], steps 1 and 2 apply with tK in place of K, since (tK)²k/S ≤ t²β_1 < (1+γ)^{-2}: there is κ_t > 0 with
s_min(I-tKG_k) ≥ 2κ_t e.l. On {‖G_k‖ ≤ 5} (e.l.) this gives s_min(I-t'KG_k) ≥ κ_t for |t'-t| ≤ κ_t/(5K). For t' ≤ 1/(10K), s_min ≥ 1/2 there.
Finitely many of these neighbourhoods cover [0,1]. The determinant is continuous in t, has no zero, and is 1 at t = 0.
A real eigenvalue λ ≥ 1/K would give the zero t = 1/(λK) ∈ (0,1]. ∎

**Lemma 4.** Let 0 < α_1 < α_2 with K²α_2 < (1+γ)^{-2}, and ε_1 > 0. Uniformly in k with k/S ∈ [α_1,α_2], for M = I-KG_k and a unit
vector b it is e.l. that |⟨b,M^{-1}b⟩-1/z(K²k/S)| ≤ ε_1.

*Proof.* By (2), with |b| = 1, ⟨b,M^{-1}b⟩ = a|x|² = a/(a²+τ²), and at (a_0,τ_0) this is 1/z by Lemma 1. (a_0,τ_0) and z are continuous
functions of α > 0 with K²α < (1+γ)^{-2}. So there is ε_2 > 0 with |a/(a²+τ²)-1/z(K²α')| ≤ ε_1/2 whenever (a,τ) is within ε_2 of
(a_0,τ_0)(α'), α' = (k-2)/S; and |z(K²α')-z(K²α)| → 0 uniformly as S → ∞. For S large α' ∈ [α_1/2,α_2]. There is c > 0 with
g_{α'}(a,τ)-G(α') ≤ -2c for all α' ∈ [α_1/2,α_2] and all (a,τ) at distance ≥ ε_2 from (a_0,τ_0)(α'). Otherwise there would be a sequence with
g_{α'}-G(α') → 0; it stays bounded and by Lemma 1(iii) away from (0,0) (where limsup g ≤ -1/(2K²(1+γ))), and
away from τ = 0, a ≠ 0 (where g → -∞), so a subsequence converges to a maximizer other than (a_0,τ_0), against Lemma 1(ii). On this set,
S(g_{α'}-G(α')) = (S-1)(…)+(…) ≤ -2c(S-1)+[g_{α'}(a,τ)-G(α')] ≤ -2cS+C-((1-a)²/(1+γ)+τ²)/(2K²). With ε = c in (10) the probability of the set is
≤ Ce^{-cS}∫∫(1+τ)s^{-1}e^{-((1-a)²/(1+γ)+τ²)/(2K²)}da dτ ≤ Ce^{-cS}. ∎

## 4. Bound for the probability that A supports a solution with det M_A < 0

Let |A| = k. For k = 1, M_Ax = 1 with x > 0 forces M_A = 1/x > 0, so the event is empty. Let k ≥ 2, x = M_A^{-1}1, i.e. b = 1 = (1,…,1), |b|² = k.
Put u = √S/(K|x|). By (2),

  s = |b|/|x| = √k u K/√S = √β u, so τ² = βu²-a².   (13)

Given G_AA the vectors (G_ij)_{j∈A}, i ∉ A, are independent with independent N(0,1/S) entries, by observation (a). So the conditional
probability of 1+KΣ_{j∈A}G_ijx_j ≤ 0 for all i ∉ A is Φ(-u)^{S-k}. If O is orthogonal and O1 = 1, then G ↦ OGOᵀ preserves the law, maps x to Ox
and preserves (a,τ) and det M. So given (a,τ) and the sign of det M, ζ is uniform on the unit sphere of 1^⊥. The
probability π_A^- that A supports a solution with det M_A < 0 is therefore

  π_A^- = ∫∫_{a>0,τ>0} f_k^-(a,τ)Φ(-u)^{S-k}Π_k(a,τ)da dτ, Π_k(a,τ) = P_ζ(a k^{-1/2}1+τζ > 0 entrywise)   (14)

(x > 0 forces ⟨x,1⟩ > 0, i.e. a > 0).

**Lemma 5.** For θ > 0, ℓ > 0 let L(θ,λ) = ∫_0^∞(2π)^{-1/2}e^{-θy²/2+λy}dy = θ^{-1/2}e^{λ²/(2θ)}Φ(λ/√θ). For each ε > 0 there is C (depending on ε and θ) such that for 2 ≤ k ≤ S, a > 0, τ > 0

  Π_k(a,τ) ≤ C (τ/s)^{-(k-1)} L(θ,uℓ)^k (βe^{-1})^{k/2} exp(S[θ/(2K²)-ℓa/K²+ε]).   (15)

*Proof.* Let λ = uℓ and h(y) = Π_i(2π)^{-1/2}e^{-θy_i²/2+λy_i}, so ∫_{y>0}h = L(θ,λ)^k. Write y = ρ_1k^{-1/2}1+ρ_2ζ, dy = dρ_1ρ_2^{k-2}dρ_2dζ.
h depends on (ρ_1,ρ_2) only: h = (2π)^{-k/2}exp(-θ(ρ_1²+ρ_2²)/2+λ√kρ_1). Let R_i = √S r_i with r_1 = a/(sK), r_2 = τ/(sK), so r_1²+r_2² = K^{-2}. Let
δ ∈ (0,1] and take ρ_1 ∈ [R_1,R_1+δ√S], ρ_2 ∈ [R_2/(1+δ),R_2]. The event {ρ_1k^{-1/2}1+ρ_2ζ > 0} depends on ρ_2/ρ_1 only and grows when
ρ_2/ρ_1 decreases, so its probability is ≥ Π_k(a,τ) on this window. There |y| ≤ √S(1/K+δ) and λ√kρ_1 ≥ λ√kR_1 = Sℓa/K², because
√(k/S)·r_1 = √α a/(sK) = a/(uK²) by (13). Hence
 L^k ≥ Π_k σ_k(2π)^{-k/2}·δ√S·(δR_2/(1+δ))(R_2/(1+δ))^{k-2}exp(S[-θ(1/K+δ)²/2+ℓa/K²]).
By Stirling, with y = (k-1)/2 ≥ 1/2: Γ(y) ≤ C(k/2)^{k/2}e^{-k/2}, so σ_k(2π)^{-k/2}S^{k/2} ≥ c(π)^{k/2}(2e/k)^{k/2}(S/(2π))^{k/2} = c(e/α)^{k/2}. Therefore
 Π_k ≤ Cδ^{-2}(1+δ)^k L^k(α/e)^{k/2}r_2^{-(k-1)}exp(S[θ(1/K+δ)²/2-ℓa/K²]), and α^{k/2}r_2^{-(k-1)} = K^{-1}β^{k/2}(τ/s)^{-(k-1)}. Choose δ with
log(1+δ)+θ(2δ/K+δ²)/2 ≤ ε. ∎

**The exponent.** For α ∈ [0,1], β = K²α, u ≥ 0, 0 ≤ a ≤ √βu, θ > 0, ℓ > 0 define

  𝓔_{θ,ℓ}(α,u,a) = H(α)+(1-α)log Φ(-u)+α log L(θ,uℓ)+(α/2)log(β/e)+θ/(2K²)-ℓa/K²
       -(1/(2K²))[(1-a)²/(1+γ)+βu²-a²]-G(α).   (16)

It is jointly continuous in all variables (α log β → 0 as α → 0). In (10) write e^{Sg_α} = (τ/s)^k exp(-(S/(2K²))[(1-a)²/(1+γ)+τ²]), and use (13), (15)
and C(S,k) ≤ e^{SH(α)}. The powers of τ/s combine to τ/s, so for all a > 0, τ > 0

  C(S,k)f_k(a,τ)Φ(-u)^{S-k}Π_k(a,τ) ≤ C(1+τ)τ^{-1} e^{S[𝓔_{θ,ℓ}(α,u,a)+2ε]}, C = C(ε,θ,ℓ).   (17)

## 5. The exponent is negative except at one point

Let f_1(u) = E(g+u)_+ = uΦ(u)+φ(u), F(u) = E(g+u)_+² = (1+u²)Φ(u)+uφ(u) = Φ(u)+uf_1(u), g ~ N(0,1), u ≥ 0. F' = 2f_1.

**Lemma 6.** The function κ(u) = √F(u)/(F(u)+γΦ(u)) is strictly decreasing on [0,∞), κ(0) = √2/(1+γ), κ(∞) = 0. So there is a unique u_* > 0
with κ(u_*) = K, and there is none if K ≥ √2/(1+γ), except u = 0 for equality.

*Proof.* F ≥ Φ > 0, so F+γΦ > 0; F(0) = Φ(0) = 1/2; F → ∞. The sign of (log κ)' = f_1/F-(2f_1+γφ)/(F+γΦ) is that of
f_1(F+γΦ)-F(2f_1+γφ) = -[Ff_1+γ(Fφ-f_1Φ)]. Now Ff_1+(Fφ-f_1Φ) = f_1·uf_1+Fφ > 0, and Ff_1-(Fφ-f_1Φ) = F(f_1-φ)+f_1Φ = FuΦ+f_1Φ > 0. So
|Fφ-f_1Φ| < Ff_1, and the bracket is positive for |γ| ≤ 1. ∎

Let α_* = Φ(u_*), β_* = K²α_*, z_* = K√F(u_*), a_* = z_*-β_*/z_*, and call P_* = (α_*,u_*,a_*) the star. From K(F+γΦ) = √F at u_* we get
z_*² -z_*+γβ_* = K²F-K²(F+γΦ)+γK²Φ = 0, and z_*² = K²F > K²Φ = β_*. So the convex quadratic P has a root in (√β_*,∞).

**Lemma 7.** β_* < (1+γ)^{-2}, so z_* = z(β_*) and a_* = a_0(β_*) > 0. Also a_* < √β_*u_*, and a_*z_* > β_*u_*².

*Proof.* If √β_* ≥ 1/(1+γ) (> 1/2), then P(√β_*) ≥ 0 and P' = 2y-1 > 0 for y ≥ √β_*, so P > 0 on (√β_*,∞), a contradiction. Next
a_* = (z_*²-β_*)/z_* = K²uf_1/(K√F) = Kuf_1/√F at u = u_*, and f_1² < ΦF by the strict Cauchy-Schwarz inequality, f_1 = E[(g+u)_+1{g+u>0}]. So
a_* < Ku√Φ = √β_*u_*. Finally, a_*z_* = K²uf_1 > K²u²Φ = β_*u_*², as f_1 > uΦ. ∎

**Lemma 8.** (i) For each point (α,u,a) ≠ P_* with α ∈ [0,1], u ≥ 0, 0 ≤ a ≤ √βu there are θ,ℓ > 0 with 𝓔_{θ,ℓ}(α,u,a) < 0. At P_*, 𝓔_{z_*²,z_*} ≤ 0.
(ii) There is C with 𝓔_{2,1}(α,u,a) ≤ C+Cu-c_γu², c_γ = (1-γ_+)/(4(1+γ_+)) > 0, γ_+ = max(γ,0).

*Proof.* (i) *α = 0.* Then a = 0, G(0) = 0, and 𝓔_{y²,y} = log Φ(-u)+(y²-1/(1+γ))/(2K²) < 0 for small y > 0.

*α > 0.* Let y ≥ √β be the root of y(y-a) = β, so a = y-β/y; it is ≥ √β as a ≥ 0. Take (θ,ℓ) = (y²,y). Then L = y^{-1}e^{u²/2}Φ(u), and as
βu²/(2K²) = αu²/2 and H(α)+(1-α)log Φ(-u)+α log Φ(u) = -KL(α|Φ(u)),

  𝓔_{y²,y} = -KL(α|Φ(u))+W/(2K²), W = -β log y²+β log β-β+(y-a)²-(1-a)²/(1+γ)-2K²G(α), (y-a)² = β²/y².   (18)

*Case β < (1+γ)^{-2}.* As G(α) ≥ g_α(a_0,τ_0), W ≤ w(y) with w from (8), and w(y) ≤ 0 with equality only at y = z(β), see (9). So 𝓔 < 0 unless
α = Φ(u) and y = z(β), i.e. a = a_0(β). In that case 𝓔_{y²,y} ≤ 0, and at (θ,ℓ) = (y²,y)
 ∂_θ𝓔 = -(α/2)·(∫_0^∞ v²e^{-y²v²/2+uyv}dv)/(∫_0^∞e^{-y²v²/2+uyv}dv)+1/(2K²) = -(α/2)F(u)/(y²Φ(u))+1/(2K²) = (1/2)(1/K²-F(u)/y²),
because under the normalized weight v has the law of (g+u)/y given g+u > 0. If y² ≠ K²F(u), a small change of θ makes 𝓔 < 0. If
y² = K²F(u), then y²-y+γβ = 0 with β = K²Φ(u) gives y = K²(F+γΦ) and y = K√F, so κ(u) = K, u = u_* and the point is P_*. There 𝓔_{z_*²,z_*} ≤ 0.

*Case β ≥ (1+γ)^{-2}.* Since K < √2/(1+γ), α ≥ 1/(K²(1+γ)²) > 1/2. By Lemma 1(i), -2K²G(α) ≤ 1/(1+γ), so W ≤ w̃(y) := -β log y²+β log β-β+β²/y²
-(1-a)²/(1+γ)+1/(1+γ), whose derivative is again (9). For y ≥ √β ≥ 1/(1+γ) > 1/2: P(√β) ≥ 0 and P'(y) = 2y-1 > 0. So w̃ is strictly decreasing on
[√β,∞), and w̃(√β) = 0 (there a = 0). So 𝓔 < 0 unless a = 0 and α = Φ(u). In that case Φ(u) > 1/2, so u > 0, 𝓔_{y²,y} ≤ 0, and
∂_ℓ𝓔 = αu·∂_λlog L(θ,uℓ)-a/K² = αu·(mean of v under the normalized weight on (0,∞)) > 0. A small decrease of ℓ makes 𝓔 < 0.

(ii) L(2,u) ≤ e^{u²/4} and Φ(-u) ≤ e^{-u²/2}. Also α log(β/e)/2, H, -G are bounded, and
 (1/(2K²))[a²-(1-a)²/(1+γ)] = (1/(2K²))[γa²/(1+γ)+2a/(1+γ)-1/(1+γ)] ≤ γ_+αu²/(2(1+γ_+))+C(1+u), by a² ≤ K²αu². So
𝓔_{2,1} ≤ C+Cu-(1-α)u²/2+αu²/4-αu²/2+γ_+αu²/(2(1+γ_+)) = C+Cu-(1-α)u²/2-αc_γu², as 1/4-γ_+/(2(1+γ_+)) = (1-γ_+)/(4(1+γ_+)) = c_γ ≤ 1/4. ∎

## 6. The degree

**Lemma 9.** Let 𝓗 be the event that x = (tKGx)_+ has a solution x ≠ 0 for some t ∈ [0,1]. Then P(𝓗) ≤ Ce^{-cS}.

*Proof.* If x ≠ 0 is a solution with support A, |A| = k ≥ 1, then t > 0, G_AAx_A = x_A/(tK) with x_A > 0, and G_{A^cA}x_A ≤ 0. Fix A. A.s. the
eigenvalues of G_AA are simple. Let v_1,…,v_m be the eigenvectors for its real eigenvalues ≥ 1/K, m = m(G_AA) ≤ k. G_{A^cA} is independent of G_AA
with independent centred Gaussian entries, so P(G_{A^cA}v ≤ 0) = 2^{-(S-k)} for each fixed v ≠ 0. So A occurs with probability
≤ 2^{-(S-k)}E#{j: v_j > 0 or -v_j > 0}. For a diagonal sign matrix D, DG_AAD has the law of G_AA (invariance), the same eigenvalues, and
eigenvectors Dv_j. For each j at most 2 of the 2^k matrices D make Dv_j or -Dv_j positive. Averaging over D, the expectation is ≤ 2^{1-k}E m(G_k).
Hence P(𝓗) ≤ 2·2^{-S}Σ_kC(S,k)E m(G_k). As K²/2 < (1+γ)^{-2}, there is δ > 0 with β_1 := K²(1/2+δ) < (1+γ)^{-2}. For k ≤ (1/2+δ)S,
Lemma 3 gives E m(G_k) ≤ kCe^{-cS}. For the others m ≤ k ≤ S, and 2^{-S}Σ_{k>(1/2+δ)S}C(S,k) ≤ e^{-2δ²S}. ∎

**Lemma 10.** Off 𝓗 and a null set N is finite and N = 1+2N_-, where N_- is the number of solutions with det M_A < 0, A the support.

*Proof.* Let F_t(x) = x-(1+tKGx)_+ on R^S, t ∈ [0,1]. Off 𝓗 the zeros of all F_t lie in one ball: otherwise there are zeros x_j of F_{t_j},
|x_j| → ∞, t_j → t, and a limit v of x_j/|x_j| satisfies v = (tKGv)_+, |v| = 1. So the degree of F_1 on a large ball equals that of F_0(x) = x-1,
which is 1. A.s. det M_A ≠ 0 for every A (a polynomial in G, equal to 1 at G = 0). So each A supports at most one solution, x_A = M_A^{-1}1.
A = ∅ is impossible, since (1)_+ ≠ 0. Given G_AA, x_A is fixed and nonzero and for i ∉ A the variable 1+KΣ_{j∈A}G_ijx_j is a nondegenerate Gaussian
(observation (a)), so a.s. it is not 0. So a.s. at each zero x of F_1 with support A, (1+KGx)_i > 0 for i ∈ A and < 0 for i ∉ A. F_1 is affine near x,
with Jacobian rows e_i-KG_i· (i ∈ A) and e_i (i ∉ A), whose determinant is det M_A ≠ 0. The degree is (N-N_-)-N_- = 1. ∎

So P(N ≠ 1) ≤ P(𝓗)+E N_-, E N_- = Σ_{k=2}^S C(S,k)π_k^-, where π_k^- is (14) for |A| = k.   (19)

## 7. A negative determinant is exponentially costly near the star

**Lemma 11.** There are r > 0, c_3 > 0, C with f_k^-(a,τ) ≤ Ce^{-c_3S}f_k(a,τ) for all S,k,a,τ with |k/S-α_*| ≤ r, |u-u_*| ≤ r, |a-a_*| ≤ r, where
u = s/√β as in (13).

*Proof.* We may take S ≥ S0. f_k^-/f_k = Ψ_k^-/Ψ_k, so we work with M̃ of (3). Its block M' has size k-1.
*The sign.* If M' is invertible, det M̃ = det M'·B, B = a-γτ²eᵀM'^{-1}e-τK√(1-γ²)hᵀM'^{-1}e. At the star τ_*² = β_*u_*²-a_*² > 0 and
b_0 := a_*-γτ_*²/z_* > 0: this is clear for γ ≤ 0, and for γ > 0, γτ_*² < β_*u_*² < a_*z_*, both by Lemma 7. For r small and S large, K²(k-1)/S stays in a compact
part of (0,(1+γ)^{-2}), and |a-γτ²/z(K²(k-1)/S)-b_0| ≤ b_0/4 (continuity). By Lemma 3, e.l. s_min(M') ≥ κ and det M' > 0. By Lemma 4,
e.l. |eᵀM'^{-1}e-1/z(K²(k-1)/S)| is so small that it changes B by at most b_0/8. Given M' with s_min(M') ≥ κ, hᵀM'^{-1}e is N(0,v) with v ≤ 1/(κ²S), so e.l. its
term is ≤ b_0/8 in modulus. So e.l. (uniformly in the stated range) B ≥ b_0/2 and det M̃ > 0.
*The inverse.* The block inverse of M̃ is built from B^{-1}, M'^{-1}, τM'^{-1}e and rᵀM'^{-1}:
M̃^{-1} = [[B^{-1}, -B^{-1}rᵀM'^{-1}],[-B^{-1}τM'^{-1}e, M'^{-1}+B^{-1}τM'^{-1}e rᵀM'^{-1}]]. As |h| ≤ 2 is e.l., there is Λ with ‖M̃^{-1}‖ ≤ Λ e.l.
Let 𝓑 be the event {det M̃ > 0, ‖M̃^{-1}‖ ≤ Λ}, P(𝓑^c) ≤ Ce^{-4c_3S} for some c_3 > 0.
*The size.* For δ > 0 let q_δ(M̃) = (1/2)log det(M̃M̃ᵀ+δ²I) = (1/2)Σ_i log(s_i²+δ²), s_i the singular values. Its gradient with respect to M̃ has
Hilbert-Schmidt norm (Σ_i s_i²/(s_i²+δ²)²)^{1/2} ≤ √k/(2δ). By Section 1, M̃ is an affine image of standard Gaussian variables (√SΓ,√Sh) under a map
with Lipschitz constant ≤ √2K/√S. So q_δ is a K/δ-Lipschitz function of them (k ≤ S). Concentration gives E e^{2q_δ} ≤ C_δe^{2Eq_δ} and
P(q_δ < Eq_δ-C_δ) ≤ 1/4. Since |det M̃| ≤ e^{q_δ}, Cauchy-Schwarz gives
 Ψ_k^- ≤ (E e^{2q_δ})^{1/2}P(𝓑^c)^{1/2} ≤ C_δe^{Eq_δ}e^{-2c_3S}.
On 𝓑, s_i ≥ 1/Λ, so e^{q_δ} = |det M̃|Π_i(1+δ²/s_i²)^{1/2} ≤ |det M̃|e^{Sδ²Λ²/2}. For S large P(𝓑) ≥ 3/4, so with probability ≥ 1/2 both 𝓑 and
q_δ ≥ Eq_δ-C_δ hold, and Ψ_k ≥ (1/2)e^{Eq_δ-C_δ-Sδ²Λ²/2}. Choose δ with δ²Λ² = 2c_3. Then Ψ_k^- ≤ Ce^{-c_3S}Ψ_k. ∎

## 8. E N_- is exponentially small

Let r,c_3 be as in Lemma 11.

*Choice of constants.* By continuity of 𝓔_{z_*²,z_*} and Lemma 8(i) there is an open box 𝒱 around P_*, inside the box of Lemma 11, on which
𝓔_{z_*²,z_*} ≤ c_3/4. By Lemma 8(ii) there is U ≥ 1 with 𝓔_{2,1} ≤ -1-c_γu²/2 for u ≥ U and all admissible α,a. The set
𝒟 = {α ∈ [0,1], 0 ≤ u ≤ U, 0 ≤ a ≤ K√αu}\𝒱 is compact and does not contain P_*. By Lemma 8(i) and continuity, each of its points has a
neighbourhood on which 𝓔_{θ,ℓ} < 0 is bounded away from 0 for a fixed (θ,ℓ). So there are finitely many pairs (θ_i,ℓ_i) and η ∈ (0,1) with
min_i𝓔_{θ_i,ℓ_i} ≤ -η on 𝒟. Put ε = min(η,c_3)/8 in (17); the constants of (17) are now bounded by one constant C for the finitely many
pairs in use. Let τ_m = e^{-C_2S}, with C_2 chosen in (o).

Split E N_- = Σ_kC(S,k)∫∫_{a>0,τ>0}f_k^-Φ(-u)^{S-k}Π_k da dτ.

**(o) τ ≤ τ_m.** Use f_k^- ≤ f_k, Φ,Π ≤ 1, C(S,k) ≤ 2^S, and the first bound of (10) with ε = 1. As g_{α'} ≤ -(1-a)²/(2K²(1+γ)) and
-G ≤ 1/(2K²(1+γ)), f_k ≤ Ce^{C_1S}(1+τ)s^{-1}e^{-S(1-a)²/(2K²(1+γ))}. For S ≥ 1 and τ ≤ 1, ∫_R(a²+τ²)^{-1/2}e^{-(1-a)²/(2K²(1+γ))}da ≤ C(1+log(1/τ)). So the
contribution is ≤ S2^SCe^{C_1S}τ_m(1+log(1/τ_m)) ≤ Ce^{-S/2} for C_2 = C_1+2.

**(i) τ > τ_m, u ≥ U.** By (17) with (θ,ℓ) = (2,1) and 2ε ≤ 1/2 the integrand is ≤ C(1+τ)τ^{-1}e^{-S/2-Sc_γu²/2}. Since s = K√αu ≤ Ku,
e^{-Sc_γu²/2} ≤ e^{-c_γ(a²+τ²)/(2K²)}. The integral over a > 0, τ > τ_m is ≤ Ce^{-S/2}(1+log(1/τ_m)) ≤ CSe^{-S/2}.

**(ii) τ > τ_m, u ≤ U, (α,u,a) ∉ 𝒱.** Here a,τ ≤ s ≤ KU and by (17) the integrand is ≤ C(1+τ)τ^{-1}e^{-S(η-2ε)}. The integral is ≤ CSe^{-3ηS/4}.

**(iii) τ > τ_m, (α,u,a) ∈ 𝒱.** By Lemma 11 and (17) with (θ,ℓ) = (z_*²,z_*) the integrand is ≤ C(1+τ)τ^{-1}e^{-S(c_3-c_3/4-c_3/4)}, and the integral is
≤ CSe^{-c_3S/2}.

Summing over the at most S values of k, E N_- ≤ Ce^{-cS}. With (19) and Lemma 9, P(N ≠ 1) ≤ Ce^{-cS}. ∎

## 9. Scope

- The range is all γ ∈ (-1,1) and all fixed K in (0,√2/(1+γ)). It contains K < 1/√(2(1+γ)), since √(1+γ) < 2.
- K < √2/(1+γ) is used three times: in Lemma 9 (half of the coordinates is subcritical), in Lemma 6 (u_* > 0) and in Lemma 8, case β ≥ (1+γ)^{-2}
  (α > 1/2, so that α = Φ(u) forces u > 0). At the threshold u_* = 0, α_* = 1/2, β_* = (1+γ)^{-2}.
- |γ| < 1 is used for the density of G, √(1-γ²) > 0 in Lemma 2, and c_γ > 0 in Lemma 8(ii). γ = ±1 is not covered.
- The first moment is sharp on the exponential scale for all these (γ,K): the bound for the exponent is at most 0,
  and it is not negative at the star, since E N ≥ P(N ≥ 1) ≥ 1-Ce^{-cS}.
- Nothing is claimed for K ≥ √2/(1+γ). Existence is included (N = 1+2N_- ≥ 1 off 𝓗). Other entry laws are not covered.
