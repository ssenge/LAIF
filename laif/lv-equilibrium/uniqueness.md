# Exactly one uninvadable equilibrium for K < √2: proof

**Theorem.** Let 0 < K < √2 and let G be S x S with independent N(0,1/S) entries. Let N be the number of solutions
x in [0,∞)^S of x = (1+KGx)_+. There are constants C_K < ∞, c_K > 0 depending only on K with

  P(N ≠ 1) ≤ C_K S^{5/2} e^{-c_K S}  for all S ≥ 2.

**Notation.** φ, Φ: standard normal density and distribution function. H(α) = -α log α-(1-α)log(1-α), 0 log 0 = 0.
KL(α|p) = α log(α/p)+(1-α)log((1-α)/(1-p)). M_A = I - K G_AA. R = √S/K. "a.s." is with respect to G.
ν, α denote (dimension)/S. The support of x is {i : x_i > 0}.

**Classical theorems used.**
- (Brouwer degree) homotopy invariance; the degree at a regular value is the sum of the signs of the Jacobians.
- (Gordon 1985, comparison) (X_ij), (Y_ij) finite centred Gaussian families with E X_ij² = E Y_ij²,
  E X_ij X_ik ≥ E Y_ij Y_ik, and E X_ij X_lk ≤ E Y_ij Y_lk for i ≠ l. Then for all reals λ_ij,
  P(∩_i ∪_j {Y_ij ≥ λ_ij}) ≥ P(∩_i ∪_j {X_ij ≥ λ_ij}).
- (Davidson-Szarek) for an n x n matrix Γ with independent N(0,1/S) entries, P(‖Γ‖ > 2√(n/S)+r) ≤ e^{-Sr²/2}.
- (Laurent-Massart) P(χ²_n - n ≥ 2√(nx)+2x) ≤ e^{-x} and P(n - χ²_n ≥ 2√(nx)) ≤ e^{-x}.
- (Hoeffding) for Bin(S,1/2). Also C(S,k) ≤ e^{S H(k/S)}.

## 0. Plan

Write N = N_+ + N_-, by the sign of det M_A at the solution. Step 2: with exponentially high probability the degree of
x-(1+KGx)_+ is 1, so N_+ - N_- = 1 and N = 1+2N_-. Steps 3 to 6: E N_- is exponentially small. An exact integral
formula reduces this to an exponent T(u,α) ≤ 0 which is negative away from one point, and at that point the condition
det < 0 costs another exponential factor by Lemma 1. No prefactor asymptotics are needed.

## 1. A determinant lemma

**Lemma 1.** Let 0 ≤ n ≤ S, let Γ be n x n with independent N(0,1/S) entries, C = diag(1,…,1,m) with m0 ≤ m ≤ 1, m0 > 0.
Let 0 ≤ T0 ≤ √2 with T0² n/S ≤ τ0² where 0 ≤ τ0 < 1. Then

  P(det(C-tΓ) ≤ 0 for some t in [0,T0]) ≤ C1 e^{-c1 S},

where κ = m0²(1-τ0)²/4, ε = κ²/676, c1 = ε²/16, C1 = 2053/κ. (They depend only on m0 and τ0, not on n, m, S.) Note κ ≤ 1/4.

*Proof.* n = 0 is trivial (the empty determinant is 1). Let n ≥ 1, ν = n/S. Fix t in [0,T0] and put τ = t√ν ≤ τ0. Let g, h in
R^n have independent N(0,1/S) entries and let γ ~ N(0,1/S) be independent of Γ. By symmetry of Γ replace -Γ by Γ.
For unit vectors v, w in R^n let

  Y_{v,w} = t(wᵀΓv + γ),  X_{v,w} = t(g·w + h·v),  λ_{v,w} = c - w·Cv.

Covariances: E Y_{v,w}Y_{v',w'} = (t²/S)((v·v')(w·w')+1) and E X_{v,w}X_{v',w'} = (t²/S)(w·w'+v·v'). The difference (Y minus X) is
(t²/S)(1-v·v')(1-w·w') ≥ 0, with equality when v = v'. So Gordon's hypotheses hold with i = v, j = w (variances included) on
finite sets of v, w. Taking increasing finite sets with dense union, the finite min-max converge a.s. to the min-max over the
spheres (the functions are Lipschitz in v and w). Convergence in law on both sides gives, for each real c,

  P(s_min(C+tΓ)+tγ ≥ c) ≥ P(min_v Q(v) > c),  Q(v) = max_w [w·Cv + t g·w + t h·v] = ‖Cv+tg‖ + t h·v,   (1)

because max_w w·(C+tΓ)v = ‖(C+tΓ)v‖.

*The event.* Let E be: |‖g‖²-ν| ≤ ε, |‖h‖²-ν| ≤ ε, |g·h| ≤ ε, |g_n| ≤ ε, |h_n| ≤ ε. Laurent-Massart with x = ε²S/16 and n ≤ S gives
2√(nx)+2x ≤ S(ε/2+ε²/8) ≤ εS, so each of the first two fails with probability ≤ 2e^{-ε²S/16}. On ‖h‖² ≤ 2, g·h given h is
N(0,‖h‖²/S), so |g·h| > ε has probability ≤ 2e^{-ε²S/4}. The last two fail with probability ≤ 2e^{-ε²S/2} each. So
P(E^c) ≤ 10 e^{-ε²S/16}, and P(|γ| > ε) ≤ 2e^{-ε²S/2}.

*Lower bound of Q on E.* Let v be a unit vector, v' = v - v_n e_n, w = ‖v'‖ (now a number in [0,1]), A = t g·v', B = t h·v'.
The map v' ↦ (g·v',h·v') has squared norm at most the largest eigenvalue of the Gram matrix of g, h, which is ≤ ν+2ε. Hence

  A²+B² ≤ t²w²(ν+2ε) ≤ τ²w²+4ε.   (2)

Next, ‖Cv‖² = w²+m²(1-w²), g·Cv = g·v'+m g_n v_n, and |t²‖g‖²-τ²| ≤ 2ε, so
‖Cv+tg‖² ≥ P := w²+m²(1-w²)+2A+τ²-5ε. Using (2) for B²,

  P - B² ≥ w²+m²(1-w²)+2A+τ²-τ²w²+A²-9ε = (1+A)² - (1-w²)(1-m²-τ²) - 9ε.

By (2), A ≥ -τw-2√ε. Since 1-τw ≥ 1-τ0 ≥ 2√κ > 2√ε, we get (1+A)² ≥ (1-τw-2√ε)² ≥ (1-τw)²-4√ε. Also

  (1-τw)² - (1-w²)(1-m²-τ²) = (w-τ)² + m²(1-w²)   (expand both sides).   (3)

The right side of (3) is ≥ κ: if w ≥ (1+τ0)/2 the first term is ≥ (1-τ0)²/4; otherwise the second is ≥ m0²(1-w) ≥ m0²(1-τ0)/2.
As 9ε+4√ε ≤ 13√ε = κ/2, P ≥ B²+κ/2 > 0. From (2), |A|,|B| ≤ 1.1, so P ≤ 4.2 and √P+|B| ≤ 5. Thus
√P-|B| = (P-B²)/(√P+|B|) ≥ κ/10. Since |t h_n v_n| ≤ 2ε, Q(v) ≥ √P-|B|-2ε ≥ κ/10-2ε on E, for all unit v.

*Conclusion for fixed t.* Apply (1) with c = κ/10-3ε, and use |tγ| ≤ 2ε off probability 2e^{-ε²S/2}. As 5ε ≤ κ/20,
s_min(C-tΓ) ≥ κ/20 with probability ≥ 1-12e^{-ε²S/16}.

*All t.* ‖Γ‖ ≤ 3 with probability ≥ 1-e^{-S/2}. Take a grid of [0,T0] with spacing κ/120; it has at most 120√2/κ+1 ≤ 171/κ points.
If the bound κ/20 holds on the grid and ‖Γ‖ ≤ 3, then s_min(C-tΓ) ≥ κ/20-3κ/120 > 0 for every t in [0,T0]. So det(C-tΓ) is
continuous without zeros on [0,T0], and it equals m > 0 at t = 0. The failure probability is ≤ (12·171/κ+1)e^{-c1S} ≤ C1e^{-c1S}. ∎

## 2. The degree is 1

**Lemma 2.** Let 𝓗 be the event that x = (sKGx)_+ has a solution x ≠ 0 for some s in [0,1]. Then
P(𝓗) ≤ 2S(C1' e^{-c1' S} + e^{-2δ²S}), δ = 1/(2K²)-1/4 > 0, with C1', c1' the constants of Lemma 1 for m0 = 1,
τ0² = (2+K²)/4 < 1.

*Proof.* Let x ≠ 0 be a solution with support A, |A| = k ≥ 1. Then sKG_AA x_A = x_A, so s > 0 and G_AA has the real eigenvalue
1/(sK) ≥ 1/K with the entrywise positive eigenvector x_A, and G_{A^cA}x_A ≤ 0. Fix A. A.s. the eigenvalues of G_AA are simple
(the discriminant is a nonzero polynomial). Let n_A be the number of its real eigenvalues ≥ 1/K, with eigenvectors v_j. Given G_AA,
the rows of G_{A^cA} are independent of it, and P(G_{A^cA}v ≤ 0) = 2^{-(S-k)} for each fixed v ≠ 0. So the probability that support A
occurs is ≤ 2^{-(S-k)} E #{j : v_j > 0 or -v_j > 0}. For a diagonal sign matrix D, D G_AA D has the law of G_AA, the same eigenvalues
and the eigenvectors Dv_j. For each j at most 2 of the 2^k matrices D make Dv_j or -Dv_j positive. Averaging over D, the
expectation is ≤ 2·2^{-k} E n_A. Summing over A,

  P(𝓗) ≤ 2·2^{-S} Σ_{k=1}^S C(S,k) E n_{[k]}.

Let a = 1/2+δ, so K²a = (2+K²)/4 = τ0². If k ≤ aS, then n_{[k]} ≥ 1 implies det(I-tG_AA) = 0 for some t in (0,K]; Lemma 1 with
n = k, C = I, T0 = K gives E n_{[k]} ≤ k C1'e^{-c1'S}. If k > aS use n_{[k]} ≤ k and Hoeffding, 2^{-S}Σ_{k>aS}C(S,k) ≤ e^{-2δ²S}. ∎

**Lemma 3.** Off 𝓗 and a null set, N is finite and N = 1+2N_-, where N_- is the number of solutions with det M_A < 0, A the support.

*Proof.* Let F_s(x) = x-(1+sKGx)_+ on R^S, s in [0,1]. Off 𝓗 the zeros of all F_s lie in one ball: otherwise there are s_j → s and zeros
x_j with |x_j| → ∞, and a limit z of x_j/|x_j| satisfies z = (sKGz)_+, |z| = 1, a contradiction. By homotopy invariance the degree
of F_1 on a large ball at 0 equals that of F_0(x) = x-1, which is 1. For each A, a.s. det M_A ≠ 0 (a polynomial in G that equals 1 at
G = 0). So each A supports at most one solution, x_A = M_A^{-1}1, and N ≤ 2^S. For A ≠ ∅, given G_AA the vector x_A is
fixed and nonzero, and for i not in A the variable 1+K Σ_{j∈A}G_ij x_j is a nondegenerate Gaussian, so a.s. it is nonzero. (A = ∅ is
impossible, as 0 ≠ (1)_+.) Hence a.s. at each zero x of F_1 with support A we have (1+KGx)_i > 0 on A and < 0 off A. F_1 is affine near x,
with Jacobian rows e_i-KG_i· for i in A and e_i for i not in A, so its Jacobian determinant is det M_A ≠ 0. The degree is
therefore N_+-N_- = 1. ∎

So P(N ≠ 1) ≤ P(𝓗)+E N_-.   (4)

## 3. An exact formula for E N_-

Fix A with |A| = k ≥ 1. Write M = M_A, and for x in (0,∞)^k let q = |x|²/S, e = k^{-1/2}(1,…,1), ω = x/|x|, m(ω) = e·ω in (0,1].

**Change of variables.** Let p be the density of M on R^{k x k}, with columns m_1,…,m_k. On {det M ≠ 0} the map
(x;m_2,…,m_k) ↦ (m_1,…,m_k), m_1 = (1-Σ_{j≥2}x_j m_j)/x_1 is a bijection from {x_1 > 0} onto {(M^{-1}1)_1 > 0}, with inverse x = M^{-1}1.
Since ∂m_1/∂x_j = -m_j/x_1 for all j (for j = 1 as well), the Jacobian is |det M| x_1^{-k}. So for bounded measurable f ≥ 0

  E[f(M)1{M^{-1}1 > 0}] = ∫_{x>0} dx ∫ f(M)|det M| x_1^{-k} p(M) dm_2…dm_k.

For fixed x, the map M ↦ (Mx,m_2,…,m_k) has Jacobian x_1^k, so the inner integral is p_{Mx}(1)·E[f(M)|det M| | Mx = 1], where p_{Mx} is the
density of Mx, and the conditional law is the usual Gaussian one. Mx = x-KG_AAx is Gaussian with mean x and covariance K²q I.
Given G_AA and x = x_A, the inequalities 1+K(Gx)_i ≤ 0, i not in A, have probability Φ(-1/(K√q))^{S-k}. Therefore the probability π_A
that A supports a solution with det M_A < 0 is

  π_A = ∫_{x>0} (2πK²q)^{-k/2} e^{-|x-1|²/(2K²q)} Φ(-1/(K√q))^{S-k} E[|det M|1{det M<0} | Mx = 1] dx.   (5)

**The conditional determinant.** If k = 1, Mx = 1 gives det M = 1/x > 0, so π_A = 0. Let k ≥ 2, n = k-1. Take rotations U = [ω,U'] and V = [e,V']
of R^k (determinant 1). On Mx = 1, Mω = 1/|x| = (√k/|x|)e, so the first column of VᵀMU is (√k/|x|,0,…,0)ᵀ and

  det M = (√k/|x|) det(V'ᵀU' - KV'ᵀG_AAU').

G_AAU' is independent of G_AAω, so conditioning on Mx = 1 leaves Γ0 = V'ᵀG_AAU' with independent N(0,1/S) entries. C0 = V'ᵀU' is the
complementary n x n block of the rotation VᵀU, whose (1,1) entry is m(ω). So det C0 = m(ω) (complementary minors of a rotation), and
C0ᵀC0 = I-rrᵀ with |r|² = 1-m². Its singular values are 1 (n-1 times) and m > 0. As det C0 > 0, C0 = P C Qᵀ with C = diag(1,…,1,m),
P, Q orthogonal and det P det Q = 1. By invariance of the law of Γ0,

  E[|det M|1{det M<0} | Mx = 1] = (√k/|x|) Δ(m), Δ(m) := E[|det(C-KΓ)|1{det(C-KΓ)<0}],   (6)

with Γ an n x n matrix of independent N(0,1/S) entries.

**Coordinates.** Put u = 1/(K√q) = R/|x|, so x = Rω/u, |x-1|²/(2K²q) = |Rω-u1|²/2, dx = (R/u)^{k-1}(R/u²)du dσ(ω), with σ the surface
measure on Σ_k = {ω > 0, |ω| = 1} (a unit point mass if k = 1). The powers of u cancel: u^k·R^k u^{-k-1}·√k u/R = √k R^{k-1}. So

  π_A = √k ∫_0^∞ du R^{k-1}Φ(-u)^{S-k} ∫_{Σ_k} (2π)^{-k/2} e^{-|Rω-u1|²/2} Δ(m(ω)) dσ(ω).   (7)

Small u means large |x| and large u means small |x|. The integrand is bounded at u = 0, so large norms cause no singularity.

## 4. Two exponential bounds

**Determinant.** Let β = K²k/S and D(β) = (β log β-β+1)/(2K²) if β > 1, D(β) = 0 if β ≤ 1. Then Δ(m) ≤ (E det(C-KΓ)²)^{1/2} and

  E det(C-KΓ)² ≤ k e^{2S D(β)}.   (8)

Expansion in minors gives det(C-KΓ) = Σ_I (-K)^{|I|} det Γ_II Π_{i∉I}C_ii, because C is diagonal. The det Γ_II are pairwise orthogonal in L² (for I ≠ I',
some row occurs in only one of them), and E (det Γ_II)² = l! S^{-l} for |I| = l. As 0 < C_ii ≤ 1,
E det² ≤ Σ_{l=0}^n C(n,l) l!(K²/S)^l = Σ_{l=0}^n Π_{i=0}^{l-1}(K²(n-i)/S) ≤ (n+1) exp(Σ_{j=1}^n log_+(K²j/S)).
The function log_+ is nondecreasing, so the sum is ≤ ∫_1^{k} log_+(K²y/S)dy ≤ (S/K²)∫_1^{max(β,1)} log b db = 2S D(β).

**Sphere integral.** Let J_k(u) = R^{k-1}Φ(-u)^{S-k}∫_{Σ_k}(2π)^{-k/2}e^{-|Rω-u1|²/2}dσ(ω), and for θ in [-1/2,1/4] let L_θ(u) = E[1{g+u>0}e^{θ(g+u)²}], g ~ N(0,1). Then for S ≥ 2

  J_k(u) ≤ R e³ e^{-θS/K²} L_θ(u)^k Φ(-u)^{S-k}.   (9)

For ω in Σ_k and u ≥ 0, ρ ↦ ρ^{k-1}e^{uρ1·ω} is nondecreasing, so its value at R is at most R times its integral over [R,R+1/R]. On the shell
𝒮 = {y > 0 : R ≤ |y| ≤ R+1/R} we have 0 ≤ |y|²-R² ≤ 2+1/R² ≤ 3 (since 1/R² = K²/S ≤ 1). Hence

  R^{k-1}∫(2π)^{-k/2}e^{-R²/2+uR1·ω-ku²/2}dσ ≤ R∫_𝒮 (2π)^{-k/2}e^{(|y|²-R²)/2}e^{-|y-u1|²/2}dy ≤ R e^{3/2}∫_𝒮 Πφ(y_i-u)dy.

On 𝒮, 1 ≤ e^{3/2}e^{θ(|y|²-R²)}, since |θ| ≤ 1/2 when θ < 0 and trivially when θ ≥ 0. Enlarging 𝒮 to (0,∞)^k gives (9).

**Closed form.** With c = 1-2θ, completing the square in ∫_0^∞(2π)^{-1/2}e^{θy²-(y-u)²/2}dy gives

  L_θ(u) = c^{-1/2} e^{-(u²/2)(1-1/c)} Φ(u/√c).   (10)

**Combined.** With α = k/S, (9) and C(S,k) ≤ e^{SH(α)} give

  C(S,k) J_k(u) e^{S D(K²α)} ≤ R e³ e^{S T(u,α)}, T = min_{θ∈[-1/2,1/4]} T_θ,   (11)
  T_θ(u,α) = H(α)+(1-α)log Φ(-u)+α log L_θ(u)-θ/K²+D(K²α).

T_θ(u,α) is jointly continuous in (θ,u,α) on [-1/2,1/4]x[0,∞)x[0,1], so T is continuous on [0,∞)x[0,1].

## 5. The exponent is negative off one point

Let F(u) = E(g+u)_+² = (1+u²)Φ(u)+uφ(u), u ≥ 0. F(0) = 1/2, F' = 2E(g+u)_+ > 0, F → ∞. As 1/K² > 1/2 (this uses K < √2), there
is a unique u* > 0 with F(u*) = 1/K². Put α* = Φ(u*). Since F(u)-Φ(u) = u²Φ(u)+uφ(u) > 0 for u > 0,

  β* := K²α* < K²F(u*) = 1.   (12)

**Lemma 4.** T ≤ 0 on [0,∞)x[0,1], and T < 0 except possibly at (u*,α*). Also T(u,α) ≤ -1-u²/8 for all α when u ≥ U_K := (8(3+1/(2K²)))^{1/2}.

*Proof.* Let β = K²α, which is < 2.

*Case β ≤ 1.* D = 0 and L_0 = Φ(u), so T ≤ T_0 = -KL(α|Φ(u)) ≤ 0, strictly unless α = Φ(u). If α = Φ(u), then
∂_θT_θ at θ = 0 is αF(u)/Φ(u)-1/K² = F(u)-1/K². If u ≠ u* this is nonzero, and 0 is interior to [-1/2,1/4], so T < T_0 = 0.
If u = u*, then α = α*.

*Case β > 1.* Take θ = (1-β)/2, which lies in (-1/2,0), so c = β. By (10), the terms free of u in α log L_θ-θ/K²+D are
-(β log β)/(2K²)+(β-1)/(2K²)+(β log β-β+1)/(2K²) = 0. Therefore

  T ≤ H(α)+(1-α)log Φ(-u)+α log Φ(u/√β)-(α u²/2)(1-1/β) ≤ -KL(α|Φ(u))-(α u²/2)(1-1/β) ≤ 0.   (13)

If u > 0 the last term is negative. If u = 0, then α > 1/K² > 1/2 = Φ(0), so KL > 0. In both cases T < 0.

*Large u.* Take θ = -1/2, c = 2: L ≤ e^{-u²/4}, Φ(-u) ≤ e^{-u²/2}, H ≤ log 2, and D(β) ≤ (log 2)/2, because D is nondecreasing in β and
at β = K² ≥ 1 it is (K² log K²-K²+1)/(2K²) ≤ (log K²)/2. So T ≤ 2+1/(2K²)-u²/4 ≤ -1-u²/8 for u ≥ U_K. ∎

(The case β > 1 covers supports so large that the random determinant grows exponentially; its growth D is cancelled exactly by the cost of
|y|² = S/K² for k > S/K² Gaussian coordinates.)

## 6. E N_- is exponentially small

Let τ1² = (1+β*)/2 < 1. Choose r in (0,u*/2], depending only on K, with r ≤ α*/2 and K²(α*+r) ≤ τ1². Let
𝒱 = {|u-u*| < r, |α-α*| < r}. By Lemma 4, continuity and compactness, there is η = η(K) > 0 with T ≤ -η on ([0,U_K]x[0,1]) \ 𝒱. We
may take U_K ≥ u*+r by enlarging U_K.

By (7), E N_- = Σ_k C(S,k)√k ∫_0^∞ [the inner expression with Δ] du. Split it by (u,k/S).

**(i) Outside 𝒱.** By (8), Δ ≤ √k e^{SD}. With (11) the contribution is at most

  Σ_{k=1}^S k R e³ (U_K e^{-ηS}+∫_{U_K}^∞ e^{-S(1+u²/8)}du) ≤ S² R e³ (U_K e^{-ηS}+3e^{-S}).

**(ii) Inside 𝒱, m(ω) ≥ 1/2.** Here β ≤ τ1² < 1, so D = 0, and Cauchy-Schwarz with (8) gives
Δ(m) ≤ √k P(det(C-KΓ) < 0)^{1/2}. Lemma 1 with m0 = 1/2, τ0 = τ1, T0 = K, n = k-1 bounds this probability by C1''e^{-c1''S}, uniformly in m ≥ 1/2.
As T ≤ 0, the contribution is at most S² R e³·2r·(C1'')^{1/2}e^{-c1''S/2}.

**(iii) Inside 𝒱, m(ω) < 1/2.** Now Δ ≤ √k. With 1·ω = √k m(ω), the part of J_k(u) from m < 1/2 is at most
Z e^{uR√k/2}, Z = R^{k-1}Φ(-u)^{S-k}(2π)^{-k/2}e^{-R²/2-ku²/2}σ(Σ_k). By Jensen, J_k(u) ≥ Z exp(uR k ω̄), where ω̄ is the mean of ω_1 over Σ_k.
If g is a standard Gaussian vector in R^k, |g| is independent of g/|g|, so √(2/π) = E|g_1| = E|g|·ω̄ ≤ √k ω̄. Thus
J_k(u) ≥ Z exp(uR√k√(2/π)). As √(2/π)-1/2 > 0.29, the part from m < 1/2 is at most J_k(u)e^{-0.29uR√k}. In 𝒱, u ≥ u*/2 and
k ≥ Sα*/2, so 0.29uR√k ≥ c2 S with c2 = 0.1u*√α*/K. The contribution is at most S² R e³·2r·e^{-c2S}.

**Conclusion.** With R = √S/K, (i) to (iii) give E N_- ≤ C S^{5/2}e^{-cS}, c = min(η,1,c1''/2,c2), where C and c depend only on K. With (4) and
Lemma 2, P(N ≠ 1) ≤ C_K S^{5/2}e^{-c_K S}, c_K = min(η, 1, c1''/2, c2, c1', 2δ²). ∎

## 7. Constants and scope

- All constants depend on K only. c1', c1'', c2, δ are explicit given u*. η(K) comes from compactness and is not explicit.
- The values obtained are extremely small and not optimized; the theorem is a statement about S → ∞ for fixed K. As K → √2 the c_K of this
  proof tends to 0, since δ → 0, u* → 0 and β* → 1. The theorem is not uniform up to √2.
- K < √2 is essential in three places: δ > 0 in Lemma 2, u* > 0 in Section 5, and KL > 0 at u = 0, β > 1 in Lemma 4.
- Existence is included, since N = 1+2N_- ≥ 1 off 𝓗.
- Gaussianity is used for the exact formula, rotation invariance and Gordon's inequality. Other entry laws are not covered.
