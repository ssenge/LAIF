# Near equality in the covariance-corrected entropic uncertainty relation forces closeness to a Gaussian

Labels: PROVED (complete written proof here, using textbook facts and the facts (B), (M), (K) of Section 0, which are proved in [S]), COMPUTED (floating point, no part of a proof), OPEN. References in square brackets are listed at the end. Not peer reviewed.

| Statement | Status |
|---|---|
| Theorem 1: m >= C·D with one universal C > 0, for all pure states of one mode, all delta | PROVED (C not explicit) |
| Theorem 2: for small D the constant is 4 − o(1), uniformly in delta; 4 is optimal for a bound uniform in delta | PROVED |
| Corollary 3: h(x)+h(p) − ln(πe) >= C·D_0, D_0 = infidelity to the untilted Gaussians | PROVED (C not explicit) |
| A numerical value or a good lower bound for C; mixed states; n modes | OPEN |

Theorem 1 answers the question of Physics Commons issue 15762 (PC-91689) [1] with yes. The question was posed there by its proposer; it is not taken from a paper.

## 0. Setting

hbar = 1, [x,p] = i. 𝒮 = pure states (unit vectors) with finite second moments. h is the differential entropy of the law of a quadrature, σ_x², σ_p², σ_xp are the variances and the symmetrised covariance, and Γ is the covariance matrix of R = (x,p). 𝒢 = all pure Gaussians: displaced, squeezed, tilted. For ψ ∈ 𝒮

- G(v) = ln(v+1/(4v)) for 0 < v <= ½, G(v) = 0 for v > ½; δ(ψ) = σ_xσ_p − |σ_xp|;
- m(ψ) = h(x)+h(p) − ln(πe) − G(δ(ψ)). For δ < ½ this is the m of the question; for δ >= ½ it is h(x)+h(p)−ln(πe);
- D(ψ) = 1 − sup_{g∈𝒢}|⟨g,ψ⟩|².

**Theorem 1.** There is a universal C > 0 with m(ψ) >= C·D(ψ) for all ψ ∈ 𝒮.

**Theorem 2.** For each ϱ > 0 there is w_0(ϱ) > 0 with m(ψ) >= (4−ϱ)D(ψ) for all ψ ∈ 𝒮 with D(ψ) <= w_0(ϱ), for every value of δ(ψ). The number 4 cannot be replaced by a larger one, even if only δ < ½ is allowed.

**Used from [S]** (laif/entropic-uncertainty-correlations/PROOF.md; there for n modes and partly for mixed states, here for one mode and pure states).

(B) *The inequality* ([S], Theorem 5, inequality (B)). For every one-mode state with finite second moments h(x)+h(p) >= ln(πe)+G(σ_xσ_p−|σ_xp|). So m(ψ) >= 0 on 𝒮.

(M) *Weak measurement* ([S], Section 1: Lemma 1, Lemma 2, Proposition; and (1) in Section 0 there). Let Q > 0 be a real symmetric 2×2 matrix, F = h(x)+h(p)+Tr QΓ, φ ∈ 𝒮, W = [[0,1],[−1,0]]. For a vector v ∈ R² and ε > 0 let A = v·R, K_± = (cos εA ± sin εA)/√2, p_± = ‖K_±φ‖², φ_± = K_±φ/√p_±. As K_+²+K_−² = 1, this is a measurement with two outcomes of probabilities p_±. One has φ_± ∈ 𝒮 and φ_± → φ in L² as ε → 0. Summed over the two columns v of Γ^{−1/2}, with Γ the covariance matrix of φ,
limsup ε⁻² Σ_vΣ_± p_±[F(φ_±) − F(φ)] <= Tr Q(WΓ⁻¹Wᵀ − 4Γ) <= 0, with equality in the last step only if φ ∈ 𝒢.
(In [S] the entropies contribute at most −Diss_x−Diss_p <= 0 and Tr QΓ contributes the trace; 4Γ >= WΓ⁻¹Wᵀ with equality only for pure Gaussian states.) The statement is for one fixed φ; nothing uniform in φ is claimed or used.

(K) *Compactness* ([S], first part of the proof of Theorem 1, with facts (b) and (c) of Section 0 there). Let Q > 0 and F as in (M). F is bounded below on 𝒮. A sequence of centred states in 𝒮 (means of x and p zero) with F bounded above has bounded second moments; a subsequence converges in L² to a unit vector in 𝒮, along it h(x) and h(p) converge to their values at the limit, and Tr QΓ is lower semicontinuous.

**Facts on G.** g(t) = G(e^t) has g'(t) = tanh(t+ln 2) ∈ (−1,0] and 0 <= g'' <= 1 for t <= −ln 2. So with τ = g'(ln u), u²G''(u) = 1−τ²−τ >= 1 for 0 < u <= ½. G is C¹, convex, non-increasing on (0,∞). Every q >= 0 is −G'(v) for exactly one v ∈ (0,½], and qv = |g'(ln v)| <= 1.

**Tangent functionals.** For v ∈ (0,½], q = −G'(v) and y = (ax ± p/a)/√2, a > 0, let Φ = Φ_{v,y} = h(x)+h(p)+q·Var y. As Var y >= δ, (B) and convexity give Φ >= I_v := ln(πe)+G(v)+qv. Moreover

(1) m(ψ) <= Φ_{v,y}(ψ) − I_v for all v, y, with equality for y with Var_ψ y = δ(ψ) and v = min(δ(ψ),½).

Indeed G(δ) >= G(v) − q(δ−v) and Var y >= δ. An optimal y exists (a² = σ_p/σ_x).

C, C', … are universal constants that may change from line to line; C_θ etc. depend on the index.

## 1. Global from local

**Proposition 1.** Suppose c > 0 and w_0 ∈ (0,1) are such that m(φ) >= c·w_0 for all φ ∈ 𝒮 with D(φ) = w_0. Then m(ψ) >= c·w_0 for all ψ ∈ 𝒮 with D(ψ) >= w_0.

*Proof.* Take ψ with D(ψ) >= w_0, and v, y with equality in (1). For κ > 0 let F = Φ_{v,y}+κTr Γ. This is a functional as in (M), with a matrix Q > 0. D is invariant under displacements and continuous in L², since |sup_g|⟨g,ψ⟩| − sup_g|⟨g,ψ'⟩|| <= ‖ψ−ψ'‖. By (K), F has a minimiser φ on the set {D >= w_0}. Suppose D(φ) > w_0. For small ε all φ_± of (M) are in the set, so F(φ_±) >= F(φ), and (M) gives 0 <= Tr Q(WΓ⁻¹Wᵀ−4Γ) <= 0. Then φ ∈ 𝒢 and D(φ) = 0, a contradiction. So D(φ) = w_0, and by (1)

Φ(ψ)+κTr Γ_ψ >= F(φ) >= Φ(φ) >= I_v+m(φ) >= I_v+c·w_0.

Let κ → 0: m(ψ) = Φ(ψ)−I_v >= c·w_0. ∎

So Theorem 2 with ϱ = 1, and Proposition 1 with c = 3 and w_0 = w_0(1), imply Theorem 1 with C = 3w_0: if D <= w_0 then m >= 3D, and otherwise m >= 3w_0 >= 3w_0D. The rest proves Theorem 2.

## 2. The frame of the best Gaussian

Let φ ∈ 𝒮, 0 < w := D(φ) < 1. The supremum in D is attained, at some g, because ⟨g,φ⟩ → 0 when the parameters of g leave all compact sets. Indeed, for a pure Gaussian g with displacement u and covariance matrix Γ_g, and the vacuum |0⟩ of x and p,
|⟨0|g⟩|² = det(Γ_g+½)^{−1/2}exp(−½uᵀ(Γ_g+½)^{−1}u).
As det Γ_g = ¼, det(Γ_g+½) = ½+½Tr Γ_g. So the right side tends to 0 if Tr Γ_g → ∞, and also if Γ_g stays bounded and |u| → ∞. For a coherent state |α⟩ in place of |0⟩, u is replaced by u minus the displacement of |α⟩, and the same holds. The coherent states span a dense subspace and the g are unit vectors, so ⟨g,φ⟩ → 0 for every φ. m, D and the form of the tangent functionals do not change under displacements and squeezings x → ax, p → p/a. So let g be centred with equal variances s of x and p, s >= ½.

Let |n⟩ be the Fock basis in which g = |0⟩, n̂ the number operator, X, P its quadratures, X_u = cos u·X+sin u·P. In |0⟩ every X_u has variance ½. x and p are √(2s) times such quadratures. We may assume σ_xp <= 0 in g: otherwise replace φ and g by their complex conjugates in the x-representation. This changes p into −p; it maps 𝒮 and 𝒢 onto themselves, preserves h(x), h(p), δ, m and D, and exchanges the two signs in y. Then, rotating the basis,

x = √(2s)X_1, p = −√(2s)X_2, X_1 = X_{ϑ/2}, X_2 = X_{−ϑ/2}, 0 < ϑ <= π/2, sin ϑ = 1/(2s).

This agrees with [x,p] = i, since [X,P] = i gives [X_1,X_2] = −i sin ϑ.

Put χ = cos ϑ ∈ [0,1). For g: δ(g) = d := s(1−χ) = 2s·sin²(ϑ/2) <= ½, attained by the variance of y_0 = √s(X_1−X_2) = 2√s·sin(ϑ/2)P; 2s = d+1/(4d); and −dG'(d) = (1−4d²)/(1+4d²) = χ.

**No levels 1 and 2.** Write φ = √(1−w)|0⟩+√w·η, η a unit vector orthogonal to |0⟩ (the phase of φ is free). |⟨g',φ⟩|² is stationary at g' = g along 𝒢. The tangent vectors are iAg with A ∈ {X, P, X², P², XP+PX}; modulo g they span, over the reals, all complex multiples of |1⟩ and of |2⟩. As ⟨g,φ⟩ ≠ 0, η is orthogonal to |1⟩ and |2⟩. So η has only levels n >= 3, and for any real quadratic polynomial A in X,P

(2) ⟨A⟩_φ = (1−w)⟨A⟩_g+w⟨A⟩_η, and ⟨X_u⟩_φ = w⟨X_u⟩_η.

η has finite second moments.

**Relative entropies.** γ = N(0,½). For a unit vector ψ let R_j(ψ) be the relative entropy of the law of X_j in ψ with respect to γ. Since −∫ρ ln γ is a second moment,

(3) h(x)+h(p) = ln(2πes)+⟨X_1²+X_2²⟩−1−R_1−R_2, in every state.

**The functional for φ.** From here on e denotes the excess defined below, except inside the logarithms ln(πe) and ln(2πes), where it is Euler's number. Let y* = √s(aX_1 ∓ X_2/a) be the optimal y for φ, v = min(δ(φ),½), q* = −G'(v), Φ* = Φ_{v,y*}, d_a = Var_g y* >= d, and

- e = Φ*(g)−I_v = [G(d)−G(v)−G'(v)(d−v)]+q*(d_a−d) >= 0, both terms >= 0;
- Q = X_1²+X_2²−1+q*(y*²−d_a), a quadratic operator with ⟨Q⟩_g = 0.

Φ* >= I_v and (3) give, for **every** unit vector ψ with finite second moments (also for components of φ),

(4) R_1(ψ)+R_2(ψ) <= ⟨Q⟩_ψ+e.

By (1), (2), (3)

(5) m(φ) = w⟨Q⟩_η+e−q*w²⟨y*⟩_η²−R_1(φ)−R_2(φ).

**If everything is matched** (v = d, y* = y_0): X_1²+X_2² = (1+χ)X²+(1−χ)P² and −G'(d)y_0² = 2χP², so Q = κ(2n̂+1)−κ = 2κn̂ with κ = 1+χ ∈ [1,2).

**Lemma 1 (small e means almost matched).** Let E = Q−2κn̂. There is C with: if e <= ε_1 <= 1/100, then ‖Eψ‖ <= Cε_1^{1/4}‖(n̂+1)ψ‖ for all ψ in the domain of n̂, and |⟨E⟩_ψ| <= Cε_1^{1/4}⟨n̂+1⟩_ψ for all ψ ∈ 𝒮. Also q*w²⟨y*⟩_η² <= C(√ε_1+w)w if w <= ½.

*Proof.* u²G'' >= 1 on (0,½] gives G(d)−G(v)−G'(v)(d−v) = ∫_v^d(d−u)G''(u)du >= d/v−1−ln(d/v). So |d/v−1| <= C√ε_1. Hence |q*d−χ| <= q*v|d/v−1|+|g'(ln v)−g'(ln d)| <= C√ε_1. With β* = q*d_a we get |β*−χ| <= C√ε_1, because q*(d_a−d) <= ε_1.

Write y* = √(2d_a)X_{u*}, y_0 = √(2d)X_{π/2}. Then E = 2β*X_{u*}²−2χP²−(β*−χ). Let σ = |cos u*|, the size of the X-component of X_{u*}. X_{u*}²−P² is a combination of X², P² and XP+PX with coefficients at most σ, and ‖X²ψ‖, ‖P²ψ‖, ‖(XP+PX)ψ‖ <= 2‖(n̂+1)ψ‖. So ‖Eψ‖ <= C(|β*−χ|+β*σ)‖(n̂+1)ψ‖, and in the same way for the forms. It remains to bound β*σ.

- *Upper sign*, y* = √s[(a−1/a)cos(ϑ/2)X+(a+1/a)sin(ϑ/2)P]. Then d_a−d = ½s(a−1/a)² and σ² = s(a−1/a)²cos²(ϑ/2)/(2d_a) <= (d_a−d)/d_a. So β*σ² <= q*(d_a−d) <= ε_1 and β*σ <= √(β*ε_1) <= C√ε_1.
- *Lower sign*, y* = √s[(a+1/a)cos(ϑ/2)X+(a−1/a)sin(ϑ/2)P]. Then d_a−d = ½s(a−1/a)²+2sχ and β*σ² = ½q*s(a+1/a)²cos²(ϑ/2) <= q*[½s(a−1/a)²+2s] <= (1+1/χ)q*(d_a−d) <= 2ε_1/χ. If χ >= √ε_1, this is at most 2√ε_1 and β*σ <= Cε_1^{1/4}. If χ < √ε_1, then β* <= C√ε_1 and σ <= 1.

*Last claim.* Let q* > 0, so v = δ(φ) = Var_φ y*. With Y = ⟨y*²⟩_η, (2) gives v >= (1−w)d_a+wY−w²Y = (1−w)(d_a+wY). As v <= (1+C√ε_1)d and d_a >= d, wY <= C(√ε_1+w)d. So q*w²⟨y*⟩_η² <= w·q*·wY <= C(√ε_1+w)w, since q*d <= C. ∎

## 3. High levels cost much less than the budget

For a unit vector η and 0 < w <= 1 let u_j be the density of the law of X_j in η relative to γ, V_j = ln₊(w·u_j) as a function of X_j, and S_j(η;w) = ∫u_jV_j dγ = ⟨V_j⟩_η.

**Lemma 2.** Let (4) hold for some e >= 0. For all η and w <= 1: S_1+S_2 <= ⟨Q⟩_η+e+2ln 2.

**Lemma 3.** There are universal τ_0, c_0 ∈ (0,1) with the following property. Let (4) hold with e <= 1, and let ‖(Q−2κn̂)ψ‖ <= τ_0‖(n̂+1)ψ‖ for all ψ in the domain of n̂ and |⟨Q−2κn̂⟩_ψ| <= τ_0⟨n̂+1⟩_ψ for all ψ ∈ 𝒮. Then for every unit η ∈ 𝒮 with only levels n >= M >= 1, and 0 < w <= 1,

S_1(η;w)+S_2(η;w) <= ⟨Q⟩_η−c_0·min(M, ln(1/w))+3.

*Proof of both.* Fix η and the functions V_j. Let L_j = {V_j > 0}, Λ = ln(1/w). By the variational formula for relative entropy, for every unit ψ ∈ 𝒮 and every function U_j bounded above by x²+const,
Σ_j⟨U_j(X_j)⟩_ψ <= Σ_jR_j(ψ)+Σ_j ln∫e^{U_j}dγ.
η is a bounded function in each representation, so V_j <= X_j²+C_η. First take U_j = V_j: ∫e^{V_j}dγ = ∫max(1,wu_j)dγ <= 2. Then take U_j = V_j+Λ·1_{L_j}: ∫e^{U_j}dγ <= 1+w^{−1}∫_{L_j}wu_j dγ <= 2. Define the quadratic form

T(ψ) := ⟨ψ,(Q−V_1−V_2)ψ⟩+(e+2ln 2)‖ψ‖²

for all vectors ψ with finite second moments, unit or not. With (4), T(ψ) >= 0 and T(ψ) >= Λ·Σ_j⟨1_{L_j}⟩_ψ for all unit ψ ∈ 𝒮. By homogeneity T(ψ) >= 0 for all vectors ψ with finite second moments. The first statement at ψ = η is Lemma 2.

For Lemma 3 let μ_j = ⟨1_{L_j}⟩_η and μ_0 = 1/400.

*Case μ_1+μ_2 > μ_0.* Then T(η) >= μ_0Λ.

*Case μ_1+μ_2 <= μ_0.* T is a positive semidefinite Hermitian form on the space of vectors with finite second moments. Use the Cauchy-Schwarz inequality |T(η,ξ)|² <= T(η)T(ξ) with

ξ = n̂^{−1}η,

which lies in the domain of n̂.

- *T(ξ) is small.* As V_j >= 0 and e+2ln 2 <= 3, T(ξ) <= 2κ⟨ξ,n̂ξ⟩+τ_0⟨ξ,(n̂+1)ξ⟩+3‖ξ‖² <= 9⟨η,n̂^{−1}η⟩ <= 9/M.
- *T(η,ξ) is not small.* ⟨η,2κn̂ξ⟩ = 2κ >= 2. Next |⟨η,(Q−2κn̂)ξ⟩| <= τ_0‖(n̂+1)n̂^{−1}η‖ <= 2τ_0. The constant term is >= 0. In the representation of X_j, V_j = ln₊(√π·w|η|²e^{x²}) <= x²+ln₊|η|²+1. On L_j, which has mass μ_j under |η|²,
 |⟨η,V_jξ⟩| <= √μ_j(‖X_j²ξ‖+‖ξ‖)+‖ξ‖_∞∫_{L_j}|η|ln₊|η|²dx <= √μ_j(4+1)+2μ_j <= 7√μ_j.
 Here ‖X_j²ξ‖ <= ‖(2n̂+2)n̂^{−1}η‖ <= 4; t·ln₊t² <= t²; and ‖ξ‖_∞² <= ‖ξ‖‖ξ'‖ <= ⟨ξ,(2n̂+1)ξ⟩^{1/2} <= √3, where ξ' is the derivative in the representation of X_j, i.e. the conjugate quadrature.
 With τ_0 = 1/100 we get Re T(η,ξ) >= 2−0.02−7(√μ_1+√μ_2) >= 2−0.02−0.7 > 1.

So T(η) >= M/9.

In both cases S_1+S_2 = ⟨Q⟩_η+e+2ln 2−T(η) <= ⟨Q⟩_η+3−min(M/9,Λ/400). ∎

*Remark.* For a distant small bump (weight w, coherent state far away) (4) is nearly an equality for the bump alone, whatever its energy. Lemma 3 finds the gain ln(1/w) there. The vector ξ = n̂^{−1}η is what makes the estimate independent of how the energy of η is spread over the levels.

## 4. The local bound (proof of Theorem 2)

Let f_j = φ/g in the representation of X_j, where g is the real function π^{−1/4}e^{−x²/2}. Since ∫|f_j|²dγ = 1, R_j(φ) = ∫E(|f_j|)dγ with E(t) = t²ln t²−t²+1 >= 0 (always written with its argument; E without argument is the operator of Lemma 1).

**Lemma 4.** For complex z, z_1, z_2 and 0 < θ <= ¼:
(a) E(|1+z|) <= C|z|²+|z|²ln₊|z|².
(b) If |z_1| <= θ: E(|1+z_1+z_2|) <= 2(Re z_1)²+Cθ|z_1|²+C_θ|z_2|²+|z_2|²ln₊|z_2|².
(c) If |z_1| > θ: E(|1+z_1+z_2|) <= C_θ|z_1|⁵+C|z_2|²+|z_2|²ln₊|z_2|².

*Proof.* E(1) = E'(1) = 0, E''(1) = 4.
(a) For |z| <= ½ use Taylor's formula and ||1+z|−1| <= |z|. For r = |z| > ½: E <= 1 if |1+z| <= 1, and otherwise E <= (1+r)²ln(1+r)²+1 <= r²ln₊r²+Cr².
(b) Let z = z_1+z_2. If |z_2| <= θ, then |z| <= ½ and |1+z|−1 = Re z+O(|z|²), so E <= 2(Re z)²+C|z|³ <= 2(Re z)²+2Cθ|z|²; now (Re z)² <= (Re z_1)²+θ|z_1|²+(1+1/θ)|z_2|². If |z_2| = r > θ, use (a) with |z| <= r+θ <= 2r and (r+θ)²ln₊(r+θ)² <= r²ln₊r²+Cr²; the left side vanishes unless r >= ¾.
(c) Let a = |z_1| > θ, r = |z_2|. If r <= max(a²,1), then |z| <= C_θ·max(a,a²), and (a) gives E <= C_θa⁵. If r > max(a²,1), then |z| <= r+√r, and (r+√r)²ln(r+√r)² <= r²ln r²+Cr²; use (a). ∎

Let w <= ¼ and s_0 = 1−√(1−w) ∈ [0,w]. Then f_j = 1−s_0+√w·k_j with k_j = η/g, ∫|k_j|²dγ = 1, ∫k_j dγ = 0.

**4.1 Case e > ε_1** (ε_1 ∈ (0,1/100] any fixed number). Apply Lemma 4 (a) to z = √w·k_j−s_0. With r = √w|k_j| one has (r+w)²ln₊(r+w)² <= r²ln₊r²+Cr². So R_j(φ) <= Cw+w·S_j(η;w). By Lemma 2, R_1(φ)+R_2(φ) <= w(⟨Q⟩_η+e+C). For q* > 0, v = δ(φ) >= w(1−w)⟨y*²⟩_η as in the proof of Lemma 1, and q*v <= 1, so q*w²⟨y*⟩_η² <= w/(1−w) <= 2w. By (5)

(6) m(φ) >= (1−w)e−Cw.

This exceeds ε_1/2 and 4w as soon as w <= cε_1.

**4.2 Case e <= ε_1.** Given ϱ ∈ (0,1), choose in this order: θ small; A = C_θ+10 with the constant C_θ of (9) below; M with c_0(M+1) >= A+3; ε_1 small; w_0 small. For ε_1 small, Lemma 1 gives the hypotheses of Lemma 3, and τ := Cε_1^{1/4} is as small as we like.

Split η = η_1+η_2, η_1 the part in the levels 3 <= n <= M, η_2 the part in n > M, ν = ‖η_2‖². Write η_1 = Σc_n|n⟩ and k_j = k_{1,j}+k_{2,j}.

*High part.* S_j(η_2;w) := ∫|k_{2,j}|²ln₊(w|k_{2,j}|²)dγ = ν·S_j(η_2/√ν; wν). Lemma 3 with wν in place of w, and ln(1/w) >= M+1, gives

(7) S_1(η_2;w)+S_2(η_2;w) <= ⟨η_2,Qη_2⟩−Aν.

*Low part.* In the representation of X_j, |n⟩/g is, up to sign, e^{∓inϑ/2} times a real orthonormal polynomial h_n in L²(γ). So

(8) 2Σ_j∫(Re k_{1,j})²dγ = Σ_n2[Re(c_ne^{−inϑ/2})²+Re(c_ne^{inϑ/2})²] <= Σ_n2(1+|cos nϑ|)|c_n|²,

where Re(·)² means the square of the real part; indeed the bracket is |c_n|²+|c_n|²cos(nϑ)cos(2arg c_n).

*Sum.* Apply Lemma 4 (b), (c) with z_1 = √w·k_{1,j}−s_0 and z_2 = √w·k_{2,j}. As ∫k_{1,j}dγ = 0, ∫(Re z_1)²dγ <= w∫(Re k_{1,j})²dγ+w². Also ∫|z_1|²dγ <= 2w and ∫|z_1|⁵dγ <= C_Mw^{5/2}, because k_{1,j} is a polynomial of degree <= M with norm <= 1. Hence

(9) R_1(φ)+R_2(φ) <= w[Σ_n2(1+|cos nϑ|)|c_n|²+Cθ+C_θν+S_1(η_2;w)+S_2(η_2;w)+C_{θ,M}√w].

*Conclusion.* Q differs from the diagonal operator 2κn̂ by E, so ⟨Q⟩_η >= Σ_n2κn|c_n|²−Cτ(M+1)+⟨η_2,Qη_2⟩; for the mixed term use |⟨η_2,Eη_1⟩| <= τ(M+1); η_1 has finitely many levels, so it lies in the domain of n̂. Insert this, (7), (9) and Lemma 1 in (5):

m(φ) >= e+w[Σ_n(2κn−2(1+|cos nϑ|))|c_n|²+10ν−Cθ−Cτ(M+2)−C_{θ,M}√w].

**The gap.** 2(1+cos ϑ)n−2(1+|cos nϑ|) >= 4 for n >= 3 and 0 < ϑ <= π/2. For n >= 4 the left side is at least 2n−4 >= 4. For n = 3 it is 4+6χ−2|cos 3ϑ|, and |cos 3ϑ| = χ|4χ²−3| <= 3χ.

As Σ|c_n|² = 1−ν, the bracket is at least 4−Cθ−Cτ(M+2)−C_{θ,M}√w. With the choices above,

(10) m(φ) >= (4−ϱ)w+e.

This and 4.1 prove the first part of Theorem 2; no constant depends on ϑ, that is on d. ∎

**4 is optimal.** Fix ϑ ∈ (0,π/2), so d < ½, and φ = √(1−w)|0⟩+√w·e^{iα}|3⟩ with α such that (8) is an equality. By (1) with the matched tangent v = d, y = y_0, for which Q = 2κn̂ and e = 0, and as ⟨y_0⟩_φ = 0, m(φ) <= 6κw−R_1(φ)−R_2(φ). Here f_j = 1+√w·(polynomial)+O(w), so R_j(φ) = 2w∫(Re k_j)²dγ+o(w). So m(φ) <= w(4+6χ−2|cos 3ϑ|)+o(w).

D(φ) = w for small w: let g' ∈ 𝒢 and ε² = 1−|⟨0|g'⟩|². For small ε, |⟨3|g'⟩| <= Cε², because 𝒢 is a smooth manifold with tangent space at |0⟩ in the levels <= 2. So |⟨g',φ⟩|² <= (1−w)(1−ε²)+2√w·Cε²+C²wε⁴ <= 1−w for small w. For ε >= ε_0 > 0, |⟨g',φ⟩|² <= (√(1−ε_0²)+√w)² < 1−w for small w.

δ(φ) → d < ½ as w → 0. Let first w → 0 and then ϑ → π/2: m/D comes arbitrarily close to 4. ∎

## 5. The case without covariance term

**Corollary 3.** Let m_0 = h(x)+h(p)−ln(πe), and D_0(ψ) = 1−sup|⟨g,ψ⟩|² over the Gaussians with σ_xp = 0. Then m_0 >= C·D_0 on 𝒮, with a universal C > 0.

*Proof.* m_0 >= m, so m_0 >= C >= C·D_0 if D(ψ) >= w_0, by Section 1. Let w = D(ψ) < w_0 and g the best Gaussian in 𝒢. Repeat Sections 2 to 4 for φ = ψ with v = ½, q* = 0 and any y*: then Φ*−I_v = m_0 and e = G(d). (4) and (5) hold, the latter with m_0 in place of m. Lemma 1 holds: its proof uses the relation between v and δ(φ) only for the last claim, which is trivial for q* = 0. So (6) and (10) give m_0 >= c(w+G(d)) if G(d) <= ε_1, and m_0 >= ε_1/2 otherwise. In the second case we are done as D_0 <= 1. In the first case compare g ~ exp(−(a+ib)x²/2) with g_0 ~ exp(−ax²/2), same centre: |⟨g_0,g⟩|² = (1+b²/(4a²))^{−1/2} and G(d) = ln 2s = ½ln(1+b²/a²), so 1−|⟨g_0,g⟩|² <= ½ln(1+b²/(4a²)) <= G(d). As (1−|⟨·,·⟩|²)^{1/2} is a metric on rays, D_0(ψ) <= (√w+√G(d))² <= 2w+2G(d). ∎

(For w = 0 everything is explicit: m_0 = G(d).)

## 6. Relation to earlier work

- The question is from [1]. The inequality (B) was conjectured in [2]; the first public proof known to us is [3]. The proof used here is the one in [S].
- [4] proves stability of the Hausdorff-Young inequality for each fixed 1 < p < 2, with constants that depend on p, in every dimension and for twisted versions. We saw no rate for p → 2 there, neither in the statements nor in the proof: the local part uses a trace expansion with constants that depend on the exponent, and the global constant has no stated dependence on p. We did not try to extract a rate. [4] does not treat h(x)+h(p), the covariance correction G, or tilted Gaussians as extremals of a corrected inequality, and it is not used here.
 Two ideas are related and should be credited. First, the global step of [4] stops a Gaussian localization when the distance reaches a small level, which reduces the global bound to the local one. Proposition 1 has the same aim, done by minimisation on {D >= w_0} instead of a stopping time. Second, both local parts choose the nearest Gaussian so that low Hermite levels vanish; this is a standard step in stability proofs.
- To our knowledge new: Theorems 1 and 2, Corollary 3, Lemma 3.

## 7. Open

1. An explicit C. All constants above can in principle be computed, but C = 3w_0 would be extremely small. COMPUTED, not certified: a state with δ = 1.667, D = 0.502 and m/D = 1.003, and one with δ = 0.402, D = 0.470 and m/D = 2.593. So, as floating-point upper bounds, the best constant is at most about 1.01 over all δ and at most about 2.6 for δ < ½. The second value is the lowest found for δ < ½. Both presuppose that the numerical search found the best Gaussian; if it missed it, the true D is smaller and the true ratio larger.
2. Mixed states (distance to pure Gaussians, or to mixtures of them), n modes, infinite second moments.
3. Stability for the stronger inequality (A) of [S], Theorem 5, with the entropy power N(y) in place of Var y. It does not follow from Theorem 1.

## 8. Computed (support only)

`sim/check.py`, about five seconds on one core:
- Two states with explicit coefficients: δ = 1.667, m = 0.5038, D = 0.502, m/D = 1.003; and δ = 0.402, m = 1.2196, D = 0.4703, m/D = 2.593. D is found by a grid over all four parameters of the Gaussian and local searches from the best 20 grid points. The states come from separate numerical searches, which the program does not repeat; these do not give reliable minima.
- Local constant for √(1−w)|0⟩+√w|3⟩ with the best phase: at w = 1e−4, m/w = 3.997, 4.382, 8.500, 8.016 at ϑ = π/2, 1.2, 0.6, 0.05; the limits for w → 0 are 4.000, 4.381, 8.498, 8.015.
- (4) with random mismatched v, y*: 1500 cases, smallest slack 0.012, no violation.
- Lemma 3, matched case, 1500 random η: T(η) >= Λ(μ_1+μ_2) holds (smallest slack 1.78), and T(η) >= min(M/9, Λ/400) holds by a factor of about 50.
- Gap: the minimum over 3 <= n <= 40 is 4. u²G'' >= 1 on (0,½].
- The overlap formula of Section 2 for 200 random Gaussians.
- m_0/D_0 over 150 random states: smallest 1.20.

## References

- [S] Entropies of quadratures of n modes: Gaussian minimisers, a sharp uncertainty relation with position-momentum correlations, equality cases. laif/entropic-uncertainty-correlations/PROOF.md. Used: Section 0 (fact (1), facts (b), (c)), Lemma 1, Lemma 2, Proposition (dissipation), proof of Theorem 1, Theorem 5 (B).
- [1] GitHub, repository OpenRSI-Foundation/physics-commons, issue 15762 (PC-91689), 31 December 2026.
- [2] Entropic uncertainty relations incorporating position-momentum correlations. arXiv 2612.43831 (2026).
- [3] GitHub, repository NetRxn/SK_EFT_Hawking, issue 877 (30 December 2026).
- [4] Dimension-free quantitative stability of Euclidean twisted Young and arbitrary-skew Weyl Hausdorff-Young inequalities. Hexagon preprint 2612.05871v1, hexagonmath.org (2026).
