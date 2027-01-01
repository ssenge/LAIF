# Recovery of Gaussian latents with L1 and other invariance losses

Written 27 Dec 2026.

Joint-embedding models with a Gaussian target recover Gaussian latents up to a rotation if the invariance loss is the squared error [1]. In practice L1 and smooth L1 losses are common too. Which losses keep the guarantee is part of an open direction in [2, Section 7], which suggests that other powers may need targets with heavier tails. This page answers the question of recovery for Gaussian latents and the Gaussian target, for the losses below.

- Every power |v|ʳ with r ≥ 1, the coordinatewise L1 loss and smooth L1 keep the guarantee: the minimizers are exactly the linear encoders, which are the rotations of the latents if the embedding has as many coordinates. It still holds with any learned predictor.
- For 0 < r < 1, and for every continuous even nonconstant loss that grows slower than linearly, it fails. Every linear encoder can be improved by an arbitrarily small change.
- The guarantee is much weaker for L1 near the optimum. For one output coordinate and an excess loss ε, the squared distance to a linear encoder can be of order 1/log(1/ε). For the squared error it is at most of order ε.
- If the latents have different persistences, the choice of loss matters. A coordinatewise L1 loss singles out the separate latents among the linear encoders. With the norm |v|ʳ, r ≠ 2, no linear encoder of all latents is even a stationary point.

## Setting

z ∼ N(0, I_n) and z′ = ρz + √(1 − ρ²)η with independent η ∼ N(0, I_n) and 0 < ρ < 1. An encoder is a measurable map h: ℝⁿ → ℝᵐ, m ≤ n, with h(z) ∼ N(0, I_m). It is *linear* if h(z) = Qz almost surely, QQᵀ = I_m. The loss is E Ψ(h(z′) − h(z)). ξ, ξ_m are standard normal in ℝ and ℝᵐ, φ and Φ the density and distribution function of ξ, γ the law of z.

*Class C.* Ψ(v) = ∫ ψ_ω(⟨v, θ_ω⟩) dP(ω) with convex ψ_ω: ℝ → ℝ and θ_ω ∈ ℝᵐ∖{0}, absolutely convergent for every v, and E Ψ(√(2(1 − ρ))ξ_m) < ∞. The *directions span* if no proper subspace contains θ_ω for almost all ω with ψ_ω not affine. Members with spanning directions are |v|₂ʳ for r ≥ 1, Σ|v_i|ʳ for r ≥ 1 and the coordinatewise smooth L1 loss.

## Results

**Theorem 1.** Let Ψ be in class C with spanning directions.
(a) The minimizers of E Ψ(h(z′) − h(z)) are exactly the linear encoders.
(b) If all ψ_ω are even, then E Ψ(h(z′) − g(z)) ≥ E Ψ(√(1 − ρ²)ξ_m) for every encoder h and every measurable g, with equality only for h(z) = Qz and g = ρh. So with any learned predictor g = P(h(z)) the same encoders are optimal.

If the directions do not span, some nonlinear encoder has the same loss as the linear ones.

**Theorem 2.** Let Ψ be continuous with Ψ(v) = o(|v|) and let its even part be nonconstant, for example |v|₂ʳ with 0 < r < 1 or any bounded, continuous, even and nonconstant loss. For all m ≤ n and every linear encoder Qz there are encoders h_δ with sup|h_δ − Qz| → 0 and strictly smaller loss.

**Proposition 3.** If m < n and 0 < r < 1, the smallest value of E|h(z′) − h(z)|₂ʳ divided by its value at linear encoders tends to 0 as ρ → 1.

**Theorem 4 (stability for L1).** Let m = 1, ε = E|h(z′) − h(z)| − E|√(2(1 − ρ))ξ| and D = 1 − |E z h(z)|², the squared distance of h to the linear functions.
(a) D ≤ C/log(2 + ρ(1 − ρ)/ε) with a universal constant C.
(b) For n ≥ 2 and fixed ρ this is sharp up to the constant: there are h_a with D ≥ ca² and ε ≤ C exp(−1/(8a²))/a as a → 0.

For the squared error with excess ε, D ≤ ε/(2ρ(1 − ρ)); compare [1, Theorem 3] and [2, Theorem 4.4].

**Theorem 5 (different persistences).** Let z′_i = ρ_i z_i + √(1 − ρ_i²)η_i with 1 > ρ_1 ≥ ... ≥ ρ_n > 0.
(a) For m = 1 and every convex, not affine ψ with finite loss, the minimizers of E ψ(h(z′) − h(z)) are exactly h(z) = ⟨u, z⟩ with |u| = 1 and u_i = 0 whenever ρ_i < ρ_1.
(b) Let the ρ_i be distinct and Ψ(v) = Σχ(v_i²) with χ increasing, concave and not affine, for example L1 or smooth L1. Among linear encoders the minimizers are exactly z_1, ..., z_m up to order and signs. For the squared error all their rotations tie.
(c) Let m = n ≥ 2, Ψ = |v|₂ʳ with r ≥ 1, r ≠ 2, and let the ρ_i not all be equal. Then no linear encoder is a stationary point: the loss has a nonzero derivative along a smooth flow of maps that preserve the normal law. So none is a local minimizer.

**Theorem 6 (sphere).** Let z be uniform on S^{d−1}, d ≥ 2, and let (z, z′) have the density K(⟨z, z′⟩) with respect to the product law, with K bounded and strictly increasing. Let h: S^{d−1} → S^{d−1} preserve the uniform law and Ψ = |v|₂ʳ or Σ|v_i|ʳ, r ≥ 1. The minimizers of E Ψ(h(z′) − h(z)) are exactly h(z) = Qz with Q ∈ O(d).

**Scope.** Population losses, exact Gaussian latents and embeddings (uniform ones in Theorem 6), equal persistences in Theorems 1 to 4. Nothing was trained. Theorem 2 does not say how much can be gained for m = n; in a small numerical search in dimension one the gain was below 0.2 %. Convex losses outside class C, such as the maximum norm for m ≥ 3, are open, and so are losses that are not convex and grow linearly or faster, and the global minimizers over all encoders in Theorem 5 for m ≥ 2. The results do not say which target is best for latents that are not Gaussian.

The inequalities in Theorems 1, 5(a) and 6 are short consequences of rearrangement inequalities, that of Borell [3] and that of Baernstein and Taylor [4], applied to the level sets of one-dimensional projections. The equality cases of Borell's inequality are known as well [6]. The same step for the squared error, applied to pairs of upper level sets, is used for another JEPA objective in [7]. For a single set of fixed measure, [5] bounds the deficit from below by the first power of the centroid defect up to a logarithm, with constants that depend on the measure. The proof of Theorem 4 uses a weaker power with constants that are uniform over all level sets. For the squared error, recovery on the uniform sphere is a case of [2, Theorem 4.3]; new in Theorem 6 are the other powers and general increasing K.

## Proofs

### The inequality for sets, with its remainder

For measurable F, G: ℝⁿ → [0, 1], not almost surely 0 or 1, let S = E F(z)G(z′) and let S* be the value for two parallel half-spaces of the same measures with the same orientation. Borell's inequality is S ≤ S*. The following form with a remainder is proved by stochastic calculus, as in [5].

Let W be a Brownian motion in ℝⁿ, M_t = E[F(W_1) | W_t], N_t the same for G, a = Φ⁻¹(M), b = Φ⁻¹(N), I = φ∘Φ⁻¹, V = √(1 − t)∇M/I(M), U = √(1 − t)∇N/I(N), σ_t = (ρ − t)/(1 − t), and K_σ the density of two standard normal variables with correlation σ. Then

    (1)  S* − S = E ∫_0^ρ K_{σ_t}(a_t, b_t)/(2(1 − t)) · [|V − U|² + (1 − σ_t)(2 − |V|² − |U|²)] dt,  |V|, |U| ≤ 1.

*Proof.* √(1 − t)∇M = E[ξ_n F(w + √(1 − t)ξ_n)]. For a unit vector e, E[⟨ξ_n, e⟩F̃] is largest for given E F̃ exactly at the indicator of a half-space {⟨ξ_n, e⟩ > c}, with value I(E F̃). So |V| ≤ 1, and |V_0| = 1 if and only if F is almost surely the indicator of a half-space with inner normal V_0. Write z = W_ρ + √(1 − ρ)ξ, z′ = W_ρ + √(1 − ρ)ξ′ with independent ξ, ξ′, so S = E M_ρN_ρ. Let J_σ(x, y) be the probability that two standard normal variables with correlation σ are below Φ⁻¹(x) and Φ⁻¹(y), and u(t, x, y) = J_{σ_t}(x, y). Then u(ρ, x, y) = xy and u(0, M_0, N_0) = S*. We have I(x)²J_xx = I(y)²J_yy = −σK, I(x)I(y)J_xy = K, ∂_σJ = K and σ′ = −(1 − σ)/(1 − t). By Itô's formula the drift of u(t, M_t, N_t) is −K/(2(1 − t))·[|V − U|² + (1 − σ)(2 − |V|² − |U|²)]. J_x and J_y are in [0, 1], and the gradients are bounded on [0, ρ], so the stochastic integral is a martingale. ∎

*Equality.* If S = S*, the integrand vanishes near t = 0, so V_0 = U_0 and |V_0| = 1: F and G are indicators of parallel half-spaces with the same orientation. This is the equality case of [6].

### Theorem 1

(a) Tangents: convexity gives |ψ_ω′(0)||⟨v, θ_ω⟩| ≤ Σ_±|ψ_ω(±⟨v, θ_ω⟩) − ψ_ω(0)|, so ψ_ω(0) and ψ_ω′(0)|θ_ω| are integrable in ω, the linear parts have mean zero, and one can integrate the nonnegative remainders slice by slice. Let |θ| = 1, f = ⟨h, θ⟩ ∼ N(0, 1), f′ = f(z′) and A_τ = {f > τ}. A convex ψ is an affine function plus ½∫|v − s|dψ″(s), up to the usual splitting at 0, and |x − y − s| = ∫[1{x > τ + s, y ≤ τ} + 1{x ≤ τ + s, y > τ}]dτ. With def(A, B) = S*(A, B) − S(A, B),

    (2)  E ψ(f′ − f) − E ψ(√(2(1 − ρ))ξ) = ∫dψ″(s) ∫dτ def(A_{τ+s}, A_τ) ≥ 0,

since the other terms depend only on the law of f. If this is 0 and ψ is not affine, then for some s and almost all τ the set A_τ is a half-space of measure Φ(−τ). Nested half-spaces are parallel with the same orientation, so A_τ = {⟨u, z⟩ > τ} for one u, and f = ⟨u, z⟩. If the directions span, m independent ones give h = Qz, and the law of h gives QQᵀ = I.

If they do not span, they lie in e^⊥ for a unit vector e. Take h = Qz and replace its component x = ⟨h, e⟩ by x·sgn(|x| − 1). Law and loss do not change.

(b) Let k = ⟨g, θ⟩ and let k* be its nondecreasing rearrangement on (ℝ, γ_1). As in (2), E ψ(f(z′) − k(z)) ≥ E ψ(z_1′ − k*(z_1)). Given z_1, z_1′ − k* = √(1 − ρ²)ξ + ρz_1 − k*(z_1). The function c ↦ E ψ(c + √(1 − ρ²)ξ) is finite, as 1 − ρ² < 2(1 − ρ), and it is even and strictly convex, as its second derivative is ψ″ convolved with a normal density. So the loss is at least E ψ(√(1 − ρ²)ξ), with equality only for k*(x) = ρx. Then all level sets of k are nontrivial and the equality case gives f = ⟨u, z⟩, k = ρ⟨u, z⟩. With m independent directions h = Qz and g = ρh. ∎

### Theorem 2

(z, z′) is exchangeable, so only the even part of Ψ counts. Let Ψ be even, and by rotation Qz = (z_1, ..., z_m) =: x. The function F(v) = E Ψ(v + √(1 − ρ²)ξ_m) is smooth, F(v) = o(|v|), and it is not constant, since convolution with a normal density is injective on functions of polynomial growth. A convex function that is o(|v|) is constant. So ∂_e²F(v) < 0 for some v and some unit vector e. Put p = v/(1 − ρ).

Let I be a cube of side δ at p with one axis along e, and T the map that moves only the coordinate along e, from its interval to the adjacent interval of the same normal measure by the quantile map. Let S = T on I, S = T⁻¹ on T(I), and the identity elsewhere. Then h_δ = S(x) is exactly normal, |S − id| = O(δ), and with κ = P(x ∈ I), of order δᵐ, U = I ∪ T(I) and q the joint density relative to the product law,

    loss(h_δ) − loss(Qz) = 2 E[1_U(x)(F(Sx − ρx) − F(x − ρx))] + R,
    R = E_{x,y independent}[1_U(x)1_U(y) q(x, y)(Ψ(Sy − Sx) − Ψ(y − Sx) − Ψ(Sy − x) + Ψ(y − x))].

Pairing x ∈ I with Tx makes the first term 2ρ E[1_I(x) ∬_{[x_e, (Tx)_e]²} ∂_e²F] = 2ρδ²κ(∂_e²F(v) + o(1)). S preserves the normal law on U, so for constant q the four parts of R cancel. As q varies by O(δ) on U × U, |R| ≤ Cδκ²w(Cδ), with w the modulus of continuity of Ψ near 0. So R/(δ²κ) = O(δ^{m−1}w(Cδ)) → 0, and the change is negative for small δ. ∎

### Proposition 3

Let ε = √(2(1 − ρ)). The value at linear encoders is cεʳ.

*Cubes.* For j = 0, 1, ... split [0, 1)ⁿ into 2^{mnj} cells of side 2^{−mj} and [0, 1)ᵐ into 2^{mnj} cells of side 2^{−nj}, and match children to children by bijections. The limit G: [0, 1)ⁿ → [0, 1)ᵐ preserves the uniform law, and points in the same cell of level j have images at distance at most √m·2^{−nj}. If u, u′ are uniform and separated by any given hyperplane {u_i = x} with probability at most Cε, they are in different cells of level j with probability at most Cε2^{mj}. So E|G(u′) − G(u)|ʳ ≤ CΣ_j 2^{−nrj}min(1, ε2^{mj}) = O((ε + ε^{nr/m})log(1/ε)) = o(εʳ), as r < 1 < n/m.

*Normal variables.* Fix R and let E be the event that (z_1, ..., z_m) ∈ [−R, R]ᵐ. Off E put h(z) = (z_1, ..., z_m). On E map z_1, ..., z_m by their distribution functions conditioned to [−R, R] and the other coordinates by Φ to the cube, apply G, and go back to [−R, R]ᵐ by the inverse conditioned distribution functions, which are Lipschitz. Pairs with both points in E contribute o(εʳ). Pairs with one point in E have probability O(ε) and contribute O(ε^{1−1/p}) for every p by Hölder's inequality, which is o(εʳ). The other pairs contribute at most Cεʳ√P(Eᶜ). Let ρ → 1 and then R → ∞. ∎

### Theorem 4

Let v_τ = E z1{h > τ} = φ(τ)V_τ, so that |V_τ| ≤ 1 and E z h = ∫v_τ dτ. Then

    (3)  D = ∬ φ(τ)φ(τ′)(1 − V_τ·V_τ′) dτ dτ′,

while by (2) ε = 2∫def(A_τ, A_τ)dτ.

*One set.* Let G_0(τ) = φ(τ)² − |v_τ|². Then def(A_τ, A_τ) ≥ ½ρ(1 − ρ)G_0(τ)². Indeed K_σ(a, a) ≥ φ(a)², so by (1) def ≥ (1 − ρ)∫_0^ρ G(t)dt with G(t) = E[I(M_t)² − (1 − t)|∇M_t|²] ≥ 0. As (I²)″ = 2(a² − 1), G′ ≥ −E|∇²M_t|² = −Σ_k k(k − 1)t^{k−2}w_k with w_k the Hermite weights of 1_{A_τ}, Σ_{k≥1}w_k ≤ 1/4. For t ≤ 1/4 this is at least −1/2. As G_0 ≤ 1/(2π) < 1/4, G ≥ G_0/2 on [0, min(ρ, G_0)].

(a) Let δ = ε/(ρ(1 − ρ)) be small, L = log(1/δ), R² = L/64. By the bound for one set ∫G_0² ≤ δ. Call τ good if |τ| ≤ R and G_0(τ) ≤ δ^{1/4}. The others have normal measure at most δ^{1/2} + 2δ^{1/128}. For good τ let u_τ = V_τ/|V_τ| and H_τ = {⟨x, u_τ⟩ > τ}. Then φ(τ)(1 − |V_τ|) = E|⟨x, u_τ⟩ − τ|1_{A_τ△H_τ} ≥ cγ(A_τ△H_τ)², so γ(A_τ△H_τ) ≤ Cδ^{3/32} and 1 − |V_τ| ≤ Cδ^{1/8}. For good τ < τ′ the inclusion A_τ′ ⊂ A_τ gives γ(H_τ′∖H_τ) ≤ Cδ^{3/32}. Let α be the angle between u_τ and u_τ′ and T = max(|τ|, |τ′|). If cos α ≥ 0, the set H_τ′∖H_τ contains, in suitable coordinates, {T < x_1 < T + 1, x_2 ≤ −(2T + 1)/sin α}, of measure at least φ(T + 1)Φ(−(2T + 1)/sin α). If cos α < 0 it is the intersection of two half-spaces whose inner normals have a positive scalar product, so it has measure at least Φ(−R)² ≥ cδ^{1/20}, which is excluded for small δ. So Φ(−(2T + 1)/sin α) ≤ Cδ^{1/16} and |u_τ − u_τ′|² ≤ C(1 + T)²/L. Insert this in (3): D ≤ C/L. For the remaining δ use D ≤ 1.

(b) Let f_0 = x_1/(1 − ax_2) for |x_2| < 1/(2a), f_0 = x_1 elsewhere, and let h_a be f_0 transformed monotonically to the law N(0, 1). A level set {f_0 > c} agrees on |x_2| < 1/(2a) with the half-space {x_1 + acx_2 > c}, and replacing the set by this half-space changes S and S* by at most Cexp(−1/(8a²)), so def(A_τ, A_τ) ≤ C exp(−1/(8a²)). Integrate over |τ| ≤ 1/(2a), and use def ≤ 2Φ(−|τ|) for the other τ. The directions (1, ac) for τ ∈ [0, 1] and τ ∈ [−1, 0] differ by order a, so (3) gives D ≥ ca².

*Squared error.* With w_k the Hermite weights of h, the excess is 2Σ_{k≥2}(ρ − ρᵏ)w_k ≥ 2ρ(1 − ρ)D. ∎

### Theorem 5

(a) The transition operator is T_{ρ_1}S with S the product of the operators T_{ρ_i/ρ_1}. Apply (1) to F = 1_A and G = S1_B. In the case of equality S1_B is an indicator, so S1_B and 1_B have the same variance and 1_B depends only on the coordinates with ρ_i = ρ_1. Continue as in Theorem 1.

(b) Let c_j = 2(1 − ρ_j) and g(c) = E χ(cξ²), increasing and strictly concave with g(0) = χ(0). The loss of Qz is Σ_i g(Σ_j Q_ij²c_j) ≥ Σ_iΣ_j Q_ij²g(c_j) ≥ Σ_{j≤m}g(c_j). Equality forces each row on one coordinate and the choice of the m smallest c_j.

(c) The loss and the normal law are invariant under rotations of the output, so with rotated coordinates it suffices to treat h(z) = z. Let ρ_i ≠ ρ_j, s = z_iz_je^{−η(z_i² + z_j²)} and let V be the field with V_i = ∂_js − z_js, V_j = −∂_is + z_is. V is bounded and its flow preserves the normal law. The derivative of the loss along it exists by dominated convergence and is 2E⟨G, V⟩ with G(z) = E[∇Ψ(z − z′) | z]. Integration by parts gives E⟨G, V⟩ = E s(∂_iG_j − ∂_jG_i) = (ρ_j − ρ_i)E[sΨ_ij(Δ)] with Δ = z′ − z and Ψ_ij = r(r − 2)|v|^{r−4}v_iv_j. Here |Ψ_ij| ≤ C|v|^{r−2} is locally integrable, as n ≥ 2 and r ≥ 1, and Δ has a bounded density, so ∇Ψ has no singular part at 0. For η → 0, z = (Σ − Δ)/2 with Σ = z + z′ independent of Δ gives E[z_iz_jΨ_ij(Δ)] = r(r − 2)E[|Δ|^{r−4}Δ_i²Δ_j²]/4 ≠ 0. ∎

### Theorem 6

*Sets.* For measurable A, B ⊂ S^{d−1} the double integral of K over A × B is at most its value for concentric caps of the same measures [4]. Let there be equality with nontrivial A and B. For a unit vector n and the reflection x ↦ x̄ in n^⊥ call x with ⟨x, n⟩ > 0 bad for A if x ∉ A and x̄ ∈ A, and good if x ∈ A and x̄ ∉ A. Exchanging the bad points raises the integral by the sum of K(⟨x, y⟩) − K(⟨x, ȳ⟩) > 0 over pairs of a bad point for one set and a good point for the other. So almost no such pairs exist. Let u_A = ∫_A x and u_B = ∫_B x. If x ∉ A and y ∈ A are density points with ⟨x − y, u_B⟩ > 0, take n parallel to x − y: A has bad points, so B has no good ones, so ⟨u_B, n⟩ ≤ 0, a contradiction. So if u_B ≠ 0, A is a cap around u_B, hence u_A ≠ 0 and B is a cap around u_A. If u_A = u_B = 0, then for every n a set with bad points also has good ones, so A or B is symmetric in n^⊥. One of the two closed sets of such n has interior points, call the set belonging to them E. The orthogonal maps that preserve E up to null sets form a closed group. It contains the products of the reflections for n and n′, which are the rotations by twice the angle between n and n′ in their plane, for all n, n′ in an open set. So its Lie algebra contains n ∧ w for all these n and all w, hence everything, and the group contains SO(d). So E is trivial, a contradiction.

The same argument proves the inequality. The operator with kernel K is compact on L², so (F, G) ↦ ∬FGK attains its maximum over functions with values in [0, 1] and given means. For fixed G it is linear in F, so F can be replaced by an extreme point, an indicator, and then G likewise. The exchange above keeps the measures and cannot raise a maximum, so the maximizing sets are concentric caps.

*Slices.* (2) holds with caps in place of half-spaces. Take independent unit vectors θ_1, ..., θ_d for which the slice has zero excess, f_i = ⟨h, θ_i⟩ and c_ij = ⟨θ_i, θ_j⟩. ψ is not affine on (−1, 1), so there is an s with |s| < 1 for which def(A_{τ+s}, A_τ) = 0 for almost all τ. For each a in (−1, 1) one of a + s, a − s is again in (−1, 1). By the equality case {f_i > a} is a cap for almost all such a, and for all of them by monotone limits. Since f_i has the law of z_1, it is {⟨u_i(a), z⟩ > a} with a unit vector u_i(a). The caps are nested, so the angle between u_i(a) and u_i(b) is at most |arccos a − arccos b|, and u_i is continuous.

*Crossing caps.* The measure of the intersection of two caps with thresholds a, b does not increase with the angle α of their centres, and it decreases strictly where their boundaries cross, a² + b² − 2ab cos α < 1 − cos²α. For d ≥ 3 project to the plane of the centres, where the uniform law has a density g(|p|). The derivative of the measure in α is −∫ t g(√(b² + t²)) dt over |t_0| < t < √(1 − b²), with t_0 = (b cos α − a)/sin α, and it is 0 if |t_0| ≥ √(1 − b²). The condition |t_0| < √(1 − b²) is the crossing condition. For d = 2 the arcs have half-lengths r = arccos a and s = arccos b, crossing means |r − s| < α < min(r + s, 2π − r − s), and there the intersection has length r + s − α. h preserves the uniform law. So if the boundaries of the caps around θ_i, θ_j with thresholds a, b cross, then ⟨u_i(a), u_j(b)⟩ = c_ij. For a = b = 0 they cross, so the u_j(0) have the Gram matrix of the θ_j and form a basis.

*Constant centres.* Let κ = min_{i≠j}√(1 − c_ij²). For |a| < κ and b = 0 the boundaries cross, so u_i(a) has the same inner products as u_i(0) with the d − 1 vectors u_j(0), j ≠ i. Only u_i(0) and its mirror image in their span have this property, and these two differ. By continuity u_i(a) = u_i(0). If this is known for |a| < κ′, take |a| < min(1, κ′/max|c_ij|) and b = ac_ij: then |b| < κ′ and a²(1 − c_ij²) < 1 − c_ij², so the boundaries cross and u_i(a) = u_i(0) again. After finitely many steps this covers all |a| < 1. So f_i = ⟨u_i(0), z⟩ for all i, h is linear and maps the sphere to itself, so h = Qz with Q ∈ O(d). ∎

One slice alone does not suffice here. On the circle there are nonlinear f with the law of z_1 whose sets {f > a} are nested arcs with moving centres, and they have the same L1 loss as z_1.

## Reproduce

`python sim/check.py` checks the size of the gain in Theorem 2 and its absence for r = 1, the formula in Theorem 5(c), the family in Theorem 4(b) and the ratio in Proposition 3 for one simple family. It needs numpy and scipy and takes about a minute.

## References

1. When does LeJEPA learn a world model? arXiv:2605.26379.
2. Beyond Gaussian worlds: latent geometry matters for JEPAs. arXiv:2609.21656.
3. C. Borell. Geometric bounds on the Ornstein-Uhlenbeck velocity process. Zeitschrift für Wahrscheinlichkeitstheorie und verwandte Gebiete 70, 1985.
4. A. Baernstein II, B. A. Taylor. Spherical rearrangements, subharmonic functions, and *-functions in n-space. Duke Mathematical Journal 43, 1976.
5. R. Eldan. A two-sided estimate for the Gaussian noise stability deficit. Inventiones mathematicae 201, 2015. arXiv:1307.2781.
6. E. Mossel, J. Neeman. Robust optimality of Gaussian noise stability. Journal of the European Mathematical Society 17, 2015. arXiv:1210.4126.
7. T. Chen. Why JEPA and LeJEPA can fail at every global optimum: a mathematical impossibility result for predictive representation learning. arXiv:2612.26987.
