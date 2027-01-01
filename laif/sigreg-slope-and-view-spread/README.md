# What training with SIGReg bounds in an encoder, and what it does not

Written 28 Dec 2026.

LeJEPA [1] trains an encoder with two terms: views of one input should have nearby embeddings, and the embeddings should look like a standard normal sample (SIGReg). For one-dimensional data, [2] shows that, in the limit of small augmentation noise, a smooth stationary encoder cannot be steep where data are dense: its slope is at most 4/(ηp(x)), where p is the density of the data and η the strength of invariance relative to SIGReg. This is used in [2] to explain why the log-volume of the Jacobian, a popular density score, can rank inputs backwards. [2] leaves bounds in higher dimension and rates for finitely many views open. This page gives answers to parts of both questions.

- **In input dimension 2 or more the density at an input does not bound the slope or the volume there as in dimension 1.** The slope of best encoders can stay the same while the density at the input tends to infinity (Theorem 1). The volume of stationary encoders can tend to infinity while the density at the input stays between two positive constants (Theorem 2). We do not know whether the volume can be large where the density is very high.
- **Averages over the data are bounded, whatever its density** (small augmentation noise, stationary encoders). The mean squared slope at a given value of an embedding coordinate can be computed from the embeddings and η alone (Theorem 3). In dimension one this lowers the constant 4 to 0.761. The mean log-volume is at most (d/2) log(1.85/η), also for networks with a linear last layer (Theorem 4).
- **With finitely many views, the distance of an embedding from the mean of its other views is given by an explicit formula** and is at most of the order of the SIGReg weight (Theorem 5). If views of different inputs never coincide and the weight is small enough, *every* stationary encoder gives all views of an input the same embedding (Theorem 6). In the code of [1], which multiplies the test by the batch size, these weights are far below those in use.

**A test for training runs.** Multiply the embeddings of a frozen encoder by a number s and differentiate the training loss at s = 1:

    s = torch.ones((), requires_grad=True); torch.autograd.grad(loss(s * z), s)

If the last layer is linear, the average over batches is 0 at every stationary point of the loss. Compare it with 2(1 − λ) times the invariance term, where λ is the SIGReg weight: this is the part that has to cancel. A value that is not small against this number shows that training has not converged. The test works for any number of views and also if all views enter one normality test. Use the same batch size, views and loss as in training. The test is not valid if the output is normalized after the last layer, or if the last layer is frozen, normalized or shared with another loss. With a penalty (β/2)|A|² on the last layer A (including its bias, if that is decayed), as weight decay in SGD, the value is −β|A|² instead of 0. For AdamW with decay β it is −β Σ_i A_i²(√v_i + ε) instead, with v the running mean of the squared gradients (bias-corrected) and ε the small constant in the denominator of AdamW, if the running means are at their stationary values. This is small when the gradients are small, but it is not 0. A value of 0 proves nothing. In a small network (8 inputs, 16 hidden units, 4 outputs, 2500 steps, weight 0.02):

| training | derivative (standard error) | expected | 2(1 − λ) × invariance term |
|---|---|---|---|
| SGD, one test per view | −0.0022 (0.0007) | 0 | 0.089 |
| SGD, one test on all views | 0.0009 (0.0015) | 0 | 0.107 |
| SGD, weight decay 0.02 | −0.0498 (0.0007) | −0.0486 | 0.065 |
| SGD, constant step 0.3 | −0.0077 (0.0007) | fluctuates | 0.087 |
| AdamW, no weight decay | 0.0015 (0.0007) | 0 | 0.089 |
| AdamW, weight decay 0.05 | −0.0022 (0.0007) | −0.0011 | 0.087 |
| SGD, output normalized over the batch | 0.179 (0.001) | test not valid | 0.143 |

The steps decrease to 0 except in the row with constant step. Small nonzero values are normal, since steps are noisy and training stops early: they should be small against 2(1 − λ) times the invariance term. With a constant step a single frozen encoder keeps fluctuating around stationarity: the mean over the training time is (γ/2)E|g|² for the step γ and the batch gradient g of the last layer, about 0.001 here.

## Setting

Let u be uniform on the unit sphere of ℝᵈ, w(t) = g(t) = e^{−t²/2} and κ = 1 − 1/B with the batch size B ≥ 2 (κ = 1 for B = ∞). For a law μ on ℝᵈ with characteristic function φ let

    T(μ) = E_u 2∫₀^∞ w(t) ( κ|φ(tu)|² − 2g(t) Re φ(tu) + g(t)² + 1 − κ ) dt.

This is the expected value of the normality test of [1] for a batch of B independent embeddings, without the factor batch size of the code. For small augmentation noise of variance σ² the loss, divided by the SIGReg weight λ, becomes [2]

    J(f) = (η/(2d)) E|Df(X)|² + T(law of f(X)),   η = (1 − λ)σ²/λ,

with two views, X of density p on ℝᴰ, and |·| the Frobenius norm. For V views replace η by 2(V − 1)η/V, and if the code multiplies the test by B, divide η by B. We assume p > 0 smooth and E|Df|² < ∞. *Stationary* means that the first variation of the loss vanishes for all bounded Lipschitz test maps with compact support, so this refers to all maps and not to a network, except where networks are named.

**The force.** Differentiating T along f + εψ gives E[G(f(X))·ψ(X)] with

    (1) G(z) = 4κ E_Y k(|z − f(Y)|) (f(Y) − z)/|z − f(Y)| + 4h(|z|) z/|z|,   Y an independent copy of X,

    k(r) = E[u₁K(ru₁)],  K(a) = ∫₀^∞ t w sin(ta) dt = (π/2)^{1/2} a e^{−a²/2},
    h(r) = E[u₁H(ru₁)],  H(b) = ∫₀^∞ t w g sin(tb) dt = (√π/4) b e^{−b²/4}.

Both k and h are nonnegative for r ≥ 0. Let K* = max k, m_d = max_r r k(r), C = ∫₀^∞ t²w = 1.2533 and C′ = ∫₀^∞ t²wg = 0.4431. As H(√2a) = K(a)/2, max h = K*/2, so |G| ≤ (4κ + 2)K*.

| d | 1 | 2 | 16 | 128 |
|---|---|---|---|---|
| √d·K* | 0.760 | 0.631 | 0.500 | 0.485 |
| m_d | 0.922 | 0.661 | 0.494 | 0.484 |

For the 17 nodes of the codes, on [−5, 5] or on [0, 3], K* changes by at most 0.015, and so does m_d if only distances r ≤ 10 are considered. At larger distances the sums over nodes are periodic in one dimension: h can be negative, and for d ≤ 2 the function r k(r) is unbounded. The bounds with m_d, and the sign of the h-term in Theorem 3, are therefore stated for the integral over [0, ∞). For the nodes the bounds with m_d also need distances between embeddings of at most 10, and wherever the sign of h is used the embeddings must have norm at most 5: on [−5, 5] and for d = 1, h is negative just above 5.03. A stationary f satisfies (η/d) div(p∇f_i) = pG_i(f), in the weak sense.

## Results for small augmentation noise

**Theorem 1 (no bound on the slope by the density).** Let D ≥ 2, d ≥ 1 and p(x) = p₁(x₁)q(y), y = (x₂, ..., x_D), with smooth positive densities that satisfy Poincaré inequalities, Λ Var ≤ E|∇|² with the constant Λ = Λ_q for q.

(a) If ηΛ_q > 4(κC + C′), the minimizers of J are exactly the maps x ↦ F(x₁), where F minimizes the one-dimensional problem for p₁. A minimizer exists.

(b) Let p₁ be standard normal, η < 4(κC − C′), and q the normal density with mean 0 and covariance ε²I. Then F is not constant, and as ε → 0 the density p(a, 0) tends to infinity, while η and the slope |∇f(a, 0)| = |F′(a)| do not change.

So there is no bound of the form η|∇f(x)|² ≤ Φ₀(ηp(x)^{2/D}) with Φ₀(s) → 0 as s → ∞. This is the general form that does not depend on the units of x, and for D = d = 1 it holds with Φ₀(s) = 16/s by [2]. For D = 1 and every d, integrating the equation for stationary f from ±∞ gives ηp|f′| ≤ d(2κ + 1)K*, so it holds with the square of this constant divided by s. The encoder ignores y, so a density that is high because of y does not matter to it.

In this example the Jacobian has rank at most 1 everywhere, for every d. If d = D ≥ 2 the volume |det Df| is 0 at dense and at rare inputs alike.

**Theorem 2 (no bound on the volume by a constant over the density).** Let D = d = 2 and B = ∞. There are η, c > 0 and smooth positive densities p_R on ℝ², R → 0, with covariance s_R²I, such that p_R(0) and s_R are bounded above and below by positive constants, and smooth stationary encoders f_R with

    |det Df_R(0)| ≥ c/R².

f_R minimizes J among all maps with the symmetries of the square. We do not know whether it minimizes J among all maps. So η²p|det Df| ≤ const, which would be the analogue of the bound for D = 1, fails. A bound at inputs whose density is very high is not excluded.

**Theorem 3 (averages over a level).** Let D, d ≥ 1, let f be stationary, v a unit vector and f_v = v·f with distribution function F. For real s put Φ(s) = −E[v·G(f(X)); f_v(X) > s]. If f_v has a density ϱ, then for almost every s with ϱ(s) > 0

    E[ |∇f_v|² | f_v = s ] = (d/η) Φ(s)/ϱ(s) ≤ (4dκK*/η) F(s)(1 − F(s))/ϱ(s).

For D = d = 1 this gives, for every x,

    ηp(x)|f′(x)| ≤ κ(π/(2e))^{1/2} = 0.7602κ.

The middle expression needs the embeddings only, no Jacobian and no density of the data. The factor F(1 − F)/ϱ is at most 0.627 for a standard normal f_v, which gives the size of the bound for embeddings close to normal. An exactly normal embedding is never stationary. We do not know the best constant for D = d = 1.

**Theorem 4 (averages over the data).** Let E|f| < ∞ and let the derivative of J at f in the direction f be 0. This holds for stationary points of a network with a linear last layer without weight decay. Then

    E|Df|² = −(d/η) E[f·G(f)] ≤ 2dκm_d/η,

and for D = d

    E log|det Df| ≤ (d/2) log(2κm_d/η).

So a bound on the average volume holds in every dimension, with 2m_d between 0.96 and 1.85.

## Results for finitely many views

Let I be an input, X₁, ..., X_V its V ≥ 2 views, independent and identically distributed given I, and let the batch consist of B independent inputs. Views of different inputs may coincide. The loss, with one normality test per view, is

    (1 − λ) E (1/(Vd)) Σ_v |f(X_v) − mean|² + λm (1/V) Σ_v T(law of f(X_v)),

with m = 1, or m = B in the code of [1]. Put ϱ = mλ/(1 − λ) and (Pf)(x) = E[f(X′) | X = x], X′ another view of the same input. If every view shows which input it comes from, Pf is the mean embedding of the input. In [1] the mean is that of the global views, which is the same if there are no local views. The numbers below for the code are for V global views.

**Theorem 5 (distance to the other views).** Let E|f|² < ∞ and let the first variation vanish for all bounded test maps. Then for almost every view x

    f(x) − (Pf)(x) = −(ϱVd/(2(V − 1))) G(f(x)),   |f(x) − (Pf)(x)| ≤ ϱ (V/(V − 1)) d(2κ + 1)K*.

The invariance term inv (without 1 − λ) satisfies

    inv = −(ϱ/2) E[f·G(f)] ≤ ϱκm_d,

and this second statement also holds at every stationary point of a network with a linear last layer without weight decay.

The order ϱ cannot be improved in general: for V views and three possible views a, b, c, where b is shared by two inputs, one can choose for every small ϱ the probability of b so that a stationary encoder has a displacement of order ϱ. Two independent standard normal embeddings are about (2d)^{1/2} apart. For large d the bound on the displacement is below this only for ϱ below about (V − 1)/V. In the code with B = 256 this means λ < 0.0019 for V = 2 and λ < 0.0033 for V = 8. For λ = 0.05 it is empty. The equations hold for every weight.

**Theorem 6 (small weights).** Let every view show which input it comes from. If

    ϱ (2V/(V − 1)) (κC + C′) < 1,

every encoder with E|f|² < ∞ that is stationary as in Theorem 5, not only the best one, gives all views of an input the same embedding, almost surely.

The condition does not depend on the dimension. It holds for ϱ < 0.147 if V = 2 and for ϱ < 0.257 if V = 8. In the code with B = 256 this is λ < 5.7·10⁻⁴ and λ < 10⁻³. Without the factor batch size it is λ < 0.128 and λ < 0.204. For the best encoder no small weight is needed if no input occurs twice in a batch, see [3]. For views that are shared between inputs the statement is false, by the example after Theorem 5. It is also false if the views are only exchangeable given the input: if both views show the same random sign, it acts as part of the input.

## Proofs

**The force.** T depends on f through bounded functions, so differentiation under the integral is allowed. With Y an independent copy, |φ(tu)|² = E cos(tu·(f(X) − f(Y))), and the derivative of T is E[G(f)·ψ] with G(z) = 4E_u u[H(u·z) − κE_Y K(u·(z − f(Y)))]. By rotation invariance E_u uK(u·z) = k(|z|)z/|z|, and the same for h. This is (1). ∎

**Theorem 1.** *(a) Reduction to x₁.* For f with finite J put f̄(x₁) = E[f | x₁] and e = f − f̄. As p is a product, ∂₁f̄ = E[∂₁f | x₁], so E|∂₁f|² ≥ E|f̄′|², and E|D_yf|² ≥ Λ_qE|e|². Let M(s) = T(law of f̄ + se). M′(0) = E[G(f̄)·e] = 0 since E[e | x₁] = 0. Differentiating φ_s(tu) twice, (|φ_s|²)″ ≥ −2t²E(u·e)² (as |φ_s|² = E cos(tu·(f_s(X) − f_s(Y))), f_s = f̄ + se) and −2g Re φ_s″ ≥ −2gt²E(u·e)². With E_u(u·e)² = |e|²/d, M″ ≥ −4(κC + C′)E|e|²/d. Hence J(f) − J(f̄) ≥ (1/(2d))(ηΛ_q − 4(κC + C′))E|e|², which is positive unless e = 0.

*Existence for p₁.* Let F_n be a minimizing sequence, c_n = E F_n, e_n = F_n − c_n. By the Poincaré inequality e_n is bounded in H¹(p₁), so a subsequence converges almost everywhere to some e, and the Dirichlet term is lower semicontinuous. If c_n is bounded along a subsequence, the limit F = e + c is a minimizer. If |c_n| → ∞ with c_n/|c_n| → θ, then for almost every u the linear term ∫wg Re(e^{itu·c_n}φ_{e_n}(tu))dt tends to 0 by the Riemann-Lebesgue lemma, so lim T(F_n) = E_u 2∫w(κ|φ_e|² + g² + 1 − κ). But the average of I(c) = E_u∫₀^∞wg Re(e^{itu·c}φ_e(tu))dt over c with law N(0, s²I), multiplied by s, tends to (π/2)^{1/2} > 0 as s → ∞, so I(c) > 0 for some c, and e + c has a smaller value than the limit, a contradiction. F is smooth, since (η/d)(p₁F′)′ = p₁G(F) with G smooth and bounded.

*(b)* Λ_q = 1/ε², so (a) applies for small ε. For F = bx₁e₁, J(F) − J(0) = b²[η/(2d) − (2/d)(κC − C′)] + O(b⁴) < 0 for small b. Among constants 0 is best, as |φ| = 1 and Re φ ≤ 1. So F is not constant, and it does not depend on ε. Choose a with F′(a) ≠ 0. Finally p(a, 0) = p₁(a)(2πε²)^{−(D−1)/2}. Under x ↦ cx the quantities ηp^{2/D} and η|∇f|² are unchanged. ∎

**Theorem 2.** Constants never depend on R. They are chosen in the order b, α, r₀, η, P₀, R, each depending on the earlier ones.

*Density.* In polar coordinates let a(θ) be smooth with the symmetries of the square, 1 if θ is at least α away from the axes, R² within α/2 of an axis, monotone between. Let χ(r) be smooth, 1 for r ≤ R, 0 for r ≥ R + ℓ, ℓ = RP₀. Put ω = χP₀ + (1 − χ)a(θ)e^{−r}/r and p = ω/Z. Then Z lies between positive constants, and by symmetry the covariance is a multiple of I.

*Existence.* Let G₈ be the symmetry group of the square, and call f equivariant if f(γx) = γf(x) for γ ∈ G₈. Equivariant maps have mean 0 on balls, so a minimizing sequence is bounded in H¹ of every ball and converges almost everywhere along a subsequence. T converges and the Dirichlet term is lower semicontinuous, so an equivariant minimizer f exists. J is invariant under G₈, so its derivative in a direction ψ equals that in the average of ψ over the group, which is equivariant. Hence f is stationary, and smooth by elliptic regularity. f₁ is odd in x₁ and even in x₂. Replacing f_i by sgn(x_i)|f_i| keeps the Dirichlet term, the equivariance, and the law of f, since a law invariant under both changes of sign is determined by that of (|f₁|, |f₂|). So we may assume f₁ ≥ 0 for x₁ > 0, and this minimizer is stationary and smooth as well.

*An upper bound for J.* Let T₄(b) be the value of T for four equal atoms (±b, ±b). By the expansion in Theorem 1 (b), Δ = T(δ₀) − T₄(b) > 0 for some small b, where δ₀ is the unit mass at 0. The map b·min(r/R, 1)(S(θ), S′(θ)), with S = sgn x₁ except within α/2 of the x₂-axis, where it is smooth and odd, and S′ its mirror image, has the Dirichlet integral at most const·(P₀ + P₀² + R): inside r < R the weight is P₀, in the annulus the gradient is of order 1/R at angles with weight at most P₀ + R²/r on an area of order Rℓ, and outside the weight at these angles is at most R²/r. It differs from the four atoms on a mass of order R + R². So J(f) ≤ T(δ₀) − Δ/2 if ηP₀ is small and then R is small.

*Size of f.* So E|Df|² ≤ const/η. As φ_f is real, T(δ₀) − T(law of f) = E_u2∫w(1 − φ)(1 + φ − 2g) ≤ 4E_u∫w(1 − φ) ≤ 5.1 E min(2, |f|²), hence E min(2, |f|²) ≥ m₀ := Δ/10.2. Let 𝒦 = {R + ℓ < r < r₀, α < θ < π/2 − α} and its images. Its complement has mass at most m₀/4 for α small, r₀ large, R small, so the mean of |f|² over 𝒦 is at least m₀/2, and by the reflection x₁ ↔ x₂ that of f₁² at least m₀/4. On 𝒦 the density is e^{−r}drdθ/Z with a Poincaré constant bounded below in terms of α and r₀. So f₁ has variance at most const/η on the part of 𝒦 in the first quadrant, and its mean there is at least (m₀/8)^{1/2} for η large.

*Down to r = R.* For R < r < r₀ and angles at least α away from the axes, |f₁(R, θ) − f₁(r, θ)|² ≤ ∫ω|∂_rf₁|²r dr · ∫_R^{r₀}dr/(rω), and the last integral is at most ℓ/(RP₀) + e^{r₀} = 1 + e^{r₀}, since ω ≥ P₀ for R ≤ r ≤ R + ℓ. Averaging over r and θ, ∫_α^{π/2−α}f₁(R, θ)dθ ≥ c > 0 for η large.

*Inside r < R* the density is constant, so Δf₁ = (2/η)G₁(f) is bounded by 16/η. Green's formula gives ∂₁f₁(0) = (1/(πR))∫f₁(R, θ)cos θ dθ − (1/(2π))∫_{r<R}(1/r − r/R²)cos θ Δf₁ dx. As f₁cos θ ≥ 0 on the circle, the first term is at least c/R, and the second is at most 16R/η. Df(0) commutes with G₈, so it is a multiple of I, and det Df(0) ≥ c/R². ∎

**Theorem 3.** Let z_n(x) = min(1, (2 − |x|/n)₊) and let c be bounded and Lipschitz. The test map z_nc(f_v)v is allowed after mollification. In (η/d)E[z_nc′(f_v)|∇f_v|²] + (η/d)E[c(f_v)∇z_n·∇f_v] = −E[z_nc(f_v)v·G] the second term is at most const·n^{−1}(E|∇f_v|²)^{1/2}. So

    (2) (η/d)E[c′(f_v)|∇f_v|²] = −E[c(f_v)v·G(f)].

With c = 1, E[v·G(f)] = 0. With c(s) = ∫_{−∞}^s 1_A, A a bounded interval, Fubini's theorem gives (η/d)E[|∇f_v|²; f_v ∈ A] = ∫_AΦ, which is the equation. For the bound insert (1). The pairs with f_v(X) > s and f_v(Y) > s cancel, since the term is odd in X ↔ Y, so

    Φ(s) = 4κE[k(|f(X) − f(Y)|) v·(f(X) − f(Y))/|f(X) − f(Y)|; f_v(X) > s ≥ f_v(Y)] − 4E[h(|f|)f_v/|f|; f_v > s].

The first term is at most 4κK*F(1 − F). For s ≥ 0 the second is at most 0. For s < 0 use E[h(|f|)f_v/|f|] = 0, which follows from E[v·G(f)] = 0: it equals 4E[h(|f|)f_v/|f|; f_v ≤ s] ≤ 0. For D = d = 1 and f′(x) ≠ 0, f is a diffeomorphism near x, so the measure A ↦ E[f′²; f ∈ A] has near s = f(x) at least the density p(x)|f′(x)|. It has the density Φ/η ≤ 4κK*F(1 − F)/η ≤ κK*/η, and K* = (π/(2e))^{1/2}. By continuity this holds for every x. The number 0.627 = (2π)^{1/2}/4 is the value at 0 of F(1 − F)/ϱ for the normal law, which is its maximum: with n = ϱ, the function R(s) = (2F − 1)n − sF(1 − F) vanishes at 0 and ∞, its derivative 2n² − F(1 − F) is positive at 0, tends to 0, and has a derivative n(2F − 1 − 4sn) that is first negative, then positive, so it changes sign once, from + to −, and R ≥ 0, and (F(1 − F)/n)′ = −R/n ≤ 0 for s ≥ 0.

If the law of f were standard normal, then E_Y sin(tu·(z − f(Y))) = g(t) sin(tu·z), so E_YK(u·(z − f(Y))) = H(u·z) and G(z) = (4/B)h(|z|)z/|z|, so Φ(s) = −(4/B)E[h(|f|)f_v/|f|; f_v > s] ≤ 0 for every v and s, by the signs used above. By Theorem 3 then Df = 0, a contradiction. ∎

**Theorem 4.** The derivative of s ↦ J((1 + s)f) at 0 is (η/d)E|Df|² + E[f·G(f)]. For a network with a linear last layer (with or without bias) it is a derivative in the parameters. By (1) and the symmetry between X and Y, with r = |f(X) − f(Y)|,

    (3) −E[f·G(f)] = 2κE[r k(r)] − 4E[|f|h(|f|)] ≤ 2κm_d.

By the inequality between geometric and arithmetic mean |det Df|^{2/d} ≤ |Df|²/d. Take logarithms and use Jensen's inequality. ∎

**Theorem 5.** (1/V)Σ|z_v − mean|² = (1/(2V²))Σ_{v,v′}|z_v − z_v′|², so inv = ((V − 1)/(2Vd))E|f(X) − f(X′)|². As (X, X′) is exchangeable, P is self-adjoint, and the first variation of inv is (2(V − 1)/(Vd))E[(f − Pf)·ψ]. In each view the B embeddings are independent with the law of f(X), so the penalty has the first variation mE[G(f)·ψ]. This gives the formula, and |G| ≤ (4κ + 2)K* the bound. The derivative in the direction f is 2(1 − λ)inv + λmE[f·G(f)] = 0, and (3) gives the bound on inv. ∎

*The example.* Two inputs show their own view (a or c) with probability 1 − ν and the common view b with probability ν. Let f(a) = −z, f(b) = 0, f(c) = z with z = 0.38. The formula holds at b by symmetry, and at c if and only if 2νz(V − 1)/V = ϱΨ with Ψ = 4[κ((1 − ν)K(2z)/2 + νK(z)) − H(z)] in dimension 1. Ψ > 0 at ν = 0 for every B ≥ 2, so for all small ϱ there is a solution ν ∈ (0, 1), and the displacement is ϱVΨ/(2(V − 1)).

**Theorem 6.** G is the gradient of z ↦ E_u4∫w[κE_Y cos(tu·(z − f(Y))) − g cos(tu·z)]dt, whose Hessian is at least −(4/d)(κC + C′)I, since E_u(u·x)² = |x|²/d. With γ = ϱVd/(2(V − 1)) the condition says γ(4/d)(κC + C′) < 1, so z ↦ z + γG(z) is the gradient of a strictly convex function and hence injective. By Theorem 5 every view of the input I satisfies f(x) + γG(f(x)) = E[f(X) | I], which is the same for all its views. ∎

## Scope

Theorems 1 to 3, the displacement formula and Theorem 6 concern stationarity over all maps. For a network only the statements on E[f·G(f)] remain: the mean slope, the mean volume and the invariance term. Theorems 1 to 4 use the loss for small augmentation noise. The densities in Theorems 1 and 2 are built for the purpose. The theorems do not say how often the volume score fails on real data, for which [2] has experiments. If inputs show that a view is a local crop, or if all views enter one normality test, the formulas for finite views change. Masked prediction as in I-JEPA is not covered.

**Earlier work.** From [2] are: the loss for small noise with finite batch size, the bound for D = 1 with the constant 4(1 − 1/(2B)) and its form with min(F, 1 − F), the existence of minimizers in dimension one (our proof in Theorem 1 follows it), the condition under which they are not constant (η < 4(κC − C′) for standard normal data), collapse for large η by a Poincaré inequality, the fact that an exactly normal embedding is not stationary for B = ∞, the invariance under a change of units, the remark that in higher dimension the same argument bounds only averages of the flux through a surface, and the fact that finitely many views lead to an equation without derivatives. Theorem 3 makes that remark exact, and the improved constant comes from the cancellation of pairs in its proof.

## Reproduce

`python sim/identities.py` computes the constants, checks Theorem 3 for D = d = 1 and Theorem 4 on numerical minimizers, and checks the example after Theorem 5 by exact enumeration. `python sim/volume.py` computes symmetric stationary maps for Theorem 2 on a grid (the density jumps at r = R and the plane is cut at r = 14): from R = 0.1 to R = 0.0015 the density at 0 stays at about 2·10⁻⁴, while η²p(0)|det Df(0)| grows from 0.06 to 928. `python sim/rescale.py` gives the table on the rescaling test. They need numpy and scipy, the last one torch, and take less than a minute each.

## References

1. LeJEPA: provable and scalable self-supervised learning without the heuristics. arXiv:2511.08544.
2. Beyond full rank: Jacobian volume inversion in Gaussianized JEPAs. arXiv:2612.41268.
3. [How large may the SIGReg weight be before the best encoder keeps nuisance?](../sigreg-weight-nuisance-threshold/)
