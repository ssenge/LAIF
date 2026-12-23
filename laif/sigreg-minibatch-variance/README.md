# Noise of the minibatch SIGReg statistic: closed forms for the value and the gradient

Written 22 Nov 2026.

SIGReg, the regularizer of LeJEPA [1], pushes a batch of N embeddings in ℝ^K towards the standard normal law. It projects the batch on M random unit directions and, on each of these one-dimensional slices, computes N times the weighted squared distance between the empirical characteristic function and that of N(0, 1), a characteristic-function goodness-of-fit statistic [2, 3, 4]. Its expected value is known: N D(s) + B(s) for a slice with law N(0, s), where D is the population discrepancy and B is a bias from the finite batch ([`lejepa-linear-dynamics`](../lejepa-linear-dynamics/), Lemma 5). Closed forms for the slice average with the directions integrated out were given in [5], and the noise that random directions add to the gradient was observed in [6]. The results below give the variance of the minibatch statistic and of its gradient under the null in closed form. The noise splits into a part from the random directions, which falls like 1/M, and a part from the batch itself, which no choice of directions removes. They also give the scale that the minibatch statistic prefers in expectation.

**Setting.** A slice is X₁, …, X_N independent, φ_N(t) = (1/N) Σⱼ e^{itXⱼ}, and the statistic is

    T = N ∫ e^{−t²/2} |φ_N(t) − e^{−t²/2}|² dt,

with the weight e^{−t²/2} of the algorithm and the code of [1] and the integral over the whole line. SIGReg of a batch z₁, …, z_N ∈ ℝ^K with unit directions a₁, …, a_M is S = (1/M) Σ_m T(a_mᵀz). The null is z ∼ N(0, I_K), so that every slice is N(0, 1). Expanding the square gives the kernel form T = (1/N) Σ_{j,k} H(Xⱼ, X_k) with

    H(x, y) = √(2π) e^{−(x−y)²/2} − √π (e^{−x²/4} + e^{−y²/4}) + √(2π/3).

Under the null E H(x, Y) = 0 for every x, so T is a degenerate double-sum statistic, a sum over all ordered pairs of the batch including j = k [7, Chapter 5]. Constants used below: D″(1) = (3/2)√(2π) 3^{−5/2} ≈ 0.24120 and

- C₁ = 2π(5^{−1/2} − 2^{−1/2} + 1/3) ≈ 0.46144,
- V₁ = 4π(2^{−1/2} − 2/3) ≈ 0.50819,
- γ = (π/64)[3·2^{−5/2} − 4·2^{−3/2} + 4·2^{−1/2} − (1.5^{−3/2} − 2·1.5^{−1/2})²] ≈ 0.03727,
- η = 4π·5^{−3/2} − π√2/8 + (π/4)·2^{−3/2} ≈ 0.84629.

## Results

**Proposition 1 (one slice).** Under the null, for every N ≥ 1,

    E T = B(1) = √(2π)(1 − 3^{−1/2}) ≈ 1.0594,   Var T = 2(1 − 1/N) C₁ + V₁/N.

So the null fluctuation of T stays of order 1 for every batch size, with standard deviation near 0.96, while the population term N D(s) grows linearly in N.

**Proposition 2 (slices of one batch).** Under the null, for unit directions a, a′ with aᵀa′ = r, the statistics of the two slices of the same batch have covariance

    2(1 − 1/N) C(r) + V(r)/N,
    C(r) = 2π[(9 − 4r²)^{−1/2} − √2 (9/2 − r²/2)^{−1/2} + 1/3],   V(r) = 4π[(9/4 − r²/4)^{−1/2} − 2/3].

Here C(0) = V(0) = 0, C(1) = C₁, V(1) = V₁, and 2(1 − 1/N) C(r) + V(r)/N = (4π/27) r² + O(r⁴) for every N. For M directions drawn uniformly, E r² = 1/K for two different directions, so

    Var S = [2(1 − 1/N) C₁ + V₁/N]/M + (1 − 1/M)(4π/27)/K + O(1/K²).

The first term, about 0.923/M, comes from the random directions. The second, about 0.465/K, comes from the batch and does not depend on N. More directions help only while M is below about 2K. The statistic with the directions integrated out, as in [5], is the limit M → ∞ and keeps the second term.

**Proposition 3 (the scale direction).** Let T(s) be the statistic of the samples √s X₁, …, √s X_N with Xⱼ ∼ N(0, 1).
(a) B′(1) = √(2π) 3^{−3/2} = 2 D″(1). Hence the expected statistic N D(s) + B(s) has its minimum at s* = 1 − 2/N + O(1/N²): in expectation the minibatch statistic prefers slices with standard deviation about 1 − 1/N.
(b) The derivative of T(s) at s = 1 is a non-degenerate double-sum statistic, and Var T′(1) = 4Nγ + O(1). Against the curvature N D″(1) + B″(1) = D″(1)(N − 2), the minimizer of T(s) for a single batch therefore deviates from that of the expectation by about (4Nγ)^{1/2}/(N D″(1)) ≈ 1.60/√N in standard deviation, which exceeds the shift 2/N of (a) for every N ≥ 2.

**Proposition 4 (shape directions, exact).** Let the batch move as z ↦ (I + εΔ)z with Δ symmetric, tr Δ = 0 and ‖Δ‖_F = 1, the directions be drawn uniformly and afresh for each batch, and S′ be the derivative of S at ε = 0. Let Φ(s, s′, c) be the covariance of the statistics of two slices with variances s, s′ and covariance c, an explicit double sum over the knots or double integral given in the proof of Proposition 6, with partial derivatives Φ_{ss′}, Φ_{sc}, Φ_{cc}, Φ_c taken at (1, 1, r). Put ϱ = 2/(K(K + 2)), P₂(r) = (K r² − 1)/(K − 1), and let E be the mean over r = aᵀa′ for two independent uniform directions. Under the null E S′ = 0 and, for all K ≥ 2 and M, N ≥ 1,

    Var S′ = (1/M) [ϱ(4Φ_{ss′} + 4Φ_{sc} + Φ_{cc})(1) + Φ_c(1)/K + 4ϱ B′(1)²]
             + (1 − 1/M) [4ϱ E(Φ_{ss′} P₂) + 4ϱ E(r Φ_{sc}) + E(Φ_{cc}(1 − r²))/(K(K − 1)) + ϱ E(Φ_{cc} P₂) + E(r Φ_c)/K].

So the noise of the shape gradient depends on the direction Δ only through ‖Δ‖_F. To leading order

    Var S′ = 4η/(MK) + 32Nγ/(MK(K + 2)) + 32 D″(1)² (K² + N)/K⁴ + R,   with 32 D″(1)² ≈ 1.862,
    |R| ≤ C [(1/(MK))(1/N + 1/K) + 1/K³ + (N/K⁴)(1/K + 1/M)],

with one constant C for all K, M and N. The first two terms come from the random directions and the third from the batch. So the directions dominate the noise of the shape gradient unless M ≳ 1.8 K³/(K² + N), that is, M ≳ 1.8K when N ≤ K². Both statements hold for any knots and weights as in Proposition 5, with 32 D″(1)² (K² + N) replaced by 8S₂² K² + 32 D″(1)² N and η, γ, D the constants of these weights.

The leading form is 2.42 against the exact 0.69 at K = 2, M = N = 1, and 0.59 against 0.46 at K = 4, M = 3, N = 8. For K = 128 and 1024 it is within 2 % of the exact value at M = 1, 256 and 10⁶ and N = 64 and 4096.

**Proposition 5 (any weight, and the integral computed by quadrature).** Replace the integral by a sum over knots tₗ with weights wₗ > 0 that include the factor e^{−t²/2}, as in the code of [1], and let gₗ = e^{−tₗ²/2}. Under the null the kernel stays degenerate, and for every N:
(a) E T = Σₗ wₗ(1 − gₗ²), and two slices of one batch with aᵀa′ = r have covariance F(r) = 2(1 − 1/N) C(r) + V(r)/N with

    C(r) = Σₗₘ wₗwₘ gₗ²gₘ² [(cosh(tₗtₘr) − 1)² + sinh²(tₗtₘr)],   V(r) = 4 Σₗₘ wₗwₘ gₗ²gₘ² (cosh(tₗtₘr) − 1).

(b) F(r) = 2S₂² r² + O(r⁴) for every N, with S₂ = Σₗ wₗtₗ²gₗ². For the integral, 2S₂² = 4π/27 as in Proposition 2.
(c) For M directions drawn uniformly and afresh for each batch, Var S = F(1)/M + (1 − 1/M) E F(r) exactly, where r = aᵀa′ for two independent uniform directions has, for K ≥ 2, density proportional to (1 − r²)^{(K−3)/2} on [−1, 1], and E F(r) = 2S₂²/K + O(1/K²).

For the two quadratures in use, 17 points on [−5, 5] and 17 points on [0, 3] with doubled weights, the constants C(1), V(1) and 2S₂² agree with those of the integral to within 7·10⁻⁴, and the mean is 1.0594 and 1.0525. At N = 32 the exact average E F(r) is 10.6 % above 2S₂²/K at K = 16, 1.3 % at K = 128 and 0.2 % at K = 1024.

**Proposition 6 (near the null).** Let z ∼ N(0, I + Δ) with tr Δ = 0 and operator norm ‖Δ‖ ≤ 1/2, let the M directions be drawn uniformly and afresh for each batch, and let δ_m = a_mᵀΔa_m, so that slice m is N(0, 1 + δ_m). For any weight or quadrature as in Proposition 5, with D(s) = Σₗ wₗ(e^{−stₗ²/2} − gₗ)² and B(s) = Σₗ wₗ(1 − e^{−stₗ²}),

    Var S = (1/M) Var[N D(1 + δ) + B(1 + δ)] + E[(1/M²) Σ_{m,m′} F(r_{mm′})] + 4N E[(1/M²) Σ_{m,m′} δ_m δ_{m′} Γ(r_{mm′})] + R,
    |R| ≤ C [‖Δ‖²_F/K² + (1/M + K^{−1/2}) N ‖Δ‖³_F/K³]   for all K ≥ 2 and M, N ≥ 1,

where C depends only on the knots and weights, F is the null covariance of Proposition 5 and Γ(r) = (1/4) Σₗₘ wₗwₘ tₗ²tₘ² gₗ²gₘ² (cosh(tₗtₘr) − 1) is the covariance at correlation r of the first projection G₁(x) = −(1/2) Σₗ wₗtₗ²gₗ(cos tₗx − gₗ). The first term comes from the directions moving the mean, the second is the null part, and the third grows linearly in N. For two independent uniform directions, exactly,

    E[δδ′ Γ(r)] = (2‖Δ‖²_F/(K(K + 2))) E[Γ(r)(K r² − 1)/(K − 1)],

so to leading order in 1/K the third term is 4N[Γ(1) E δ²/M + (1 − 1/M)(D″(1)²/2) E(δδ′r²)] with E δ² = 2‖Δ‖²_F/(K(K + 2)) and E(δδ′r²) = 4‖Δ‖²_F/(K(K + 2))². For the integral, Γ(1) = γ, and the bound on R holds as well. For fixed K and M, as N grows, the formula therefore gives the part of the ‖Δ‖²_F coefficient of Var S that grows with N; the part that does not depend on N is not determined.

For large N the first term is N² D″(1)² Var(δ²)/(4M). The expected excess N D″(1) E δ²/2 of one batch therefore has a relative spread of at least ρ/√M from the directions alone, for every N, with

    ρ² = Var(δ²)/(E δ²)² = 3(1 + 4 tr Δ⁴/(tr Δ²)²) K(K + 2)/((K + 4)(K + 6)) − 1,

which is about 2 for a spread spectrum and about 14 when Δ has one dominant eigenvalue. So a larger batch sharpens the signal of a single batch only up to a signal-to-noise ratio of about √M/ρ, set by the number of directions.

Taken together, the noise from random directions is removed by integrating them out [5, 6], but a floor of order 1/K for the value and (K² + N)/K⁴ for the shape gradient stays, set by the batch. The bias of Proposition 3(a) comes from the diagonal terms j = k of the double sum, which the unbiased estimator of [5] leaves out.

## Proofs

**Kernel form.** Expanding |φ_N − g|² with g(t) = e^{−t²/2} and using ∫ cos(tu) e^{−t²/2} dt = √(2π) e^{−u²/2}, ∫ cos(tx) e^{−t²} dt = √π e^{−x²/4} and ∫ e^{−3t²/2} dt = √(2π/3) gives H; the sine parts vanish by symmetry. With k(x, y) = √(2π) e^{−(x−y)²/2}, m(x) = E k(x, Y) = √π e^{−x²/4} and E m(X) = √(2π/3) under the null, H = k − m(x) − m(y) + E m, which is k centred at N(0, 1), so E H(x, Y) = 0.

**Proposition 1.** Split T = A + U with A = (1/N) Σⱼ H(Xⱼ, Xⱼ) and U = (1/N) Σ_{j≠k} H(Xⱼ, X_k). By degeneracy every covariance between A and U vanishes, and in Var U only the pairs {j, k} = {j′, k′} remain, so Var U = 2N(N − 1) E H(X, Y)²/N². For a centred kernel E H² = E k² − 2 E m² + (E m)² = 2π/√5 − π√2 + 2π/3 = C₁, using X − Y ∼ N(0, 2) and E e^{−aX²} = (1 + 2a)^{−1/2}. H(x, x) = √(2π) + √(2π/3) − 2√π e^{−x²/4} gives E A = B(1) and Var A = 4π Var(e^{−X²/4})/N = V₁/N.

**Proposition 2.** The two slices are jointly normal with correlation r. The same splitting gives the covariance 2(1 − 1/N) E[H(X, Y) H(X′, Y′)] + Cov(H(X, X), H(X′, X′))/N, where (X, X′) and (Y, Y′) are independent pairs with correlation r. Both expectations follow from E e^{−vᵀAv/2} = det(I + ΣA)^{−1/2} for a normal vector v with covariance Σ. For the first, E[H(X, Y) H(X′, Y′)] = E[k k′] − 2 E[k(X, Y) m(X′)] + (E m)²; the other terms vanish since E[H(X′, Y′) | X, X′] = 0. Expanding at r = 0 gives C(r) = 2π r²/27 + O(r⁴) and V(r) = 4π r²/27 + O(r⁴). For S, sum over the pairs of directions; the directions are independent of the batch, and for two independent uniform directions E r² = 1/K and E r⁴ = 3/(K(K + 2)).

**Proposition 3.** (a) From B(s) = √(2π)(1 − (2s + 1)^{−1/2}) and the closed form of D, B′(1) = √(2π) 3^{−3/2} and D″(1) = (3/2)√(2π) 3^{−5/2}, whose ratio is 2. For N ≥ 8 the minimizer of N D + B over s ≥ 1/2 lies in [1 − 4/N, 1], so s − 1 = O(1/N), and it is an interior point for N > 8. Since D(1) = D′(1) = 0, it satisfies N D″(1)(s − 1) + B′(1) = O((s − 1)²) + O(N(s − 1)²), so s* = 1 − 2/N + O(1/N²). (b) T′(1) = (1/N) Σ_{j,k} G(Xⱼ, X_k) with G(x, y) = ½(x∂₁H + y∂₂H)(x, y). Its projection G₁(x) = E G(x, Y) equals √π e^{−x²/4}(x²/8 − 1/4) up to a constant, computed with E[e^{−(x−Y)²/2}] = 2^{−1/2} e^{−x²/4} and the moments of the normal law. The decomposition of a double-sum statistic into projections [7, Chapter 5] gives Var T′(1) = 4N Var G₁ + O(1), and Var G₁ = γ.

**Proposition 4.** *Reduction.* For fixed directions let T_a(ε) be the statistic of the slice aᵀ(I + εΔ)z. Everything is smooth in ε with integrable derivatives, so Cov(S′_a, S′_{a′} | a, a′) = ∂_ε ∂_{ε′} Cov(T_a(ε), T_{a′}(ε′)) = ∂_ε ∂_{ε′} Φ(s, s′, c) at ε = ε′ = 0, where s = |(I + εΔ)a|² = 1 + 2εδ + O(ε²), s′ = 1 + 2ε′δ′ + O(ε′²) and c = aᵀ(I + εΔ)(I + ε′Δ)a′ = r + (ε + ε′)e + εε′b, with δ = aᵀΔa, δ′ = a′ᵀΔa′, e = aᵀΔa′ and b = aᵀΔ²a′. Here Φ stands for the explicit formula of Proposition 6, which is smooth near (1, 1, r) for all |r| ≤ 1 and symmetric in s and s′; for the integral, the weights e^{−t²/2} dominate all derivatives there. The chain rule gives

    4δδ′ Φ_{ss′} + 2(δ + δ′)e Φ_{sc} + e² Φ_{cc} + b Φ_c.

The conditional mean of S′_a is the derivative of N D(s) + B(s), which is 2δB′(1) since D′(1) = 0. Its mean over a is 0, and it contributes 4B′(1)² E δ²/M with E δ² = ϱ.

*Equal directions* (weight 1/M). Here r = 1, e = δ′ = δ and b = |Δa|², with E b = tr Δ²/K = 1/K. This is the first bracket.

*Different directions* (weight 1 − 1/M). Given a, rotations that fix a leave the law of a′ unchanged, so for a function f of r, E[a′a′ᵀ f | a] = αI + βaaᵀ with α = E[f(1 − r²)]/(K − 1) and β = E[f P₂], and E[a′ f | a] = E[r f] a. With tr Δ = 0 and E|Δa|² = 1/K this gives E[δδ′f] = ϱ E[f P₂], E[δe f] = E[δ′e f] = ϱ E[r f], E[e² f] = E[f(1 − r²)]/(K(K − 1)) + ϱ E[f P₂] and E[b f] = E[r f]/K. This is the second bracket.

*Leading form.* All terms of Φ that are unbounded in N are in 4((N − 1)²/N) Γ*, where Γ* has the factors uₗu′ₘ that vanish at s = s′ = 1. So they enter only Φ_{ss′}, with the value 4((N − 1)²/N) Γ(r), and contribute 16((N − 1)²/N) ϱ [γ/M + (1 − 1/M) E(Γ P₂)], where E(Γ P₂) = D″(1)²/(K(K + 2)) + O(K^{−3}) by the proof of Proposition 6. For the other terms, Φ_c(1) = 4η + O(1/N), since the derivative of E[H(X, Y) H(X′, Y′)] in the correlation at r = 1 is 2 E[∂₁H(X, Y)²]; the rest of the first bracket is O(1/K²). By Proposition 5 (b), Φ(1, 1, r) = 2S₂² r² + O(r⁴) for every N, so Φ_{cc} = 4S₂² + O(r²) and Φ_c = 4S₂² r + O(r³), and the third and the fifth term of the second bracket give 4S₂²/K² each, up to O(K^{−3}). The remaining terms are O(K^{−3}): Φ_{sc} = O(r), the part of Φ_{ss′} that is bounded in N is O(r²), and E P₂ = 0. Replacing (N − 1)²/N by N, 1 − 1/M by 1 and K + 2 by K in the third term stays within the bound on R. For the integral S₂ = B′(1) = 2D″(1), so 8S₂² = 32 D″(1)².

**Proposition 5.** Here T = (1/N) Σⱼₖ H(Xⱼ, X_k) with H(x, y) = Σₗ wₗ[(cos tₗx − gₗ)(cos tₗy − gₗ) + sin tₗx sin tₗy], and E cos(tX) = g(t), E sin(tX) = 0 give E H(x, Y) = 0, so the splitting of Propositions 1 and 2 applies. For (X, X′) normal with correlation r, aX ± bX′ is normal with variance a² + b² ± 2abr, so E cos(aX) cos(bX′) = g(a)g(b) cosh(abr) and E sin(aX) sin(bX′) = g(a)g(b) sinh(abr); the mixed terms vanish by symmetry. With cₗ = cos tₗx − gₗ and sₗ = sin tₗx, E[H(X, Y) H(X′, Y′)] = Σₗₘ wₗwₘ[(E cₗ(X)cₘ(X′))² + (E sₗ(X)sₘ(X′))²] gives C(r). Since H(x, x) = Σₗ wₗ(1 + gₗ² − 2gₗ cos tₗx), Cov(H(X, X), H(X′, X′)) = 4 Σₗₘ wₗwₘ gₗgₘ Cov(cos tₗX, cos tₘX′) gives V(r). (b) From cosh u − 1 = u²/2 + O(u⁴) and sinh u = u + O(u³), C(r) = S₂²r² + O(r⁴) and V(r) = 2S₂²r² + O(r⁴), so the terms in N cancel. (c) Every slice is N(0, 1) whatever its direction, so the mean of S given the directions is constant, and Var S is the average over the directions of the conditional covariances. Two different fresh directions have r with the stated density and E r² = 1/K.

**Proposition 6.** *Split.* Given the directions, slice m is N(0, 1 + δ_m), and E[S | directions] = (1/M) Σ_m [N D(1 + δ_m) + B(1 + δ_m)]. With Var S = Var E(S | directions) + E Var(S | directions) and independent directions this gives the first term exactly.

*Covariance of two slices.* Let X = aᵀz and X′ = a′ᵀz have variances s = 1 + δ and s′ = 1 + δ′ and covariance c = r + e with e = aᵀΔa′ (for a = a′: r = 1 and e = δ). Put qₗ = e^{−stₗ²/2}, uₗ = qₗ − gₗ, likewise q′ₗ and u′ₗ with s′, and

    Pₗₘ = Cov(cos tₗX, cos tₘX′) = qₗq′ₘ(cosh(tₗtₘc) − 1),   Qₗₘ = E[sin tₗX sin tₘX′] = qₗq′ₘ sinh(tₗtₘc).

Then H(x, y) = h₀ + h(x) + h(y) + H̃(x, y) with h₀ constant, h(x) = Σₗ wₗuₗ(cos tₗx − qₗ) and H̃(x, y) = Σₗ wₗ[(cos tₗx − qₗ)(cos tₗy − qₗ) + sin tₗx sin tₗy], which has mean 0 in each argument. Counting the index pairs that coincide gives, exactly,

    Cov(T, T′) = 2(1 − 1/N) C* + V*/N + 4((N − 1)²/N) Γ* − 4(1 − 1/N) Σₗₘ wₗwₘ (gₗu′ₘ + uₗgₘ) Pₗₘ,
    C* = Σₗₘ wₗwₘ (Pₗₘ² + Qₗₘ²),   V* = 4 Σₗₘ wₗwₘgₗgₘ Pₗₘ,   Γ* = Cov(h(X), h′(X′)) = Σₗₘ wₗwₘuₗu′ₘ Pₗₘ.

*Expansion.* Move (s, s′, c) on the straight line from (1, 1, r). Every point on it is again the covariance of a normal pair, so qₗq′ₘ e^{|tₗtₘc|} ≤ 1 there, and the first two derivatives of P and Q are at most polynomials in the knots, which are summable against the weights (integrable against e^{−t²/2} for the integral). Write (N − 1)²/N = N − 2 + 1/N. The part of Cov(T, T′) without the factor N is F(r), plus terms linear in δ, δ′ and e with coefficients that depend on r and N only, plus at most C(δ² + δ′² + e²). The linear terms have mean 0: for fixed a, the mean of a function of aᵀa′ over a′ does not depend on a and E δ = 0; and E[a′ f(aᵀa′) | a] is a multiple of a, so E[e f(r)] is a multiple of E aᵀΔa = 0. For the part with the factor N, uₗ = −(tₗ²/2)gₗδ + O(δ²) gives

    |Γ* − δδ′Γ(r)| ≤ C |δδ′| [|e|(|r| + |e|) + (|δ| + |δ′|)(r² + e²)].

*Moments.* A homogeneous polynomial of bounded degree in a uniform direction a = g/|g|, with g standard normal and independent of |g|, has L^p norm at most a constant times its L² norm, with a constant that does not depend on K, since this holds for g and E|g|^q ≥ K^{q/2} for q ≥ 2. Hence in every L^p the variables δ and e are at most C‖Δ‖_F/K, and r is at most C K^{−1/2}, where ‖Δ‖_F/K ≤ K^{−1/2}/2 by ‖Δ‖ ≤ 1/2. For two different directions the remainders are therefore at most C‖Δ‖²_F/K² and C N(‖Δ‖_F/K)³K^{−1/2}. For the M pairs with a = a′, of total weight 1/M, they are at most C‖Δ‖²_F/K² and C N(‖Δ‖_F/K)³. This is the bound on R.

*The third term.* Since tr Δ = 0, a ↦ aᵀΔa is a spherical harmonic of degree 2, so E[δ Γ(r) | a′] = δ′ E[Γ(r)(K r² − 1)/(K − 1)], and E δ² = 2‖Δ‖²_F/(K(K + 2)). Here E[r²(K r² − 1)/(K − 1)] = 2/(K(K + 2)), and the higher powers of r contribute O(K^{−3}). With Γ(r) = (D″(1)²/2) r² + O(r⁴), since D″(1) = (1/2) Σₗ wₗtₗ⁴gₗ², the leading form follows with an error of order N‖Δ‖²_F/K⁵. The moments of δ follow from a = g/|g| with g standard normal and independent of |g|: the cumulants of gᵀΔg are 2^{n−1}(n − 1)! tr Δⁿ, so E(gᵀΔg)² = 2 tr Δ² and E(gᵀΔg)⁴ = 12 (tr Δ²)² + 48 tr Δ⁴, while E|g|⁴ = K(K + 2) and E|g|⁸ = K(K + 2)(K + 4)(K + 6). For E(δδ′r²), E[(a′ᵀΔa′)(a′ᵀa)²] = 2 aᵀΔa/(K(K + 2)) for a uniform a′.

## Scope and status

| Result | Scope | Status | Posted |
|---|---|---|---|
| Proposition 1 | Null N(0, 1), exact integral with weight e^{−t²/2}, every N | Lean (`integral_cfStat`, `variance_cfStat`); checked numerically | 2026-11-22 |
| Proposition 2 | Null N(0, I_K), any directions; the expansion in r for uniform directions | Lean for the covariance of two slices and its expansion for \|r\| ≤ 1/2 (`cov_cfStat`, `cov_form_expand`), for all \|r\| ≤ 1 and for Var S with its O(1/K²) remainder (`gauss_expand_all`, `var_S_gauss`); checked numerically | 2026-11-22 |
| Proposition 3 | Null, the isotropic scale direction; (b) up to O(1) in the variance | (a): Lean for the minimizer in [1 − 4/N, 1] over scales s ≥ 1/2 and N ≥ 8 (`argmin_mem`) and for the expansion s* = 1 − 2/N + O(1/N²) for N ≥ 16 (`argmin_expand`); (b): Lean for Var T′(1) = 4Nγ + O(1) (`variance_deriv_epT_bound`), Claim for the resulting deviation of the minimizer; checked numerically | 2026-11-22 |
| Proposition 4 | Null, traceless shape directions, fresh uniform directions per batch; exact for all K ≥ 2, M, N; the leading form with a remainder bound with an unspecified constant | Lean for any knots and real weights (`var_shape_exact`, `var_shape_leading`); Claim for the integral; checked numerically | leading form 2026-11-22, exact 2026-12-22 |
| Proposition 5 | Null, any knots and positive weights; (c) for fresh uniform directions | Lean (`integral_quadStat`, `covariance_quadStat`, `quad_expansion`, `var_S_quad`, `inner_density`); checked numerically | 2026-11-24 |
| Proposition 6 | z ∼ N(0, I + Δ), tr Δ = 0, ‖Δ‖ ≤ 1/2, fresh uniform directions; remainder bound with an unspecified constant | Claim; checked numerically | 2026-11-24, remainder bound 2026-12-22 |

Not covered: embeddings that are not normal, normal embeddings with ‖Δ‖ > 1/2, the values of the constants in the remainder bounds of Propositions 4 and 6, and the gradient through a nonlinear encoder.

## Lean

The folder [`lean/`](lean/) holds the library `SigregVar` (Lean 4.36.0-rc1, Mathlib revision `d875a8de5222f62cf1c2fafc7984588adadc990a`), with copies of the libraries `SigregDim` and `LejepaDyn` that it builds on. It uses only the standard axioms; [`lean/axioms.txt`](lean/axioms.txt) lists the output of `#print axioms` for every named theorem.

- `SigregVar/Scale.lean`: Proposition 3 (a) in the following form. For N independent samples with law N(0, s), the expected value of N times the statistic is N D(s) + B(s) (`LejepaDyn.expected_stat_gaussian`). Here D′(1) = 0 and B′(1) = 2 D″(1) (`epD'_one_eq`, `epB'_one_eq`), the function increases strictly on [1, ∞) and decreases strictly on [1/2, 1 − 4/N] (`hN_strictMonoOn`, `hN_strictAntiOn`), and for N ≥ 8 every minimizer over [1/2, ∞) lies in [1 − 4/N, 1] (`argmin_mem`). A minimizer exists (`argmin_exists`), and for N > 8 the point 1/2 is not one (`half_not_min`).
- `SigregVar/DoubleSum.lean`: the splitting step of Propositions 1, 2 and 5 for general kernels. For a batch of N independent pairs with common law P and bounded symmetric kernels H and H′ whose mean over one argument is 0, the statistic (1/N) Σ_{j,k} H(x_j, x_k) has mean E H(X, X) (`integral_doubleSum`), and the statistics of the two slices have covariance 2(1 − 1/N) E[H(X, Y) H′(X′, Y′)] + Cov(H(X, X), H′(X′, X′))/N, where (X, X′) and (Y, Y′) are independent with law P (`cov_doubleSum`). The case of one slice is the variance (`var_doubleSum`). An example with N = 2 fair signs meets all hypotheses and has variance 1 (`doubleSum_content`), and for a kernel whose mean is not 0 the variance formula fails (`doubleSum_needs_degenerate`).
- `SigregVar/GaussKernel.lean`: Propositions 1 and 2 for the integral. The statistic is (1/N) Σ_{j,k} H(x_j, x_k) (`kernel_form`), H is bounded, symmetric and has mean 0 in one argument (`abs_gker_le`, `gker_symm`, `integral_gker`), and its moments have the closed forms C(r) and V(r) for |r| ≤ 1 (`integral_gker_mul_gker`, `cov_gker_diag`). Hence the mean and the variance of one slice (`integral_cfStat`, `variance_cfStat`), and the covariance of two statistics for a batch of independent normal pairs with correlation r (`cov_cfStat`), which differs from (4π/27) r² by at most 3r⁴ for |r| ≤ 1/2 and every N ≥ 1 (`cov_form_expand`).
- `SigregVar/QuadKernel.lean`: Proposition 5 (a) and (b) for any knots and any real weights: the kernel form (`statistic_eq_doubleSum`), the mean (`integral_quadStat`), the covariance of two slices with the closed forms (`covariance_quadStat`), and the expansion with one constant for all N and |r| ≤ 1 (`quad_expansion`).
- `SigregVar/ScaleGrad.lean`: Proposition 3 (b). The derivative of T(s) at s = 1 is a double sum (`hasDerivAt_epT_scale`), its projection is G₁ (`integral_G`) with Var G₁ = γ > 0 (`variance_G1`, `scaleGamma_pos`), and |Var T′(1) − 4Nγ| is bounded by one constant for every N (`variance_deriv_epT_bound`).
- `SigregVar/Directions.lean`: random directions, for every bounded measurable symmetric kernel with mean 0 in one argument. Two unit directions with aᵀa′ = r turn a normal batch into independent pairs with correlation r (`map_pair`, `cov_slices`). For M independent directions, Var S = F(1)/M + (1 − 1/M) E F(aᵀa′) (`var_S`). For uniform directions E r² = 1/K and E r⁴ = 3/(K(K + 2)) (`moment_two`, `moment_four`, `uniform_fourth_moments`), so an expansion F(r) = c r² with error K₀r⁴ on [−1, 1] gives Var S = F(1)/M + (1 − 1/M) c/K up to 3K₀/(K(K + 2)) (`var_S_bound`).
- `SigregVar/Assemble.lean`: the variance of S for the two kernels of this page. The expansion of F in r holds with one constant for all N and |r| ≤ 1 (`gauss_expand_all`), which gives Var S of Proposition 2 with an error of at most 3K₀/(K(K + 2)) (`var_S_gauss`) and Proposition 5 (c) for any knots and real weights (`var_S_quad`). The inner product of two independent uniform directions has the stated density for K ≥ 2 (`inner_density`), and none for K = 1 (`inner_density_needs_two`). Every minimizer of N D + B over [1/2, ∞) is 1 − 2/N up to C/N² for all large N (`argmin_expand`). The lemmas `var_S_gauss_content`, `var_S_quad_content` and `argmin_expand_content` show that the statements are not empty.
- `SigregVar/Shape.lean`: Proposition 4 for finitely many knots and any real weights. The covariance of two slice statistics with variances s, s′ and covariance c is the explicit sum Φ(s, s′, c) (`Phi_formula`), the covariance of the derivatives is its mixed derivative (`deriv_cov`), and the four averages over two independent uniform directions are as stated (`sphere_averages`). Hence E S′ = 0 and the exact variance for all K ≥ 2 and M, N ≥ 1 (`var_shape_exact`), and the leading form with one constant in the remainder bound (`var_shape_leading`). `var_shape_exact_content` shows that the variance is positive for K = 2 and M = N = 1.

Not formalized: scales below 1/2 in Proposition 3 (a), the deviation of the minimizer for a single batch in Proposition 3 (b), Proposition 4 for the integral in place of a finite set of knots, and Proposition 6.

## Simulations

Scripts in [`sim/`](sim/), run with NumPy and SciPy, with asserts, on one core.

- `null_moments.py`: the kernel form against a direct quadrature of the integral (to 10⁻⁸). The null mean at N = 16 and 128 (within 1.3 standard errors) and the variances of one slice and of the average of 8 slices with K = 32 (within 8 %, 4000 batches). The expansions of C and V at r = 0 and the cancellation of N in the 1/K term.
- `scale_noise.py`: the minimizer s* of N D + B at N = 64, 256 and 1024 (N²(s* − 1 + 2/N) between 0.99 and 1.00), the constant γ, the variance of T′(1) at N = 64 and 256 (ratios 1.02 and 0.96), and a finite-difference check of T′(1).
- `shape_noise.py`: the derivative S′ against finite differences, η and the identity E[G₁(X)(X² − 1)] = D″(1) by random sampling, and the variance of S′ against Proposition 4 for K = 16 (M = 1, 8, 64, 256) and K = 32 (M = 1, 64, 256), with N = 64: ratios between 0.86 and 1.08.

- `quadrature_moments.py`: the formulas of Proposition 5 against the closed forms of Propositions 1 and 2 (a fine grid for the integral, to 10⁻⁹, also at r = 0.37). For both quadratures in use: the r² coefficient 2S₂² at N = 2, 64 and 4096, the mean, the variance of one slice and the covariance of two slices with r = 0.6 at N = 32 (40000 batches, within 6 % and 10 %), the exact average E F(r) at K = 16, 128 and 1024, and Var S for K = 16, M = 8 against part (c) (6000 batches, within 3 %).
- `alt_variance.py`: Proposition 6 with the quadrature of the code of [1], K = 16 and Δ with eigenvalues ±0.3: the variance of S for M = 4 and 16 and N = 64, 256 and 1024 against the prediction (3000 batches each, ratios between 0.99 and 1.06), G₁ against a finite difference in s, and the spread of δ² against the closed form for ρ (1.207 and 1.206).
- `prop4_exact.py`: the exact variance of S′ in Proposition 4 against direct simulation in seven cases with K from 2 to 16, M from 1 to 64, N from 1 to 64 and two shapes of Δ (2000 to 200000 batches, all within 1.5 standard errors), and against the leading form.
- `prop6_bound.py`: the exact covariance of two slices with unequal variances against simulation (60000 batches), the identity for E[δδ′Γ(r)] by sampling, and the remainder of Proposition 6 divided by its bound without the constant, for K from 2 to 256, N from 1 to 10⁶ and two shapes of Δ: at most 0.77 for equal and 0.48 for different directions.

Related work: that SIGReg falls short of its isotropic normal target in practice, with an excess that grows with the batch size, and a regularizer of the marginal laws of the magnitude and the direction of the features instead, are in [8].

## References

1. R. Balestriero, Y. LeCun. LeJEPA: provable and scalable self-supervised learning without the heuristics. arXiv:2511.08544, 2025.
2. T. W. Epps, L. B. Pulley. A test for normality based on the empirical characteristic function. Biometrika 70, 1983.
3. L. Baringhaus, N. Henze. A consistent test for multivariate normality based on the empirical characteristic function. Metrika 35, 1988.
4. N. Henze, B. Zirkler. A class of invariant consistent tests for multivariate normality. Communications in Statistics, Theory and Methods 19, 1990.
5. E. Zimmermann, H. Wiltzer, J. Szeto, D. Alvarez-Melis, L. Mackey. KerJEPA: kernel discrepancies for Euclidean self-supervised learning. arXiv:2512.19605, 2025.
6. L. Nicollier, E. Meinhardt-Llopis, M. Dunitz, M. Pic, P. Musé, G. Facciolo. Expanding SPHERE-JEPA: a family of statistical regularizers for the hypersphere. arXiv:2606.17603, 2026.
7. R. J. Serfling. Approximation Theorems of Mathematical Statistics. Wiley, 1980.
8. R. Das, P. Chaudhari. LeJEPA features are not isotropic, and should not be. arXiv:2611.31216, 2026.

## Use of AI

Claude Opus 5.5, Claude Opus 5.6 and Claude Sonnet (Anthropic) were used throughout this research: to explore approaches, to develop and check the derivations, to write the simulation scripts, and to draft the text.
