# LeJEPA with an over-complete embedding: an exactly normal embedding pays a power of the noise level

Written 21 Nov 2026.

LeJEPA [3] trains an encoder so that the embeddings of two views of the same scene are close, while the SIGReg regularizer pushes the embedding distribution towards an isotropic normal law. In [1] it was proved that, in a normal world and with an encoder output dimension M equal to the latent dimension N, every encoder that meets both goals exactly recovers the latent variables up to an orthogonal map. What happens for M > N, the over-complete case used in practice, was stated as open in [2]. The results below answer the exact form of this question. For M > N an exactly normal embedding exists only for encoders that are not locally slope-bounded, and its alignment loss is at least of order (1 − ρ)^{N/M} instead of the order 1 − ρ reached for M = N. The bound follows from information theory and holds for every world, not only the normal one.

**Setting.** The normal world of [1, Section 3.1.1]: z ∼ N(0, I_N), and the second view is z′ = ρz + √(1 − ρ²) η with η ∼ N(0, I_N) independent of z and 0 ≤ ρ < 1. An encoder is a measurable map h : ℝ^N → ℝ^M applied to both views, and its alignment loss is

    L(h) = E ‖h(z′) − h(z)‖²,

the loss of equation (2) of [1]. Exact SIGReg means that h(z) ∼ N(0, I_M), the constraint of equation (2) of [1]. This is the case where the SIGReg statistic over all directions vanishes, since all one-dimensional projections are then standard normal. A finite set of directions with a vanishing statistic is a weaker condition and is not covered. For M = N the smallest loss under exact SIGReg is 2N(1 − ρ), attained exactly by the orthogonal maps [1, Theorem 1].

More generally, Theorem 1 uses only a pair of views (x, x′) with the same distribution and finite mutual information I = I(x; x′), measured in nats. In the normal world, I = (N/2) log 1/(1 − ρ²).

## Results

**Theorem 1 (alignment under exact SIGReg).** If h(x) ∼ N(0, I_M), then

    L(h) ≥ M e^{−2I/M}.

In the normal world, every encoder with h(z) ∼ N(0, I_M) has

    L(h) ≥ max{ M (1 − ρ²)^{N/M}, 2M(1 − ρ) }.

For M = N the first term is N(1 − ρ²), and its ratio to the optimum 2N(1 − ρ) of [1] is (1 + ρ)/2, which tends to 1 as ρ → 1.

**Corollary 2 (the over-complete gap).** For M > N, the smallest loss under exact SIGReg divided by the matched optimum 2N(1 − ρ) is at least M(1 − ρ²)^{N/M} / (2N(1 − ρ)), which grows like (1 − ρ)^{−(M−N)/M} as ρ → 1. So for M > N no encoder with an exactly normal embedding comes close to the alignment of the matched case, and the gap widens as the views become more similar.

**Proposition 3 (no slope-bounded encoder).** Call h locally slope-bounded if every point has a neighbourhood U and a constant C with ‖h(x) − h(y)‖ ≤ C‖x − y‖ for x, y in U. For M > N, no locally slope-bounded encoder, and so no neural network with slope-bounded activations, satisfies h(z) ∼ N(0, I_M). The law of h(z) is then singular with respect to volume.

**Theorem 4 (near-normal embeddings).** Suppose the law of X = h(x) has a density and E‖X‖² = M, and let K be its relative entropy with respect to N(0, I_M). Then

    K ≥ (M/2) log(M / L(h)) − I.

In the normal world, an encoder with matched-level alignment L(h) ≤ cN(1 − ρ) therefore has K ≥ ((M − N)/2) log 1/(1 − ρ) − C for a constant C that depends on M, N and c only. The theorem applies to encoders whose output has a density, for example encoders with injected noise. For a deterministic locally slope-bounded encoder with M > N the relative entropy is infinite by Proposition 3.

**Example (an exactly normal over-complete encoder).** For N = 1 and M = 2, the following space-filling map sends z ∼ N(0, 1) to N(0, I_2), up to the resolution of the curve. Fold z to s = |2Φ(z) − 1|, which is uniform on [0, 1). Then use the polar map of two independent standard normal variables, (a, b) ↦ √(−2 log(1 − a)) (cos 2πb, sin 2πb). The a-range is cut into annular bands: radii halve towards the centre, and the mass halves towards the tail. Each band of s is sent to the same band of a, and the band is filled by space-filling curves on K cells in b, with K chosen so that every cell is round after the polar map. For 1 − ρ between 10⁻¹⁰ and 10⁻⁵, the loss of this map is between 4.94 and 5.10 times the bound 2√(1 − ρ²) of Theorem 1. So, numerically, the order (1 − ρ)^{N/M} of Theorem 1 is reached with a constant of about 5. Applied to each coordinate, the same map gives M = 2N for every N, with N times the loss and the same ratio to the bound.

**Theorem 11 (the order is sharp).** Let M = kN with an integer k ≥ 2. There are a constant C_k and an encoder h that does not depend on ρ with h(z) ∼ N(0, I_M) and L(h) ≤ C_k N (1 − ρ)^{N/M} for all 0 ≤ ρ < 1. So the order (1 − ρ)^{N/M} of Theorem 1 is the right one for these M.

These results give a possible reason for the observation of [1, Appendix H.13] that encoders trained with a SIGReg penalty and M > N leave the surplus dimensions collapsed or fill them with nonlinear functions of z. By Theorem 1 and Corollary 2, an exactly normal embedding in M > N dimensions costs far more alignment than the matched case allows.

## Proofs

**Theorem 1.** Write X = h(x) and Y = h(x′). Both have the law N(0, I_M), since x and x′ have the same law. By the data processing inequality [4, Theorem 2.8.1], I(X; Y) ≤ I(x; x′) = I. By the rate distortion function of N(0, I_M) under squared error [4, Theorem 10.3.3], any pair with E‖X − Y‖² = L has I(X; Y) ≥ (M/2) log(M/L) when L ≤ M. The total distortion is L, so the distortion per coordinate is L/M. Hence (M/2) log(M/L) ≤ I, that is, L ≥ M e^{−2I/M}; for L > M this holds trivially. In the normal world, the pairs (zᵢ, z′ᵢ) are independent with correlation ρ, so I = (N/2) log 1/(1 − ρ²), which gives the first term. For the second term, let T_ρ f(z) = E f(ρz + √(1 − ρ²) η), the noise semigroup that keeps the normal law, so that E[f(z) f(z′)] = E[f(z) T_ρ f(z)]. Expanding a function f of z with mean zero in the orthogonal polynomials of the normal density, with P_d f its part of degree d, gives E[f(z) f(z′)] = Σ_{d≥1} ρ^d ‖P_d f‖² ≤ ρ Var f [5, Chapter 11]. Each coordinate of h has mean 0 and variance 1, so L = 2M − 2 Σᵢ E[hᵢ(z) hᵢ(z′)] ≥ 2M(1 − ρ).

**Proposition 3.** A slope-bounded map sends a compact subset of ℝ^N to a set of dimension at most N, which has volume 0 in ℝ^M for M > N [6]. Since ℝ^N is a countable union of compact sets, h(ℝ^N) is a set of volume 0 that carries the whole law of h(z), whereas N(0, I_M) gives it measure 0.

**Theorem 4.** For X with a density p, the differential entropy is h(X) = (M/2) log(2π) + E‖X‖²/2 − K, which is (M/2) log(2πe) − K when E‖X‖² = M. Then I(X; Y) = h(X) − h(X | Y) and h(X | Y) = h(X − Y | Y) ≤ h(X − Y) ≤ (M/2) log(2πe L/M), since among the random vectors W in ℝ^M with E‖W‖² ≤ L the entropy is largest for N(0, (L/M) I_M) [4, Theorem 8.6.5]. So I ≥ I(X; Y) ≥ (M/2) log(M/L) − K. For the normal world, insert L ≤ cN(1 − ρ) and I = (N/2) log 1/(1 − ρ²), and use 1 − ρ² ≥ 1 − ρ.

**Theorem 11.** It is enough to treat N = 1, M = k ≥ 2 and to apply the result to each coordinate of z. C denotes constants that depend on k only.

*Construction.* Let γ be the law N(0, I_k) and φ the standard normal density. Order the points κ₁, κ₂, ... of ℤ^k so that nⱼ = |κⱼ| does not decrease; then nⱼ₊₁ ≤ nⱼ + 1, since a unit step outward in one coordinate leads to a point with norm in (nⱼ, nⱼ + 1]. Let Qⱼ = κⱼ + [0, 1]^k and mⱼ = γ(Qⱼ). The variable |z| has the density 2φ on [0, ∞). Divide [0, ∞) into consecutive intervals Jⱼ = [yⱼ₋₁, yⱼ) of mass mⱼ. Let H : [0, 1] → [0, 1]^k be the Hilbert curve, which maps the uniform law to the uniform law and satisfies |H(s) − H(t)| ≤ C|s − t|^{1/k} [12, Section 2]. Let Ψⱼ map the uniform law on [0, 1]^k to γ restricted to Qⱼ and normalized, by the monotone map in each coordinate. For y in Jⱼ let uⱼ(y) be the mass of [yⱼ₋₁, y) divided by mⱼ, g(y) = Ψⱼ(H(uⱼ(y))) and h(z) = g(|z|). Then h(z) ∼ N(0, I_k).

*Estimates for one cube.* Write n = nⱼ. On Qⱼ the norm is between n − √k and n + √k, so mⱼ ≥ C⁻¹e^{−n²/2 − Cn}. The mass of [yⱼ₋₁, ∞) is the sum of mᵢ over i ≥ j. It is at least mⱼ, and at most Ce^{−n²/2 + Cn}, since these cubes lie outside the ball of radius n − √k. With P(|z| ≥ y) ≤ e^{−y²/2} and φ(y) ≤ C(1 + y) P(|z| ≥ y) this gives yⱼ₋₁ ≤ n + C, also yⱼ ≤ n + C, and 2φ ≤ Ce^{−n²/2 + Cn} ≤ Ce^{Cn}mⱼ on Jⱼ. So uⱼ has slope at most Ce^{Cn}, and Ψⱼ has slope at most e^{n + 1/2}. Hence |g(y) − g(y′)| ≤ Ce^{Cnⱼ}|y − y′|^{1/k} for y, y′ in Jⱼ.

*Both views in one interval.* E[|z′ − z|² | z] ≤ (1 − ρ)(z² + 2), so E[|z′ − z|^{2/k} | z] ≤ C(1 + |z|)(1 − ρ)^{1/k} as k ≥ 2. The contribution to L(h) is at most C(1 − ρ)^{1/k} Σⱼ mⱼe^{Cnⱼ}(1 + yⱼ) ≤ C(1 − ρ)^{1/k}.

*Views in different intervals.* By |h(z) − h(z′)|² ≤ 2|h(z)|² + 2|h(z′)|² and symmetry, the contribution is at most 4 Σⱼ (nⱼ + √k)² P(|z| ∈ Jⱼ, |z′| ∉ Jⱼ). In this event |z′ − z| is at least the distance of |z| to an end point of Jⱼ, and |z′ − z| ≤ Dⱼ = (1 − ρ)yⱼ + √(1 − ρ²)|η|, which is independent of z. So the probability is at most 2 sup_{Jⱼ}(2φ) E Dⱼ ≤ Ce^{−nⱼ²/2 + Cnⱼ}√(1 − ρ). At most C(1 + n)^k points of ℤ^k have norm in [n, n + 1), so the sum converges, and the contribution is at most C√(1 − ρ) ≤ C(1 − ρ)^{1/k}.

## Linear identifiability in the over-complete case

The question of [2] is whether SIGReg isotropy still yields usable approximate identifiability when M > N. For a
misspecified output dimension, [1, Section 6.5] observes that the surplus coordinates carry nonlinear functions of z,
and states as open which subspace is kept for M < N. The results below separate two effects: what whitening alone allows, and
what exact normality adds. They also cover worlds with nuisance coordinates, which observations of real scenes always
have. The variational principle behind Theorem 5, that whitened encoders minimizing the alignment loss pick the
slowest eigenfunctions of the transition operator, is that of slow feature analysis [7, 8, 9]; what is added here is
the explicit answer in these worlds.

**Setting with nuisance.** x ∼ N(0, I_d) and x′ = Rx + (I − R²)^{1/2} η with R = diag(ρ₁, ..., ρ_d), 0 ≤ ρᵢ < 1; the
latent z consists of N of the coordinates, and the others are nuisance. For d = N this is the normal world above. Let
T f(x) = E[f(x′) | x]. It is self-adjoint on L²(N(0, I_d)), with the products of Hermite polynomials as eigenfunctions
and eigenvalues ρ^k = ρ₁^{k₁} ⋯ ρ_d^{k_d} [5, Chapter 11].

**Theorem 5 (whitened encoders).** Every measurable h with E h = 0 and E hhᵀ = I_M, in particular every h with
h(x) ∼ N(0, I_M), satisfies

    L(h) ≥ 2 (M − λ₁ − ⋯ − λ_M),

where λ₁ ≥ λ₂ ≥ ⋯ are the eigenvalues ρ^k with k ≠ 0, counted with multiplicity. Equality holds exactly when the
coordinates of h span an eigenspace for λ₁, ..., λ_M. If the M-th largest ρᵢ exceeds both the (M + 1)-th and ρ₁², the
optimal encoders are h = Q(x_{i₁}, ..., x_{i_M}) for the M most persistent coordinates and an orthogonal Q. They are
linear, their output is N(0, I_M), and so they are also optimal under exact SIGReg. The latent z is then linearly
identifiable from every optimal encoder if and only if its N coordinates are among the M most persistent ones. A
nuisance coordinate with ρ > ρ_z^{1/2} contributes its quadratic Hermite feature before the latent does.

**Corollary 6 (no nuisance).** For d = N < M, the M largest eigenvalues include products of degree 2 or more, and the
whitened optimum fills surplus coordinates with Hermite features of z of these degrees. For equal ρ and
M ≤ N + N(N + 1)/2, quadratic features suffice and the smallest loss is 2N(1 − ρ) + 2(M − N)(1 − ρ²), of order 1 − ρ,
and z is read out exactly by a linear map. These encoders are not
normal, so exact SIGReg excludes them.

**Theorem 7 (linear readout under exact SIGReg).** Let d = N < M and h(z) ∼ N(0, I_M). No linear map A has
A h(z) = z almost surely. More precisely, if E‖A h(z) − z‖² ≤ δ, then

    L(h) ≥ (M − N) (1 + ρ²δ / (N(1 − ρ²)))^{−N/(M−N)}.

So an exactly normal embedding with a readout error small against 1 − ρ² has an alignment loss of order M − N, the loss
of independent features. An alignment loss ε forces δ ≥ N(1 − ρ²)[((M − N)/ε)^{(M−N)/N} − 1]/ρ². Together with
Theorem 1 this gives three regimes: for δ up to order 1 − ρ² the loss is of order 1, between 1 − ρ² and (1 − ρ²)^{N/M}
it is at least of order ((1 − ρ²)/δ)^{N/(M−N)}, and above (1 − ρ²)^{N/M} the bound of Theorem 1, of order
(1 − ρ²)^{N/M}, takes over. Linear identifiability under exact SIGReg is therefore approximate only, with a readout
error that has to be at least of order (1 − ρ²)^{N/M} for the alignment to reach the level of Theorem 1.

**Proofs.** Theorem 5: L(h) = 2M − 2 Σᵢ ⟨hᵢ, T hᵢ⟩, and the coordinates hᵢ are orthonormal and orthogonal to the
constants, so the sum is at most λ₁ + ⋯ + λ_M (the variational characterization of the sum of the largest eigenvalues
of a self-adjoint operator), with the stated equality case. The eigenvalues of degree 1 are the ρᵢ, and the largest
one of higher degree is ρ₁²; under the stated gaps the top M eigenvalues are ρ_{i₁}, ..., ρ_{i_M}. Theorem 7: choose an
orthonormal frame in which h = (h₁, v) with h₁ in the row space of A (dimension r ≤ N). Since h(z) is standard normal,
v ∼ N(0, I_{M−r}) is independent of u = A h(z), while v is a function of z. Hence, with z′ the second view,
I(v; v′) ≤ I(v; z′) ≤ I(v; z′, u) = I(v; z′ | u) ≤ I(z; z′ | u) = h(z′ | u) − h(z′ | z). The first term is at most
(N/2) log(2πe(ρ²δ + N(1 − ρ²))/N), since E‖z′ − ρu‖² ≤ ρ²δ + N(1 − ρ²), and the second is (N/2) log(2πe(1 − ρ²)).
The rate distortion step of Theorem 1, applied to the pair (v, v′), gives L(h) ≥ L(v) ≥ (M − r) e^{−2I(v; v′)/(M−r)}, and
k a^{−N/k} increases with k for a ≥ 1. If A h(z) = z almost surely, then v is a function of u = z and independent of
it, hence constant, which contradicts its unit variance.

## Finite SIGReg weight

LeJEPA does not impose exact normality: it adds the SIGReg statistic to the alignment loss with a finite weight. For the
Gaussian weight e^{−t²/2} of [3], the statistic of a direction θ is ∫₀^∞ |φ_θ(t) − e^{−t²/2}|² e^{−t²/2} dt, where
φ_θ is the characteristic function of θ · h(x). This equals (√(2π)/2) MMD²(θ · h(x), N(0, 1)) for the kernel
k(a, b) = e^{−(a−b)²/2}. Write D(h) for the average of this MMD² over uniformly random unit directions, and
J_μ(h) = L(h) + μ D(h). For a law concentrated at 0, D = 1 − √2 + 1/√3 ≈ 0.1631. For a linear encoder h(z) = Az of the
normal world, D(h) = E_θ g(|Aᵀθ|²) with g(v) = (1 + 2v)^{−1/2} − 2(2 + v)^{−1/2} + 3^{−1/2}.

**Theorem 8 (total collapse).** Let ρ_max be the maximal correlation of the two views (ρ in the normal world). For every
encoder with finite second moments,

    J_μ(h) ≥ J_μ(0) + (2(1 − ρ_max) − μ/M) tr Cov(h(x)).

So for μ < 2M(1 − ρ_max) the constant encoder h = 0 is the unique global minimizer of J_μ.

**Proposition 9 (leaving collapse).** In the normal world, along h = s U z with U an isometry from ℝ^N to ℝ^M,
J_μ = J_μ(0) + (2N(1 − ρ) − μ (N/M)(1 − √2/4)) s² + O(s⁴). So h = 0 is not a local minimizer once
μ > 2M(1 − ρ)/(1 − √2/4) ≈ 3.09 M(1 − ρ).

**Theorem 10 (nonlinear surplus features).** In the normal world with M > N, every linear encoder has
J_μ(Az) ≥ μ D*_lin(N, M) with D*_lin = min_A E_θ g(|Aᵀθ|²) > 0 (0.0393 for N = 1, M = 2). On the other hand there are
slope-bounded encoders h(z) = (z, g(z)), from which z is read off exactly, with D(h) as small as desired: as 1 − ρ → 0 the
infimum of J_μ over them tends to 0 for every μ > 0. So for 1 − ρ small against μ no linear encoder is near optimal:
the surplus coordinates carry nonlinear, oscillating functions of z, while z can stay exactly linearly readable.

Together with Theorem 7, which excludes an exact linear readout under exact SIGReg (μ = ∞), this gives four regimes for
M > N: total collapse for μ < 2M(1 − ρ); a linear, identifiable encoder with the surplus coordinates collapsed for
intermediate μ; identifiable encoders with nonlinear surplus coordinates for 1 − ρ small against μ; and, at μ = ∞, the
loss of an exact linear readout. The two middle regimes match the observation of [1, Appendix H.13] that the surplus
dimensions are either collapsed or filled with nonlinear functions of z. That D stays small for strongly oscillating
surplus coordinates is in line with the observation of [10] that SIGReg enforces normality only weakly, and with [11], where SIGReg used alone as a score
for frozen representations can rank a chance-level representation above a perfect one at identity covariance.

**Proofs.** Theorem 8: the kernel part gives E k(θ · X, θ · X′) ≥ 1 − E(θ · (X − X′))²/2 for independent copies X, X′,
and the cross term 2E e^{−(θ · X)²/4}/√2 is largest for X = 0, so D(h) ≥ D(0) − E_θ θᵀ Cov(h) θ = D(0) − tr Cov(h)/M.
Each coordinate satisfies E[hᵢ(x) hᵢ(x′)] − (E hᵢ)² ≤ ρ_max Var hᵢ, so L(h) ≥ 2(1 − ρ_max) tr Cov(h). Proposition 9: for
h = s U z, θ · h is N(0, s²|Uᵀθ|²), the closed form g gives D = D(0) − (1 − √2/4) s² E_θ|Uᵀθ|² + O(s⁴), and
E_θ|Uᵀθ|² = N/M. Theorem 10: g ≥ 0 vanishes only at v = 1, while |Aᵀθ|² = 0 on the directions orthogonal to the range of
A, so D(Az) > 0 for every A. If |A| → ∞ along a sequence, then along a subsequence
|Aᵀθ|² → ∞ for almost every θ and D(Az) → 3^{−1/2} > D(0). So the infimum is attained and positive. For the second part take
g_{K,R}(z) = Φ_R^{−1}(T(K Φ(z))), with Φ the normal distribution function, Φ_R^{−1} the quantile function of N(0, 1)
truncated to [−R, R], and T the triangle wave of period 1 with values in [0, 1]. As K → ∞, (z, g_{K,R}(z)) converges in
law to z together with an independent truncated normal coordinate, and D is continuous for convergence in law; as
R → ∞ that limit tends to N(0, I_2). Each g_{K,R} is slope-bounded, so L ≤ c_{K,R}(1 − ρ).

## Scope and status

| Result | Scope | Status | Posted |
|---|---|---|---|
| Theorem 1 | Exact SIGReg, h(x) ∼ N(0, I_M); any pair of views with finite mutual information; the normal world of [1] for the second statement | Lean (`theorem1_pair` for any pair of views, `theorem1_full` for the normal world, and for the second term the last step `align_lower_hermite`, assuming L = 2M − 2 Σᵢ cᵢ with correlations cᵢ ≤ ρ, the bound of [5]); checked numerically | 2026-11-21 |
| Corollary 2 | As Theorem 1, M > N | Claim | 2026-11-21 |
| Proposition 3 | Locally slope-bounded encoders, M > N | Lean (`not_map_eq`) | 2026-11-21 |
| Theorem 4 | Output law with a density and E‖X‖² = M | Lean (`theorem4_full` for the general bound; `kl_lower_gauss` for the step to the normal-world form, with the data processing and the entropy inequality as hypotheses) | 2026-11-21 |
| Theorem 5 | Encoders with E h = 0 and E hhᵀ = I_M (exact SIGReg included); normal worlds with nuisance coordinates | Lean (`whitened_lower`, `whitened_eq_iff`, `linear_optimal`, `identifiable_iff`), except the remark on the nuisance with ρ > ρ_z^{1/2}: Claim; checked numerically | 2026-12-10 |
| Corollary 6 | No nuisance, M > N; the formula for equal ρ and M ≤ N + N(N + 1)/2 | Lean for equal ρ and one optimal encoder that is not normal (`corollary6`); the rest: Claim; checked numerically | 2026-12-10 |
| Theorem 7 | Exact SIGReg, no nuisance, M > N | Lean (`no_exact_readout`, `theorem7`); the order in δ reached numerically for N = 1, M = 2 | 2026-12-10 |
| Theorem 8 | Any world with maximal correlation ρ_max < 1, finite second moments; D the SIGReg statistic for the weight e^{−t²/2} | Lean for the inequality with any finite direction set of second moment I/M, the correlation bound per coordinate as hypothesis; the uniform average over the sphere and uniqueness: Claim; checked numerically | 2026-12-11 |
| Proposition 9 | Normal world, encoders s U z | Claim; checked numerically | 2026-12-11 |
| Theorem 10 | Normal world, M > N | Claim; the crossover between the regimes numerical for N = 1, M = 2 | 2026-12-11 |
| Theorem 11 | Normal world, M = kN with an integer k ≥ 2, exact SIGReg; the constant is not explicit | Claim, with written proof | 2027-01-01 |
| Example | N = 1, M = 2 and M = 2N, 1 − ρ from 10⁻¹⁰ to 10⁻² | Numerical | 2026-11-21 |

Not covered: SIGReg with a finite set of directions, the location of the boundary between the identifiable regimes of Theorem 10 beyond numerics, encoders with a predictor, and a proof that the ratio of the example stays bounded as ρ → 1. If M/N is not an integer, Theorem 1 is not matched by a construction.

## Lean

The folder [`lean/`](lean/) holds the library `OverIdent` (Lean 4.36.0-rc1, Mathlib revision `d875a8de5222f62cf1c2fafc7984588adadc990a`). It uses only the standard axioms; [`lean/axioms.txt`](lean/axioms.txt) lists the output of `#print axioms` for every named theorem.

- `OverIdent/Bound.lean`: the inequalities of Theorems 1 and 4 for real numbers I, I(X; Y), L and K, with the information bounds as hypotheses (`DataProcessing`, `GaussianRD`, `ShannonLower`), which `Readout.lean` does without. From I(X; Y) ≤ I and the rate distortion bound, L ≥ M e^{−2I/M} (`align_lower`); in the normal world L ≥ M(1 − ρ²)^{N/M} (`align_lower_gauss`, with `exp_gauss` for the identity e^{−2I/M} = (1 − ρ²)^{N/M}). From per-coordinate correlations at most ρ, L ≥ 2M(1 − ρ) (`align_lower_hermite`). From I(X; Y) ≤ I and the entropy bound, K ≥ (M/2) log(M/L) − I (`kl_lower`), and the normal-world form of Theorem 4 with the constant C = (M/2) log(cN/M) (`kl_lower_gauss`).
- `OverIdent/Lipschitz.lean`: for N < M the range of a locally slope-bounded map ℝ^N → ℝ^M has volume 0 (`volume_range_eq_zero`), so the image of a probability measure under such a map is not absolutely continuous, and in particular not N(0, I_M) (`not_map_eq`, Proposition 3).
- `OverIdent/FiniteW.lean`: Theorem 8 on a general probability space. With the kernel form of the statistic, D(Y) ≥ D₀ − Var Y for one direction (`stat_ge`, D₀ = 1 − √2 + 1/√3 the value at 0, `stat_zero`), the sliced form D(X) ≥ D₀ − tr Cov(X)/M for weighted directions θₖ with Σ wₖ θₖ θₖᵀ = I/M (`sliced_ge`), L ≥ 2(1 − ρ) tr Cov(X) when each coordinate has equal second moments in the two views and correlation at most ρ (`align_ge`), and together L + c D(X) ≥ c D₀ + (2(1 − ρ) − c/M) tr Cov(X) (`collapse_bound`), with D = D₀ for the zero embedding (`sliced_zero`). `collapse_bound_nonvacuous` shows that all hypotheses hold for a fair sign X = ±1 with X′ = −X and ρ = 0, where tr Cov(X) = 1.
- `OverIdent/Readout.lean`: Theorems 1, 4 and 7 for encoders and mutual information as defined by the Kullback-Leibler divergence. The two views share (N/2) log 1/(1 − ρ²) of information (`mi_gauss`). Theorem 1 holds for any pair of views with equal laws and finite information (`theorem1_pair`) and in the normal world (`theorem1_full`), Theorem 4 for any encoder with E‖h‖² = M (`theorem4_full`). For N < M no matrix reads z out of an exactly normal embedding almost surely (`no_exact_readout`), and a readout error of at most δ forces the loss of Theorem 7 (`theorem7`). The rate distortion bound and the additivity of information are proved, not assumed. `theorem1_nonvacuous`, `theorem4_nonvacuous` and `theorem7_nonvacuous` show that the hypotheses can be met, and `theorem1_needs_normal` that normality is needed.
- `OverIdent/Spectral.lean`: Theorem 5 and Corollary 6 on L² of the normal law. The Hermite products are complete (`hermite_complete`) and are eigenfunctions of the noise operator with eigenvalues ρ^k (`noiseOp_eigen`). Every whitened encoder has loss at least 2(M − λ₁ − ⋯ − λ_M) (`whitened_lower`, from `ky_fan_op`), with the equality case for any threshold (`whitened_eq_iff`) and under a gap (`whitened_eq_iff_span`). Under the two gaps of Theorem 5 the optimal encoders are exactly Q x_I with Q orthogonal (`linear_optimal`), and the coordinates in J are a linear function of such an encoder exactly when J ⊆ I (`identifiable_iff`). For equal ρ and N < M ≤ N + N(N + 1)/2 the minimum is 2N(1 − ρ) + 2(M − N)(1 − ρ²), attained by an encoder that contains z and is not normal (`corollary6`).

Assuming: for `align_lower_hermite` and `align_ge` the per-coordinate correlation bound E[f(z) f(z′)] ≤ ρ Var f of [5, Chapter 11].

Not formalized: Corollary 2; the correlation bound of [5] in the second term of Theorem 1 and in Theorem 8; the remark on a nuisance after Theorem 5; for Corollary 6 different ρᵢ and that no optimal encoder is normal; the consequences of Theorem 7 for the three regimes; the uniform sphere average and uniqueness in Theorem 8, Proposition 9, Theorem 10, Theorem 11 and the example.

## Simulations

Scripts in [`sim/`](sim/), run with NumPy and SciPy, with asserts.

- `round_rate.py`: the encoder of the example, as a fixed map with 4¹⁶ points per cell. Checks that h(z) is close to N(0, I_2) (tests on the maximum distance between distribution functions, 2 · 10⁶ samples, correlation below 0.01), that the loss is above the bound of Theorem 1 at 9 values of 1 − ρ from 10⁻¹⁰ to 10⁻², and that its ratio to the bound stays below 5.5 and varies by less than 6 % over 1 − ρ from 10⁻¹⁰ to 10⁻⁵.
- `strip_rate.py`: a variant with squares of equal side in each strip, each filled by a space-filling curve (cells that are not round after the polar map), as a fixed map with 4¹⁶ cells per square. Checks that h(z) is close to N(0, I_2) (tests on the maximum distance between distribution functions, 10⁶ samples, correlation below 0.01), that the loss is above the bound of Theorem 1 at 13 values of 1 − ρ from 10⁻⁸ to 10⁻¹, and that the fitted exponent over 1 − ρ from 10⁻⁸ to 10⁻⁵ lies within 0.08 of 1/2; its ratio to the bound grows from 8.8 to 9.4 in this range.
- `hilbert_rate.py`: the same check for the map z ↦ Φ⁻¹(H(Φ(z))) with a plain space-filling curve H of the unit square and the normal distribution function Φ. The loss is above the bound at all 9 values of 1 − ρ from 10⁻⁵ to 10⁻¹, with a fitted exponent of about 0.35 in this range.
- `phase_check.py`: Theorem 5 (the Ky Fan bound attained by the linear encoder of the most persistent coordinates in a world with nuisance, 20 random whitened polynomial encoders above it, and a nuisance with ρ = 0.95 whose quadratic feature displaces a latent coordinate), Corollary 6 (the Hermite encoder attains its bound) and Theorem 7 (digit-interleaving encoders with an exactly normal law lie above the bound).
- `snake_hilbert.py`: for N = 1, M = 2 and 1 − ρ = 10⁻⁸, an encoder with a normal law up to the curve resolution, built from columns of squares in snake order, each filled by a Hilbert curve: δ from 6.9 × 10⁻⁴ to 3.8 × 10⁻⁵, and L(v)δ/(1 − ρ²) between 904 and 1758, so the order of Theorem 7 in δ is reached up to a large, slowly growing factor.
- `finite_weight.py`, `phase_finite.py`, `osc_rate.py`: the finite-weight objective for N = 1, M = 2 with the exact sliced statistic. They check the closed form of D for linear encoders, the inequality D(h) ≥ D(0) − tr Cov(h)/M on 30 random laws and J_μ(h) ≥ J_μ(0) for μ = 2M(1 − ρ) on 30 random encoders, the threshold of Proposition 9, and D*_lin = 0.0393 against an oscillating encoder with D below 10⁻⁴. Among the oscillating encoders with truncation R ≥ 1.5, the best one overtakes the best linear encoder at 1 − ρ ≈ 4 × 10⁻⁴ for μ = 0.1 and 1 − ρ ≈ 5 × 10⁻³ for μ = 1 (with smaller R the change can come at a somewhat larger 1 − ρ), and their best loss in the family scales like (1 − ρ)^{1/2}.

## References

1. D. Klindt, Y. LeCun, R. Balestriero. When does LeJEPA learn a world model? arXiv:2605.26379, 2026.
2. F. Arnez, A. Gomez-Villa. The SIGReg objective as variational free energy: a theoretical active-inference account of JEPA world models. arXiv:2607.13612, 2026.
3. R. Balestriero, Y. LeCun. LeJEPA: provable and scalable self-supervised learning without the heuristics. arXiv:2511.08544, 2025.
4. T. M. Cover, J. A. Thomas. Elements of Information Theory, 2nd edition. Wiley, 2006.
5. R. O'Donnell. Analysis of Boolean Functions. Cambridge University Press, 2014.
6. L. C. Evans, R. F. Gariepy. Measure Theory and Fine Properties of Functions. CRC Press, 1992.
7. L. Wiskott, T. J. Sejnowski. Slow feature analysis: unsupervised learning of invariances. Neural Computation 14(4), 2002.
8. V. Sobal, S. V. Jyothir, S. Jalagam, N. Carion, K. Cho, Y. LeCun. Joint embedding predictive architectures focus on slow features. arXiv:2211.10831, 2022.
9. H. Sprekeler, T. Zito, L. Wiskott. An extension of slow feature analysis for nonlinear blind source separation. Journal of Machine Learning Research 15, 2014.
10. R. Das, P. Chaudhari. LeJEPA features are not isotropic, and should not be. arXiv:2611.31216, 2026.
11. M. Pandya. Limits of SIGReg for label-free model selection. NeurIPS 2026.
12. Z. He, A. B. Owen. Extensible grids: uniform sampling on a space-filling curve. Journal of the Royal Statistical Society, Series B 78(4), 2016. arXiv:1406.4549.

## Use of AI

Claude Opus 5.5 (Anthropic) was used throughout this research: to explore approaches, to develop and check the proofs, to write the simulation scripts, and to draft the text.
