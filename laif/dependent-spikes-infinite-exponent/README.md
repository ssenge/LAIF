# Two dependent hidden directions with zero correlations: when can the second one be found?

Written 27 Dec 2026.

In the model of [1], data in dimension d carry two hidden directions. The first, u, is visible to principal component analysis. The second, v, is whitened away, so the covariance does not show it. The two latent variables λ (along u) and ν (along v) may depend on each other. If some moment E[λᵏν] with a finite k is nonzero, a nonlinear autoencoder recovers v from a number of samples proportional to d [1, Result 3.2]. The smallest such k is the correlation exponent k⋆. The case of dependent latents with k⋆ = ∞ is left open in [1, Section 3], with the example ν = |λ|ξ, λ ∼ N(0, 1), ξ a fair sign, in [1, Appendix C.2].

The results below settle when v can be found from n = αd samples at all, and give a polynomial-time method that covers the example.

- A nonconstant conditional mean or conditional variance of ν given λ is enough for a polynomial-time estimator.
- Without a limit on computing time, v can be found in every case except one: λ and ν independent with ν Gaussian.
- In between, when the dependence shows only in higher conditional moments, low-degree polynomial tests fail in an idealized version of the model.

**Setting.** The model of [1, eq. (1) and (2)]: x = λu/√d + S(νv/√d + z) with u, v, z ∼ N(0, I_d) independent, and S the whitening matrix for the direction v, given below. The latents (λ, ν) are independent of (u, v, z), have mean zero and finite second moments, E[λ²] > 0 and E[λν] = 0. No further moments are assumed in Theorems 1 and 2. The overlap of a unit vector w with v is |⟨w, v/|v|⟩|, about 1/√d for a random w. The limit is d → ∞ at fixed α = n/d.

## Results

**Theorem 1 (a polynomial-time estimator).** Suppose E[ν² | λ] or E[ν | λ] is not almost surely constant. For every ε > 0 there is a finite α_0, depending on the law of (λ, ν) and ε, such that for every fixed α ≥ α_0 the estimator below, which does not use the law, has overlap at least 1 − ε with v, and at least 1 − ε with u, with probability tending to 1.

The estimator finds u by principal component analysis on one half of the data. On the other half it forms covariance matrices and means weighted by cos(ty) and sin(ty), where y is the coordinate along the estimated u, and returns the direction with the strongest signal. The theorem covers the example ν = |λ|ξ, and every law with 2 ≤ k⋆ < ∞.

**Theorem 2 (no limit on computing time).** (i) If λ and ν are independent and ν ∼ N(0, β), then for every α no estimator has overlap bounded away from 0 with probability bounded away from 0, even if it knows u. (ii) In every other case there are a finite α_0 and an estimator, by exhaustive search, such that for every α ≥ α_0 its overlap is at least some c(α) > 0 with probability tending to 1.

**Theorem 3 (low-degree tests, idealized model).** Let u be known, the spikes orthonormal and the whitening exact. Assume E[ν | λ] = 0 and that ν is sub-Gaussian. Let T(y) = E[ν² − β | y]/(1 + β) with β = E[ν²], y = λ + g and g ∼ N(0, 1), and let Adv_D be the advantage of polynomials of degree at most D for telling the data from data without the direction v (defined in the proof).

(a) If E[ν² | λ] is constant, Adv_D → 1 for every α and D = o(d^{1/3}): such tests do no better than guessing.

(b) If αE[T²] < 1, then limsup Adv_D² ≤ 1/(1 − αE[T²]) for D = o(d^{1/3}): the advantage stays bounded.

(c) If αE[T²] ≥ 1, then Adv_D → ∞ for D → ∞ slowly enough.

E[T²] > 0 exactly if E[ν² | λ] is not constant. For the example, E[T²] = 1/8, so the change is at α = 8.

**Proposition 4.** In the idealized model, a polynomial-time estimator with overlap at least c_0 > 0 with probability tending to 1 gives a polynomial-time test whose two error probabilities tend to 0, except when λ and ν are independent and ν is Gaussian.

**Example (a gap between the two criteria).** Let λ ∼ N(0, 1), let K be independent of λ with P(K = 2) = 1/5 and P(K = −1/2) = 4/5, and ν = sgn(λ)K. Then k⋆ = ∞ and E[ν² | λ] = 1, but E[ν³ | λ] = (3/2) sgn(λ). By Theorem 2, v can be found from a number of samples proportional to d. By Theorem 3(a), low-degree tests do not see it in the idealized model. That no polynomial-time method does is then what the usual low-degree heuristic suggests. It is not proved here.

**Remark.** k⋆ = ∞ does not imply E[ν | λ] = 0. It does if the law of λ is determined by its moments. A log-normal example where it fails is given at the end of the proofs, and Theorem 1 covers it.

**Simulation.** Model with ν = |λ|ξ, d = 300. The control uses independent latents with the same standard normal law of ν. A random direction has mean overlap 0.046. Entries are means, with the standard error in brackets.

| α | runs | Theorem 1, dependent | Theorem 1, control | direct weighting, dependent | direct weighting, control |
|---|---|---|---|---|---|
| 20 | 16 / 8 | 0.059 (0.012) | 0.048 (0.009) | 0.455 (0.066) | 0.049 |
| 60 | 24 / 8 | 0.384 (0.071) | 0.040 (0.008) | 0.862 (0.006) | 0.042 |
| 120 | 16 / 0 | 0.874 (0.003) | 0.039 (0.009) | | |
| 240 | 16 / 8 | 0.935 (0.002) | 0.042 (0.007) | 0.963 (0.001) | 0.047 |

The estimator of Theorem 1 works for every law it covers but is not efficient. At α = 60 it succeeds in about half of the runs at this d (overlap above 0.2 in 13 of 24). For this example, the direct weighting with (y² − mean)/(1 + y²), without splitting the data, needs far fewer samples. It is not covered by the proof. The first count of runs is for Theorem 1, the second for the direct weighting.

**Scope.** α_0 is not explicit, and a sharp threshold is not claimed. Theorem 3 and Proposition 4 are about the idealized model, and their transfer to the exact one is not proved. The exhaustive search of Theorem 2 was not simulated.

## Proofs

### Setting and frame

β = E ν^2, τ = E λ^2, s = √(1+β). u, v ∼ N(0,I_d) independent, a = u/√d, b = v/√d, z ∼ N(0,I_d).
x = λ a + S(ν b + z), S = I - (1-1/s) b bᵀ. This is the S of [1, eq. (2)], since β/(1+β+s) = (s-1)/s.
(λ,ν) is independent of (u,v,z). **Assumptions (A):** E λ = E ν = E[λ ν] = 0, 0 < τ < ∞, β < ∞. No other moments are needed in
Thms 1 and 2. "Overlap" is |⟨w, v/|v|⟩| for unit w. α is fixed, n = α d (rounded to an even integer), d → ∞, m = n/2, α' = α/2 ≥ 1.
C is a constant depending only on the law of (λ,ν); it may change from line to line. o_P(1) is as d → ∞ at fixed α.

**Frame.** e1 = a/|a|, e2 = normalized component of b orthogonal to e1. |a|, |b| → 1 and ⟨a,b⟩ → 0 in probability, so |e2 - v/|v|| → 0 in
probability, and it is enough to recover e2. Put g = z·e1, ζ = z·e2, q = (ν+ζ)/s and the ideal sample
    x0 = λ e1 + q e2 + (I - e2 e2ᵀ) z = λ e1 + (ν/s) e2 + S0 z,  S0 = I - (1-1/s) e2 e2ᵀ.
Then x - x0 = λ(a-e1) + ν(Sb - e2/s) + (S-S0)z. Since Sb = b(1-(1-1/s)|b|^2) → b/s, there is ρ_d = ρ_d(u,v) → 0 in probability with
    (1.1) |(x-x0)·w| ≤ ρ_d(|λ|+|ν|) + |G_w|, G_w centred Gaussian of variance ≤ ρ_d^2, for every unit w.
Good event Ω_d: |a|^2, |b|^2 ≤ 2. Its probability tends to 1; on it |S|_op ≤ 1, because the eigenvalue 1-(1-1/s)|b|^2 lies in [-1,1].

### Two lemmas

**Lemma 1 (concentration).** Fix u, v in Ω_d and a unit vector U; x_1..x_m i.i.d. as x given u, v; f: R → [-1,1] measurable; f_i = f(x_i·U). Then with
probability → 1, uniformly in (u,v,U,f):
 (a) |(1/m) Σ f_i x_i x_iᵀ - E f x xᵀ|_op ≤ C α^{-1/2}; (b) |(1/m) Σ f_i x_i - E f x| ≤ C α^{-1/2}; (c) |(1/m) Σ f_i - E f| ≤ α^{-1/2}.

Proof. (c) is Chebyshev. For (a) write x = λ a + ν b' + Sz, b' = Sb, |a|,|b'| ≤ 2, and expand.
*Term f Sz zᵀ S.* For fixed unit w, f (w·Sz)^2 is a product of a [-1,1]-valued variable and the square of a centred Gaussian of variance ≤ 1, so its
centred ψ_1 norm is ≤ K absolute (no independence between f and z is needed). Bernstein: P(|avg - mean| > K t) ≤ 2 exp(-c m min(t,t^2)).
With t = C0 α'^{-1/2}, C0 ≥ 1: m t^2 = C0^2 d if t ≤ 1, and m t = C0 √(α') d ≥ C0 d if t > 1. A 1/4-net of the sphere has ≤ 9^d points and
loses a factor 2 for symmetric matrices. For C0 large the failure probability is ≤ 2e^{-d}.
*Terms f λ a (Sz)ᵀ and f ν b'(Sz)ᵀ.* Let ξ_i = f_i λ_i S z_i - mean, V = (1/m) Σ ξ_i. For unit w, E (f λ w·Sz)^2 ≤ E λ^2 (w·Sz)^2 ≤ τ,
so |Cov ξ|_op ≤ τ and |E f λ Sz|^2 ≤ τ. Split |V|^2 = m^{-2} Σ |ξ_i|^2 + m^{-2} Σ_{i ≠ j} ⟨ξ_i,ξ_j⟩.
Diagonal part: ≤ (d/m) * (1/m) Σ (2 λ_i^2 |z_i|^2/d + 2 τ/d). The variables λ^2|z|^2/d are uniformly integrable in d (product of independent
factors, the second bounded in L^2), so by the weak law for uniformly integrable row-i.i.d. arrays the average is ≤ 2 τ + o_P(1); the part is ≤ (2 τ+o_P(1))/α'.
Off-diagonal part: mean 0, variance (2/m^4) m(m-1) tr(Cov(ξ)^2) ≤ 2 d τ^2/m^2 → 0. So |V| ≤ C α^{-1/2} with probability → 1. Same for ν.
*Terms with f λ^2, f ν^2, f λ ν.* Matrix norms ≤ 4. The scalar averages converge to their means in probability uniformly in (u,v,U,f): truncate the
integrable envelope λ^2+ν^2 at level B, use Chebyshev on the bounded part and Markov on the rest, let d → ∞, then B → ∞.
(b): the f Sz part is V with λ replaced by 1; the scalar averages of f λ and f ν converge in the same way. ∎

**Lemma 2 (Fourier).** Let h be an integrable function of λ, not a.s. zero, g ∼ N(0,1) independent. Then t → H(t) = E[h(λ)e^{it(λ+g)}] is continuous
and not identically 0.
Proof. H(t) = e^{-t^2/2} ∫ e^{itl} h(l) dP(l). If H = 0, the finite signed measure h dP has zero Fourier transform, hence is 0, so h = 0 a.s. ∎

### Theorem 1

**Estimator (uses only x_1..x_n, d and α, not the law).** N = ceil(α^{1/8}).
1. U = unit top eigenvector of (1/m) Σ_{first half} x xᵀ. P = I - U Uᵀ.
2. On the second half put y = x·U. For t in {i/N : 1 ≤ i ≤ N^2} and f in {cos(t .), sin(t .)}: fbar = mean of f(y),
   A_f = (1/m) Σ (f(y)-fbar) P x xᵀ P,   B_f = (1/m) Σ (f(y)-fbar) P x.
3. Take the object of largest norm among all A_f (operator norm) and B_f (Euclidean). Output w = its eigenvector for the eigenvalue of largest modulus,
   or w = B_f/|B_f|. (Ties are resolved by index; a zero object cannot win when the signal below is positive.)
Cost: at most 2N^2+1 eigenproblems of size d.

Proof of Theorem 1. *Step 1: U.* By (1.1) and Cauchy-Schwarz, |E[x xᵀ|u,v] - E x0 x0ᵀ|_op ≤ C(ρ_d+ρ_d^2). Since E λ ν = 0 and E q^2 = 1, E x0 x0ᵀ = I + τ e1 e1ᵀ.
Lemma 1(a) with f = 1: the empirical matrix is within θ = C α^{-1/2} + o_P(1) of I + τ e1 e1ᵀ. Davis-Kahan (gap τ) gives a sign σ with
|U - σ e1| ≤ ε_1, where ε_1 ≤ C α^{-1/2} + o_P(1).
*Step 2: population.* Condition on the first half and (u,v); U is then fixed and the second half is i.i.d. Let f be one of the test functions; it is N-Lipschitz and |f| ≤ 1.
M = E f(x·U) x xᵀ, M0 = E f(σ x0·e1) x0 x0ᵀ. For unit w, by (1.1), |E f(x·U)((x·w)^2 - (x0·w)^2)| ≤ C ρ_d (ρ_d ≤ 1). Next,
R = x·U - σ x0·e1 = (x-x0)·U + x0·(U - σ e1), so |R| ≤ r Ξ, r = C(ρ_d+ε_1), Ξ = |λ|+|ν|+|G1|+|G2|, with G1, G2 Gaussian of variance ≤ 1
independent of (λ,ν); and (x0·w)^2 ≤ 3(λ^2+ν^2+G3^2) with G3 of the same kind (jointly Gaussian with G1, G2). Hence
|E (f(x·U)-f(σ x0·e1))(x0·w)^2| ≤ 3 E[min(2, N r Ξ)(λ^2+ν^2+G3^2)] ≤ ω(N r), where, taking the conditional mean over the Gaussians,
ω(k) = 3 E[min(2, k(|λ|+|ν|+2))(λ^2+ν^2)] + C k. ω depends only on the law and ω(k) → 0 as k → 0 by dominated convergence.
The same estimate holds for E f x (first moments).
*Step 3: M0 on e1-perp.* σ x0·e1 = σ(λ+g). For unit w orthogonal to e1 with c = w·e2, x0·w = c q + G', G' ∼ N(0,1-c^2) independent of
(λ,g,q). With E[f ν ζ] = 0 and ζ independent of (λ,g,ν): wᵀ M0 w = c^2 E[f (ν^2+1)]/(1+β) + (1-c^2) E f. So on e1-perp
    M0 = (E f) I + δ_f e2 e2ᵀ,  δ_f = E[f(σ(λ+g)) (ν^2 - β)]/(1+β),
and the e1-perp part of E f x0 is μ_f e2 with μ_f = E[f(σ(λ+g)) ν]/s.
*Step 4: together.* |P - (I - e1e1ᵀ)| ≤ 2 ε_1, all matrices in play are bounded by C, and P Σ2 P (Σ2 = second-half covariance, which is what fbar multiplies)
is within C(α^{-1/2}+ε_1)+o_P(1) of I - e1e1ᵀ. Apply Lemma 1 to the finitely many f (their number does not depend on d). With probability → 1, for all f at once
    |A_f - δ_f e2e2ᵀ|_op ≤ η, |B_f - μ_f e2| ≤ η, η = C(α^{-1/2}+ε_1) + ω(C N(ε_1+ρ_d)) + o_P(1).
As N α^{-1/2} → 0, η ≤ η(α) + o_P(1) with η(α) → 0 as α → ∞.
*Step 5: signal.* If E[ν^2|λ] is nonconstant, use h = E[ν^2|λ]-β in Lemma 2; if E[ν|λ] is, use h = E[ν|λ]. H is nonzero at some t0, so |H| ≥ c0 > 0
on an open interval, which can be taken in t > 0 since |H(-t)| = |H(t)|. For α large the grid {i/N, i ≤ N^2} meets it, and cos or sin gives
|δ_f| or |μ_f| ≥ Δ_0 > 0 (Δ_0 depends on the law only; the sign σ changes only the sign of the sin values).
*Step 6: selection.* The winner has norm ≥ Δ_0 - η. If it is A = δ e2e2ᵀ + E with |E| ≤ η and A w = κ w, |κ| ≥ Δ_0-η, then
w - (δ ⟨e2,w⟩/κ) e2 = E w/κ, so w is within η/(Δ_0-η) of span(e2) and ⟨w,e2⟩^2 ≥ 1 - (η/(Δ_0-η))^2. The same bound holds for B.
Let α be large. ∎

### Theorem 2

Proof of (i). Let V = v/|v|, r = |b|^2. V is uniform on the sphere and independent of (u,r). Given (u,v,λ), x ∼ N(λ a, I + δ V Vᵀ),
1+δ = (1-(1-1/s)r)^2(1+β r), a smooth function of r which is 1 at r = 1. Condition on (u,r) with |r-1| ≤ d^{-1/4} (probability → 1). Then |δ| ≤ C d^{-1/4} ≤ 1/2 for
d large. By convexity of KL over the common law of λ, KL(x|V || x with δ=0) ≤ (δ-log(1+δ))/2 ≤ δ^2. Hence I(V; data|u,r) ≤ n δ^2 ≤ C α d^{1/2}.
If V is replaced by an independent copy, P(overlap ≥ c) ≤ 2e^{-c^2 d/2 + c^2} =: p0 (cap bound). Data processing: with p the true conditional probability,
p log(1/p0) - log 2 ≤ KL(Ber(p)||Ber(p0)) ≤ I, so p ≤ (C α d^{1/2} + log 2)/(c^2 d/2 - c^2 - log 2) → 0. ∎

Proof of (ii). Take U, m, N as in Theorem 1. For t, r in {i/N: |i| ≤ N^2} and unit w orthogonal to U put
    Ghat_{t,r}(w) = |(1/m) Σ e^{it y}(e^{i r x·w} - e^{-r^2/2})|,  y = x·U (second half),
and output a w from a fixed countable dense subset of that sphere (chosen measurably from U) whose value max_{t,r} Ghat is within α^{-1/2} of the supremum.
*Uniform deviation.* Condition on the first half and (u,v). For fixed (t,r), let D = sup_w |(1/m) Σ [e^{i(ty+r x·w)} - E e^{i(ty+r x·w)}]|. Treat real and imaginary parts
separately and subtract the value at x·w = 0 (its deviation is O(m^{-1/2}) in mean). Symmetrization and the Ledoux-Talagrand contraction principle, for the |r|-Lipschitz functions
p → cos(ty_i+rp)-cos(ty_i) which vanish at 0, give E D ≤ C|r| E|(1/m) Σ ε_i x_i| + C m^{-1/2} ≤ C N (E|x|^2/m)^{1/2} + C m^{-1/2} ≤ C N α^{-1/2} on Ω_d for d large.
McDiarmid (bounded differences C/m) gives D ≤ E D + o_P(1).
*Population.* Replace x·U by σ(λ+g) and x·w by c q + (1-c^2)^{1/2} G, where c = w·e2 and G ∼ N(0,1) is independent of (λ,g,ν,ζ). By (1.1), |U-σ e1| ≤ ε_1 and
|w·e1| = |w·(σ e1 - U)| ≤ ε_1, the L^1 cost is ≤ C N(ρ_d+ε_1). Using e^{-r^2/2} = e^{-r^2(1-c^2)/2 - r^2c^2/(2s^2) - r^2c^2 β/(2s^2)}, the resulting value is
    G0_{t,r}(c) = e^{-t^2/2 - r^2(1-c^2)/2 - r^2c^2/(2s^2)} |E e^{it σ λ}(e^{i r c ν/s} - e^{-r^2c^2 β/(2s^2)})|.
It is 0 at c = 0 and L_N-Lipschitz in c with L_N ≤ C(1+N). At c = 1 it is nonzero for some (t,r): otherwise (λ,ν) and λ x N(0,β) (independent) have the same
characteristic function. By continuity it is ≥ Δ_0 on an open set of (t,r), which the grid meets for α large.
*Conclusion.* The total error is η ≤ C N α^{-1/2} + o_P(1). Some admissible w has |w·e2| ≥ 1 - C ε_1 (project e2 off U), and there max G0 ≥ Δ_0 - C N ε_1. So the output satisfies
max_{t,r} G0(|w·e2|, up to conjugation) ≥ Δ_0 - C(1+N) α^{-1/2} - o_P(1) ≥ Δ_0/2 for α large, hence |w·e2| ≥ Δ_0/(2 L_N) > 0. ∎
(Negative c: G0_{t,r}(-c) = G0_{t,-r}(c), and the grid is symmetric.)

### Theorem 3

**Idealized model.** e1 is known, V uniform on the unit sphere of e1-perp = R^p, p = d-1, whitening exact. A sample is (y,X): y = λ+g, X = qV + (Gaussian on V-perp),
q = (ν+ζ)/s. *Null:* same law of y, X ∼ N(0,I_p) independent of y. It differs from the exact model in three ways: u is revealed, the spikes are orthonormal, and the whitening is exact, while Gaussian norms make it inexact by O(d^{-1/2}).
**Assumptions (B).** (A); E[ν|λ] = 0; E e^{θ|ν|} ≤ 2e^{K θ^2} for θ ≥ 0. T(y) = E[ν^2-β|y]/(1+β).
Adv_D = sup E_1 F / (E_0 F^2)^{1/2} over F ≠ 0 that are polynomials of total degree ≤ D in (X_1..X_n), with coefficients any functions of (y_1..y_n), F in L^2(null).

Proof of Theorem 3. h_k = normalized Hermite polynomials, c_k(y) = E[h_k(q)|y], C_k = E c_k(y)^2. The products prod_i H_{a_i}(X_i) (H_a normalized multivariate Hermite, a_i multi-indices) are orthonormal under
the null given y, and for one sample E_1[H_a(X)|y,V] = (|a|!/a!)^{1/2} V^a c_{|a|}(y). The y-law is the same in both models. So Adv_D^2 is the squared L^2 norm of the
projected likelihood functional, and with ρ = ⟨V,V'⟩, V' an independent copy of V, summing over a_i of fixed degree k_i (multinomial theorem) gives
    Adv_D^2 = Σ_{k_1+..+k_n ≤ D} prod_i C_{k_i} E ρ^{k_1+..+k_n}.   (C_0 = 1)
*C_k.* The average over ζ of h_k(q) is √(k!) [t^k] exp(t ν/s - β t^2/(2s^2)); β/(2s^2) < 1/2 and s ≥ 1, so its modulus is ≤ √(k!)[t^k]exp(t|ν|+t^2/2) ≤ √(k!) k^{-k/2} e^{|ν|√k + k/2}
≤ e^{|ν| √k + k/2} (coefficient bound at t = √k). By Jensen C_k ≤ e^k E e^{2|ν| √k} ≤ 2e^{(1+4K)k} ≤ L^k, L = 2e^{1+4K}. This also shows c_k(y) is in L^2.
C_1 = 0, and C_2 = E T^2/2 since E[h_2(q)|y] = T(y)/√2. Under the matching condition in (a), C_1 = .. = C_{k0-1} = 0, since y depends on (λ,g) only and E[h_j(q)|λ] = E h_j(N(0,1)) = 0.
*Moments.* E ρ^j = 0 for odd j; E ρ^{2i} = prod_{0≤a<i} (2a+1)/(p+2a). So for 2l+j ≤ D, j even: E ρ^{2l+j} ≤ E ρ^{2l} (D/p)^{j/2}.
*Coefficients.* For j ≥ 1 the coefficient of ρ^j in (1+Σ_{k≥k0} L^k ρ^k)^n is ≤ Σ_{1≤l≤j/k0} C(n,l) 2^j L^j ≤ j (2L)^j n^{j/k0}.
(a) Adv_D^2 - 1 ≤ Σ_{j=k0}^{D} j [2L n^{1/k0}(D/p)^{1/2}]^j → 0. With k0 = 3, n = α d this needs D = o(d^{1/3}).
(b) All coefficients are nonnegative, so 1+C_2ρ^2+Σ_{k≥3}C_k ρ^k is dominated coefficientwise by (1+C_2ρ^2)(1+Σ_{k≥3}C_k ρ^k). Hence
Adv_D^2 ≤ [Σ_l C(n,l) C_2^l E ρ^{2l}] (1 + Σ_{j≥3} j[2L n^{1/3}(D/p)^{1/2}]^j), the last factor is 1+o(1), and C(n,l) C_2^l E ρ^{2l} ≤ (n^l/l!)(E T^2/2)^l (2l-1)!! p^{-l} ≤ (n E T^2/p)^l. ∎

**(c)** All terms of the sum for Adv_D^2 are nonnegative, so Adv_D^2 ≥ Σ_{l≤D/2} C(n,l) C_2^l E ρ^{2l}. For fixed l the term tends to binom(2l,l) 4^{-l} (α E T^2)^l, which is of order l^{-1/2} (α E T^2)^l. For α E T^2 ≥ 1 the sum over l diverges, so Adv_D → ∞ when D → ∞ slowly. ∎

### Proposition 4

Proof. On m fresh samples compute J = max over (t,r) in a finite set Q of |(1/m) Σ e^{ity}(e^{irX·w} - e^{-r^2/2})|. Given w this converges in probability, uniformly in w (variance ≤ 4/m), to 0 under the null and to
max_Q G0_{t,r}(⟨w,V⟩) (from the proof of Theorem 2, σ = 1) under the planted law. For each c in [-1,1], c ≠ 0, some (t,r) has G0_{t,r}(c) > 0 by uniqueness of characteristic functions. By continuity and
compactness of {c0 ≤ |c| ≤ 1} a finite Q has max_Q G0 ≥ κ > 0 there. Reject if J > κ/2. ∎

### Remark on infinite correlation exponent

If the law of λ is moment-determinate, k⋆ = ∞ and β < ∞, then E[ν|λ] is in L^2(P_λ) and orthogonal to all polynomials, which are dense there (M. Riesz), so E[ν|λ] = 0.
Without determinacy: G ∼ N(0,1), ε a fair sign, λ = ε e^{2G}, ν = sin(pi G) (= sin((pi/2) log|λ|)). For every k ≥ 0, by the Gaussian shift, E|λ|^k ν = e^{2k^2} E sin(pi(G+2k)) = e^{2k^2} E sin(pi G) = 0.
So k⋆ = ∞, yet ν is a function of λ, and Theorem 1 recovers v already from the first-order statistic B_f.


## Reproduce

`python sim/estimators.py 20 60 240` runs both estimators on the example, the controls and the two other laws of this page, with 8 seeds each. `python sim/theorem1.py 60 300 100 24` runs a second implementation of the estimator of Theorem 1 (arguments: α, d, first seed, number of seeds), which gives the columns for Theorem 1. `python sim/constants.py` computes E[T²] and the constants of the example by quadrature. Use one core and numpy; α = 240 needs several minutes.

## References

1. V. Conde Mendes et al. A solvable high-dimensional model where nonlinear autoencoders learn structure invisible to PCA while test loss misaligns with generalization. ICML 2026, PMLR 306, arXiv:2602.10680.
2. L. Bardone, S. Goldt. Sliding down the stairs: how correlated latent variables accelerate learning with neural networks. ICML 2024, PMLR 235, arXiv:2404.08602. The earlier model with two such directions, where correlated latents speed up online gradient descent.
3. L. Bardone, C. Merger, S. Goldt. A theory of learning data statistics in diffusion models, from easy to hard. arXiv:2603.12901. Online gradient descent for a denoiser on the same earlier model, with independent or positively correlated latents.
