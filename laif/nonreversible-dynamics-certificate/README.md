# Certifying recovery of the latent state from encoded paths, without time reversibility

Written 27 Dec 2026.

A joint-embedding world model is trained on the encoded path h(z_0), h(z_1), ... only. In a normal world with linear dynamics one would like a penalty, computable from that path, that vanishes only if the encoder recovers the latent state up to a rotation. For time-reversible dynamics [1] gives one that needs two steps. The non-reversible case is left open there. This page treats it.

- Two-step and K-step consistency tests are not enough by themselves: for every K there are a scaled rotation A in the plane and a nonlinear encoder, exactly normal, that passes all K-step tests.
- All steps together are enough for exactly normal encoders if A is invertible and normal, and for almost every A.
- If A is invertible and the fastest decay rate is less than twice the slowest, a long enough time gap L solves the problem: with whitened embeddings of the same dimension as the state and a learned linear predictor over L steps, the only optima recover the state. No extra penalty is needed. For a given encoder, finitely many further tests give an explicit error bound, provided bounds for the decay rates are known and its correlation over L steps is not too small (Theorem 6).
- If two independent continuations of the same state can be simulated, one step is enough for exactly normal encoders and every invertible A.

**Setting.** z_{t+1} = Az_t + w_t with w_t ∼ N(0, I − AAᵀ) independent, z_t ∼ N(0, I_n) and ‖A‖ < 1. The encoder is a measurable map h: ℝⁿ → ℝᵐ, m ≤ n. It is *whitened* if E h = 0 and Cov h = I, and *exactly normal* if h(z) ∼ N(0, I_m). Write Tf(z) = E[f(z_1) | z_0 = z], C_k = E[h(z_k)h(z_0)ᵀ], A_h = C_1 and D(h) = E|Th − A_h h|². The C_k are averages along the encoded path. D(h) is not a function of them, except in the reversible case, where D(h) = tr C_2 − tr A_h² [1]. "Linear" below means h(z) = Pz almost surely with PPᵀ = I_m, for m = n a rotation or reflection.

## Results

**Theorem 1 (what D certifies).** Let A be invertible and h exactly normal. If D(h) = 0, then h is linear. For every singular A it fails.

**Corollary (injective encoders).** Let A be invertible and h exactly normal and injective outside a null set. If (h(z_0), h(z_1)) is jointly normal, then h is linear: h(z_0) and z_0 generate the same σ-algebra, so Th = E[h(z_1) | h(z_0)] = A_h h and D(h) = 0.

**Theorem 2 (error bound).** Let h be whitened and s = σ_min(A_h) > ‖A‖². Then some Q with QQᵀ = I_m has E|h(z) − Qz|² ≤ 2D(h)/(s − ‖A‖²)². Without a lower bound on s no such bound holds: for every invertible A there are exactly normal h with D(h) → 0 that stay far from every linear map.

**Theorem 3 (no fixed number of steps).** For every K ≥ 2 there are r in (0, 1), an angle θ and a nonlinear exactly normal h: ℝ² → ℝ² such that for A = r·Rot(θ) the matrix A_h is invertible and C_k = A_hᵏ for k = 1, ..., K.

This concerns tests of correlations. The encoders found here are bijections, so by the corollary two consecutive frames are not jointly normal, which a test of their joint law would detect. They also have a small |A_h|, and an additional term that rewards correlation between h(z_0) and h(z_1) excludes them (Theorem 5 with L = 1, as σ_min(A) = r > r²).

**Theorem 4 (all steps).** Let A be invertible, h exactly normal and tr C_k = tr A_hᵏ for all k ≥ 1. If A is normal, or if no product of eigenvalues of A equals a product of a different number of eigenvalues, then h is linear. The second condition holds for almost every A. In both cases it is therefore enough that the encoded path has the law of a first-order linear normal autoregression.

**Theorem 5 (a longer time gap).** Let m = n, L ≥ 1 and σ_min(A^L) > ‖A^L‖². Among all whitened h, the maximizers of |C_L(h)|_F², and also those of |det C_L(h)|, are exactly the maps h(z) = Qz with Q orthogonal. Since

    min over matrices P of E|h(z_L) − P h(z_0)|² = n − |C_L(h)|_F²,

these h are the only optima of whitened prediction with a learned linear predictor over L steps. The condition holds for all large L if and only if the largest |λ_i(A)| squared is below the smallest |λ_i(A)|.

This is the variational principle for Markov operators [3] combined with the spectrum of T. The reversible case with an identity predictor is in [1, Theorem 1], and the objective with a learned linear predictor is used there together with the two-step penalty [1, Corollary 13]. For independent Gaussian modes, which are reversible, the relation between the loss of whitened prediction and this principle is used in [4] to compute what a learner measures through a limited sensor.

**Theorem 6 (a certificate).** Let h be whitened, m ≤ n, L ≥ 1, C = C_L(h) invertible with eigenvalues μ_j, α ≥ ‖A^L‖² and 0 < l ≤ min_i |λ_i(A)|^L. Put H_j = tr C_{jL} − tr Cʲ and let F̄_j be the coefficients of F̄(x) = (1 + x/l)ⁿ Π_{j≤m}(1 + x/|μ_j|). If F̄(α) < 2, then some Q with QQᵀ = I_m has

    E|h(z) − Qz|² ≤ 2 Σ_{j=2}^{n+m} F̄_j |H_j| / (2 − F̄(α)).

The H_j are computable from the encoded frames at times 0, L, ..., (n + m)L. About the dynamics only n (or an upper bound for it) and the two bounds α and l are needed. At L = 1 the term H_2 = tr C_2 − tr A_h² is the reversible formula for D(h). Without reversibility it is not D(h), but for m = n it still vanishes for every linear h, which tr C_2 − |A_h|_F² does not. For m = n all H_j vanish for linear h, and under the condition of Theorem 5 on the eigenvalues F̄(α) < 2 holds for these h for all large L if α = ‖A^L‖² and l = min_i |λ_i(A)|^L. For m < n a linear h = Pz has H_j = 0 for all j if the row space of P is invariant under Aᵀ, but not in general. The bound is then valid but not zero.

**Proposition 7 (two continuations).** Let h be whitened, and let z_1 and z_1′ be independent given z_0. Then E⟨h(z_1), h(z_1′)⟩ − |A_h|_F² = D(h) for every A. By Theorem 1, for exactly normal h and invertible A this vanishes only if h is linear.

**Scope.** Population quantities, linear dynamics with normal noise, exact whitening or normality. Nothing here was tested in training. The number of terms in Theorem 6 grows with the dimension. Theorem 5 and Theorem 6 need the condition on the decay rates (F̄(α) < 2 implies α < l). For invertible A outside the two classes of Theorem 4 it is open whether all steps are enough for exactly normal encoders, and whether the full law of the encoded path is enough if the encoder is not injective. For singular A they are not: the encoder in the proof of Theorem 1 gives an encoded path of independent N(0, I_m) vectors. Contrastive training with several noisy views identifies nonlinear dynamics up to an affine map without a condition on reversibility [2]. It is a different objective.

**Relation to [1].** The question is stated there as open. For reversible dynamics with positive persistences and m = n, Theorem 1 and the identity D(h) = tr C_2 − tr A_h² are in [1, Theorem 11 and Lemma 9], and so is the fact that nonlinear polynomials of a normal vector are not normal [1, Lemma 10].

## Proofs

**Facts.** T maps the space 𝓗_k of Hermite polynomials of degree k to itself, with norm at most ‖A‖ᵏ. The eigenvalues of T on 𝓗_k are the products of k eigenvalues of A. T is compact on mean-zero L², injective if A is invertible, and normal if A is. A real polynomial p of degree at least 2 in z is not normal: on an open cone |p(z)| ≥ c|z|² for large |z|, so E exp(tp²) = ∞ for every t > 0. For vector functions write ⟨f, g⟩ = E[f gᵀ] and ‖f‖² = tr⟨f, f⟩. Then C_k = ⟨Tᵏh, h⟩. Split h = Bz + g with g of degrees at least 2, and G = ⟨g, g⟩. Whitening means BBᵀ + G = I.

### Theorem 1

Th = A_h h. If uᵀA_h = 0, then T(u·h) = 0, so u·h = 0 and u = 0 by whitening. So A_h is invertible. The degree-k part h_k satisfies Th_k = A_h h_k, hence ‖h_k‖ ≤ ‖A_h⁻¹‖‖A‖ᵏ‖h_k‖, and h_k = 0 for large k. Each coordinate of h is a normal polynomial, so it has degree 1.

*Singular A.* Take a unit vector u with uᵀA = 0. From the normal variable u·z build n + 1 independent N(0, 1) variables by a measurable bijection, and let h consist of m of them. As u·z_1 = u·w_0 is independent of z_0, Th = 0, A_h = 0 and D(h) = 0. If h were linear, its first coordinate would be a linear function of z that depends on u·z only, so it would be ±u·z. The other variables would then be functions of it and independent of it, which is impossible. ∎

### Theorem 2

The parts of degree at least 2 of Th − A_h h give √D ≥ ‖A_h g − Tg‖ ≥ (s − ‖A‖²)‖g‖. With the polar form B = (I − G)^{1/2}Q, E|h − Qz|² = 2 tr(I − (I − G)^{1/2}) ≤ 2 tr G = 2‖g‖².

*No bound from D alone.* Let the first m coordinates be used and h_N = Φ⁻¹(NΦ(z_i) mod 1) in coordinate i. This is exactly normal and tends weakly to 0. T is compact, so D(h_N) ≤ ‖Th_N‖² → 0, and E[h_N zᵀ] → 0, so h_N stays at squared distance tending to 2m from every linear map. ∎

### Theorem 3

Identify ℝ² with ℂ, let ζ be standard complex normal and ζ_1 = re^{iθ}ζ_0 + noise.

*Family.* Let q ≥ max(3, 2K + 1) and h(ζ) = ζU(q arg ζ) with U a function on the circle with values in the q-th roots of unity. The number w = q arg ζ mod 2π is not changed by h, so h is a piecewise rotation that preserves the law of ζ. It commutes with the rotation by 2π/q, so E[h(ζ_k)h(ζ_0)] = e^{4πi/q}E[h(ζ_k)h(ζ_0)] = 0. So C_k is the multiplication by c_k = E[h(ζ_k) conj h(ζ_0)], and C_k = A_hᵏ means c_k = c_1ᵏ.

*Choice of U.* Let ω_j = 2πj/q. For a ∈ ℂᴷ with Σ|a_k| < 1/2 let p_j(a) = (1/q)(1 + 2 Re Σ_{k≤K} a_k e^{−ikω_j}) > 0. As q ≥ 2K + 1, Σ_j p_j = 1 and Σ_j p_j e^{ikω_j} = a_k for k ≤ K. Take H large, η = 2π/H and θ = η/q. Cut [0, η) into consecutive intervals I_j of length p_jη, and put U = e^{inω_j} on I_j + nη for 0 ≤ n < H. Then |E[U(w + kη) conj U(w)] − a_k| ≤ 2K/H, since only the levels n ≥ H − k differ.

*Limit r → 1 for fixed H.* Tᵏ tends strongly to the rotation by kθ, and uniformly on the L²-compact set of these h, as U depends continuously on a. So e^{−ikθ}c_k → E[U(w + kη) conj U(w)] uniformly in a.

*Solution.* Fix a_1 = 1/8 and a_k = 8^{−k} + t_k with t ∈ ℂ^{K−1}, Σ|t_k| ≤ 1/8. The map Φ(t) = (e^{−ikθ}c_k − (e^{−iθ}c_1)ᵏ)_{2≤k≤K} satisfies |Φ(t) − t| ≤ ε uniformly, with ε as small as wanted for H large and then r near 1. So t ↦ t − Φ(t) maps a small closed ball into itself, and Brouwer's theorem gives a zero of Φ. There c_k = c_1ᵏ for all k ≤ K, and |c_1| is close to 1/8, so A_h is invertible. An orthogonal h has |c_1| = r, so h is not linear. ∎

*Example for K = 2, found numerically.* The first paragraph of the proof needs only q ≥ 3. Take q = 3, U = 1 if (3 arg ζ/2π mod 1) < 0.57403069 and e^{2πi/3} otherwise, r = 0.77730918, θ = 0.39455093. Then c_1 = 0.303498 + 0.030038i, and c_2 = c_1² up to the numerical precision.

### Theorem 4

For small s, Σ_k sᵏ tr C_k = Σ_d f_d(s) with f_d(s) = tr⟨(1 − sT)⁻¹h_d, h_d⟩, and by assumption this equals tr(1 − sA_h)⁻¹, which has finitely many poles. T is compact, so both sides are meromorphic in ℂ, and near each point only finitely many f_d are singular.

*Normal A.* The coefficient of the simple pole at 1/λ is −1/λ times ‖Π_λh‖², with Π_λ the orthogonal projection to the eigenspace of T. So there is no cancellation, and Π_λh = 0 outside a finite set of λ. T is compact, normal and injective, so h is a finite sum of eigenfunctions, a polynomial.

*No resonance between degrees.* The spectra of T on different 𝓗_d are disjoint, so poles of different f_d cannot cancel. So all but finitely many f_d have no pole. Such an f_d is a rational function without poles that tends to 0 at infinity, as T is invertible on 𝓗_d. So f_d = 0 and ‖h_d‖² = f_d(0) = 0, and h is a polynomial.

In both cases each coordinate of h is a normal polynomial, so it has degree 1. On each ray {tA : t > 0} a relation between products of different numbers of eigenvalues holds for at most one t, and there are countably many relations. So almost every A has none. ∎

*Why resonance matters.* Let A = [a b; 0 a²], β = b/(a − a²) > 0 and h = u_1z_1 + u_2z_2 + e(z_1² − 1)/√2 with u_1(u_1 + βu_2) = 1 and u_2(βu_1 − u_2) = e². Let ‖A‖ < 1. Real solutions exist if 0 < e² ≤ (√(1 + β²) − 1)/(√(1 + β²) + 1). Then Var h = 1 and C_k = aᵏ for all k, although h is not linear: the linear part contributes aᵏ − e²a^{2k} and the quadratic part e²a^{2k}. This h is whitened but not normal, so it does not contradict Theorem 4 for normal h, and it shows that poles of different degrees can cancel for such A.

### Theorem 5

Let J: ℝⁿ → L² be u ↦ u·h, an isometry by whitening, and S = T^L. Up to transposition C_L = J*SJ. So |C_L|_F² ≤ tr(J*S*SJ), and det(C_L)² ≤ det(J*S*SJ). By the principles of Ky Fan both are at most the sum, respectively the product, of the n largest eigenvalues of S*S. On degree k ≥ 2, ‖S‖² ≤ ‖A^L‖^{2k} ≤ ‖A^L‖⁴ < σ_min(A^L)², so these n eigenvalues are the squared singular values of A^L, on degree 1, with a gap after them. For the determinant, each ordered eigenvalue of J*S*SJ is at most the corresponding one of S*S, and these are positive, so equality of the products forces equality of each and hence of the traces. Equality forces the range of J to be the space of linear functions, so h = Qz. Conversely C_L(Qz) = QA^LQᵀ attains both bounds. The last claim follows from Gelfand's formula, as σ_min(A^L)^{1/L} → min|λ_i| and ‖A^L‖^{1/L} → max|λ_i|. If max|λ_i|² ≥ min|λ_i|, then σ_min(A^L) ≤ min|λ_i|^L ≤ max|λ_i|^{2L} ≤ ‖A^L‖² for every L. ∎

### Theorem 6

Let M = A^L and F(x) = Π_i(1 − x/λ_i^L)·Π_j(1 − x/μ_j) = ΣF_jxʲ. Then H_0 = H_1 = 0 and C_{jL} = BMʲBᵀ + ⟨T^{jL}g, g⟩. By Cayley and Hamilton F(M) = 0 and F(C) = 0, so

    Σ_j F_jH_j = tr⟨F(T^L)g, g⟩.

F_0 = 1 and |F_j| ≤ F̄_j. On degrees at least 2, ‖T^L‖ ≤ ‖M‖² ≤ α, so ‖F(T^L) − 1‖ ≤ F̄(α) − 1, and the real part of the right side is at least (2 − F̄(α))‖g‖². Then use E|h − Qz|² ≤ 2‖g‖² from the proof of Theorem 2. ∎

### Proposition 7

E⟨h(z_1), h(z_1′)⟩ = ‖Th‖², and D(h) = ‖Th‖² − |A_h|_F² since E[h hᵀ] = I. ∎

## Reproduce

`python sim/counterexample.py` computes c_1 and c_2 of the example for K = 2 by a series and by simulation. `python sim/bounds.py` tests the inequalities of Theorems 2, 5 and 6 on random whitened quadratic encoders. They need numpy and scipy and about a minute.

## References

1. M. Marchesi. When does LeJEPA lose fast variables? Temporal alignment in multi-timescale and non-Gaussian worlds. Zenodo, 2026, doi:10.5281/zenodo.25311262.
2. P. Muratore, M. W. Mathis. Extracting governing equations from latent dynamics via multi-view contrastive learning. arXiv:2606.13260.
3. H. Wu, F. Noé. Variational approach for learning Markov processes from time series data. Journal of Nonlinear Science 30, 2020. arXiv:1707.04659.
4. Y. Duan. How they see: what a latent-prediction learner chooses to measure. Zenodo, 2026, doi:10.5281/zenodo.25366239.
