# Must latent variables be Gaussian for alignment to recover them?

Written 27 Dec 2026.

Self-supervised training by alignment looks for an encoder that changes little between two related views, under a constraint that prevents collapse. For worlds with stationary transitions and additive noise, [1] shows that this recovers Gaussian latent variables up to a rotation if they follow linear dynamics with one common correlation ρ in (0, 1), and states the converse: if every optimal whitened encoder is linear, the latent variables are Gaussian (Theorem 2 there). Here and below this means that optimal encoders exist and are all linear. The converse is stated for independent coordinates, and dependent ones are left open. This page treats the converse, with and without independence.

- **Linear dynamics: yes.** The latent variables must be Gaussian, dependent or not, if the noise covariance is nonsingular and the dynamics matrix is invertible. Finite variance is enough (Theorem 3).
- **Diffusions with constant nonsingular noise, for the small-step form of the loss: yes**, for every locally bounded drift, reversible or not, dependent or not (Theorem 5). The proof in [1] treats independent coordinates in this setting.
- **Discrete time with nonlinear dynamics: not always.** For many noise laws there is a world with a positive non-Gaussian density in which the optimal whitened encoders are exactly the linear ones (Theorem 1). Independent copies of the one-dimensional worlds satisfy the assumptions stated in [1]. This suggests a possible gap in Theorem 2 of [1] when it is read for discrete time steps. An additional assumption, such as linear dynamics, reversibility or the small-step limit of a diffusion, closes it when z has full support.
- In the worlds of Theorem 1 whitening recovers the latent variables up to an invertible linear map. A Gaussian constraint on the embedding rules out such linear recovery, because no invertible linear image of z is Gaussian.

**Setting.** (z, z′) has equal marginals on ℝᴺ with finite variance, and z′ = m(z) + η with η independent of z and E η = 0. The mean of z is 0 and its covariance is nonsingular. An encoder h: ℝᴺ → ℝᴺ is *whitened* if E h = 0 and Cov h = I. The loss is E|h(z′) − h(z)|². "Linear" means h(z) = Pz for a matrix P. Write Tf(z) = E[f(z′) | z], T*f(y) = E[f(z) | z′ = y] and S = (T + T*)/2, a self-adjoint contraction on the space L²₀ of centred square-integrable functions of z. V is the space of the functions v·z, and V^⊥ its complement in L²₀. For whitened h the loss is 2N − 2 Σ_i ⟨h_i, Sh_i⟩.

## Results

**Lemma (criterion).** The optimal whitened encoders exist and are all linear if and only if
(i) m(z) + E[z | z′ = z] = 2Bz for some matrix B, that is, S maps V into V, and
(ii) the smallest eigenvalue β of S on V satisfies β > ⟨f, Sf⟩/|f|² for every nonzero f in V^⊥.
If one linear encoder is optimal, then (i) holds and all whitened linear encoders are optimal.

Forward prediction and backward regression thus need a linear *average*. Each of them may be nonlinear.

**Theorem 1 (non-Gaussian worlds).** Let q be a positive probability density on ℝᴺ with mean 0, covariance I and E_q e^{κ|x|} < ∞ for some κ > 0, whose score s = ∇log q is bounded and Lipschitz. If N ≥ 2, let q be radial. For all small ρ > 0 there is a map m(y) = ρ(2y + s(y)) + O(ρ²) such that z′ = m(z) + η with η ∼ q has a stationary law with a positive density p, and
- the optimal whitened encoders are exactly the whitened linear maps, and
- z is not Gaussian.

The same holds for any number of independent copies of a one-dimensional world of this kind.

Examples: q(x) = ½ sech(πx/2) on ℝ, and q(x) proportional to exp(−c√(1 + |x|²)) on ℝᴺ, with c > 0 chosen so that the covariance is I. In the second case with N ≥ 2, z is radial and not Gaussian, so its coordinates are dependent in every basis. "Small" is not quantified in the proof. In the computations the statement holds for sech for ρ up to 0.7, the largest value tried.

**Proposition 2 (closed form).** Let q = (√73 − 3)/16, let η be −2, 0, 2 with probabilities q, 1 − 2q, q, and m(z) = sgn z. The stationary law on −3, −1, 1, 3 has the weights q/2, (1 − q)/2, (1 − q)/2, q/2. The optimal whitened encoders are exactly the whitened linear ones, for one copy and for any number of independent copies.

**Theorem 3 (linear dynamics).** Let z′ = Mz + η, where M is invertible and Cov η is nonsingular. If one linear encoder is optimal among the whitened encoders, then z and η are Gaussian. The coordinates of z may be dependent.

For N = 1 this is close to the known fact that causal linear autoregressive processes are reversible in time only for Gaussian noise [2, Theorem 1]. Here only the regression of z on z′ is assumed linear.

**Corollary 4 (reversible pairs).** If (z, z′) and (z′, z) have the same law and one linear encoder is optimal, then m is linear. So Theorem 3 applies if m is invertible and Cov η is nonsingular, and z is Gaussian.

**Theorem 5 (continuous time).** Let z have mean 0, finite variance, nonsingular covariance and a stationary law μ of dz = b(z)dt + σdW, with b locally bounded and K = σσᵀ/2 constant and nonsingular. Consider the small-step form of the loss, E(h) = Σ_i ∫ ∇h_i·K∇h_i dμ, evaluated on continuously differentiable functions h. If a linear encoder minimizes E among the whitened encoders with components in V + C_c^∞ + constants, then μ is Gaussian.

For reversible diffusions a converse is in [4, Theorem 2], and on manifolds in [3, Theorem 4.2]. The latter also covers dependent coordinates on ℝᴺ. Its encoders preserve the law of z, and it assumes an isotropic covariance, a discrete spectrum and that a spectral lower bound of the loss is attained. Theorem 5 uses whitening, allows drifts that are not reversible, and needs no assumption on the spectrum.

**Remarks.**
- Condition (iii) in [1] is motivated there by short time steps of a diffusion with constant noise, and its proof uses the generator of that diffusion. Theorem 5 confirms the conclusion for that case without independence. The appendix of [1] also notes that a Gaussian marginal does not force linear dynamics in discrete time. That remark concerns Gaussian z. The worlds here have non-Gaussian z.
- Under the assumptions of [1] with z of full support, if optimal encoders exist and are all linear, and m is linear, Theorem 3 applies. Here z_i′ = ρ_i z_i + η_i. If ρ_i = 0, then S vanishes on functions of z_i, so β ≤ 0 and (ii) fails for nonlinear functions of z_i. If η_i = 0, stationarity gives ρ_i = ±1. For ρ_i = 1, S is the identity on functions of z_i, and for ρ_i = −1, β = −1 is the smallest possible value. Both contradict (ii). For reversible pairs m is linear by Corollary 4.
- The proof in [1] takes z with full support. The worlds of Theorem 1 have it, the one of Proposition 2 does not.
- That the converse is a statement about reversible diffusions with full support is pointed out in [4], with laws on bounded domains or on finitely many points, two in the simplest case, as exceptions. There the equivalence is not claimed for general reversible kernels with additive noise, and non-reversible ones are left open. For z with full support and independent coordinates, as in [4], Corollary 4 and Theorem 3 give the converse for the former, by the remark above. For the latter it can fail, also with full support, by Theorem 1: its worlds are not reversible, since otherwise m(z) = ρz by (i) with B = ρI, and Theorem 3 would make z Gaussian.
- Optimal encoders need not exist. For z uniform on [0, 1] and z′ = z/2 + b/2 with a fair bit b, S has no eigenvalue on L²₀ and the infimum of the loss is not attained.
- The invertibility of M is needed: for M = 0 every whitened encoder is optimal.

## Proofs

**Lemma.** The components of a whitened linear h form an orthonormal basis of V, and the loss depends only on their span. So one is optimal if and only if all are. Let them be optimal, v ∈ V and f ∈ V^⊥ unit vectors, and replace v by cos(t)v + sin(t)f. The derivative 2⟨Sv, f⟩ at t = 0 must vanish. This is (i), since Tz = m(z) and T*z = E[z | z′ = ·]. If a unit vector f violates (ii), exchanging the eigenvector of β for f gives an optimal nonlinear encoder. Conversely let (i) and (ii) hold, h_i = v_i + f_i, F = Σ|f_i|² and G = Σ v_i ⊗ v_i ≤ I on V, so tr G = N − F. The cross terms vanish, and Σ⟨h_i, Sh_i⟩ = tr(SG) + Σ⟨f_i, Sf_i⟩ ≤ tr S|_V − βF + Σ⟨f_i, Sf_i⟩, which is below tr S|_V unless F = 0. ∎

**Theorem 1.** Let |s| ≤ C and let s have the Lipschitz constant C₂.

(a) *Kernel.* Write m = ρw with w in a fixed ball of X, the space of measurable maps with norm sup |w(y)|/(1 + |y|) < ∞. For N ≥ 2 we also ask that w commutes with rotations and reflections, which all steps below preserve. Let k(x, y) = q(y − ρw(x))/q(y). The derivative of q(y − h)/q(y) + h·s(y) in h is at most (C₂ + C²)|h|e^{C|h|}. Hence |k − 1| ≤ Cρ|w(x)|e^{Cρ|w(x)|} and |k − 1 + ρw(x)·s(y)| ≤ (C₂ + C²)ρ²|w(x)|²e^{Cρ|w(x)|}, and for two maps w, w̃ the difference of k + ρw·s is at most (C₂ + C²)ρ²|w − w̃| max(|w|, |w̃|) e^{Cρ max(|w|, |w̃|)}. For small ρ all these bounds are integrable against q, with any power of |x|.

(b) *Stationary law.* p = qu is stationary with mass 1 if u = 1 + ∫ q(x)u(x)(k(x, ·) − 1)dx, because ∫ q(y)(k(x, y) − 1)dy = 0. The linear part has norm O(ρ) on bounded functions, so there is exactly one bounded solution u = 1 + O(ρ). It is positive for small ρ and depends on w with a Lipschitz constant O(ρ). From p(y) = ∫ p(x)q(y − m(x))dx, p is continuously differentiable, and it is smooth if all derivatives of q are bounded, as in the examples.

(c) *Backward regression.* Let r(y) = E[z | z′ = y] and a = E z. Then r(y) − a = u(y)⁻¹ ∫ (x − a)q(x)u(x)(k(x, y) − 1)dx = −ρ c_w s(y) + ρ²R(y), where E_q[x w(x)ᵀ] = c_w I and R is bounded in y and Lipschitz in w. For N ≥ 2 the matrix is a multiple of I because it commutes with all rotations and reflections.

(d) *Fixed point.* We solve w = 2y − (r − a)/ρ = 2y + c_w s − ρR. Integration by parts gives E_q[x·s] = −N, so c_s = −1, and w − c_w s = f has the solution w = f + (c_f/2)s, a bounded linear map of f in X. So for small ρ the equation is a fixed point equation for a contraction, and its solution is w = 2y + s + O(ρ), since c_f = 2 for f = 2y. For it m + r − a = 2ρy. Taking the mean with respect to p gives a = 2ρa, so a = 0. This is (i) with B = ρI.

(e) *Gap.* Relative to p, T has the kernel k/u. As E_q[2x + s] = 0, u = 1 + O(ρ²), and the kernel is 1 − ρ(2x + s(x))·s(y) with an error of Hilbert-Schmidt norm O(ρ²). With τ(x) = x + s(x), symmetrization gives on L²₀(p)

    S = ρ(Σ_i y_i ⊗ y_i − Σ_i τ_i ⊗ τ_i) + O(ρ²).

For f in V^⊥ the first sum gives 0 and the second is not positive, so ⟨f, Sf⟩ ≤ C′ρ²|f|². On V, S = ρ. This is (ii) for small ρ, and the Lemma applies.

(f) *Not Gaussian.* p ≥ q/2 for small ρ, and q(y) ≥ q(0)e^{−C|y|}, which decays more slowly than every Gaussian density.

*Independent copies.* T and T* preserve the space of functions that depend on exactly the coordinates in a set J and are centred in each of them. For |J| = 1 step (e) applies. For |J| ≥ 2 the norm of T there is at most |T|², where |T| = O(ρ) is the norm on L²₀(p) of one copy, so ⟨f, Sf⟩ ≤ O(ρ²)|f|². These spaces are orthogonal and span L²₀, so (i) and (ii) hold with β = ρ. ∎

**Proposition 2.** On L²₀, Tf = ⟨δ, f⟩e with e = sgn and δ(y) = E[e(z) | z′ = y] = (−1, −d, d, 1), d = (1 − 3q)/(1 − q). With D = |δ|, S = (e ⊗ δ + δ ⊗ e)/2 has the eigenvectors e ± δ/D with eigenvalues (⟨e, δ⟩ ± D)/2, and 0. The vector e + δ/D is proportional to z if and only if 1 + 1/D = 3(1 + d/D), that is d = (1 − 2D)/3. With D² = q + (1 − q)d² this is 8q² + 3q − 2 = 0, which holds, with D = (4q − 1)/(1 − q). The eigenvalue is λ = (13 + √73)/48 ≈ 0.449, the other two are 0 and about −0.142. For independent copies argue as above: for |J| ≥ 2 the norm is at most D² ≈ 0.349 < λ. ∎

**Theorem 3.** We may take Cov z = I. Then MMᵀ = I − Cov η, so |M| < 1. By the Lemma and TV ⊂ V, E[z | z′] is linear in z′, and it equals Az′ with A = E[z z′ᵀ] = Mᵀ. Let φ and ν be the characteristic functions of z and η. Multiplying by e^{it·z′} and taking expectations gives, for all t,

    (1) φ(t) = φ(At)ν(t),   (2) ∇φ(At)ν(t) = A∇φ(t).

φ is twice continuously differentiable. Choose r with φ ≠ 0 on U = {|t| < r}. A maps U into U. On U let g = log φ + |t|²/2. Then g, its gradient and its second derivative H vanish at 0. Dividing (2) by (1) gives ∇g(At) = A∇g(t), and differentiating, H(At)A = AH(t). This holds for the real and the imaginary part of H separately. So let H be one of them, a real symmetric matrix. Then H(Aⁿt) = AⁿH(t)A⁻ⁿ has the characteristic polynomial of H(t) and tends to H(0) = 0. All eigenvalues of H(t) are 0, so H(t) = 0. Hence ∇φ(t) = −tφ(t) on U.

If this equation holds at At, then by (2) and (1) A∇φ(t) = −Atφ(At)ν(t) = −Atφ(t), so it holds at t, also where φ might vanish. For every t some Aⁿt is in U. So it holds everywhere, φ(t) = e^{−|t|²/2}, and by (1) ν(t) = e^{−(|t|² − |At|²)/2}. ∎

**Corollary 4.** T = T*, so (i) reads m(z) = Bz. ∎

**Theorem 5.** For f in C_c^∞ let f̃ be f minus its projection on V and the constants. The first variation as in the Lemma gives ∫ ∇(v·z)·K∇f̃ dμ = 0 for every v whenever f̃ ≠ 0. The left side is linear in f, and the f with f̃ = 0 μ-almost everywhere form a subspace. It is proper: otherwise all functions in C_c^∞ would be affine μ-almost everywhere, so μ would have finitely many atoms x₀, …, x_k and nothing else. Take f(x) = |x − x₀|² near x₀ and f = 0 near the other atoms. Stationarity gives 0 = ∫ (b·∇f + Σ K_ij ∂_i∂_j f) dμ = 2 tr(K) μ({x₀}) > 0, a contradiction. A linear functional that vanishes outside a proper subspace vanishes, so the identity holds for all f. The projection of f on V is z·Cov(z)⁻¹E[zf], hence K∫∇f dμ = K Cov(z)⁻¹ ∫ zf dμ. In the sense of distributions this is ∇μ = −Λzμ with Λ = Cov(z)⁻¹. Therefore ∇(μe^{z·Λz/2}) = 0 and μ is Gaussian. ∎

## Scope

The statements in discrete time concern optimal encoders over all measurable maps with the same dimension as z, and Theorem 5 concerns the smooth class named there. Nothing was trained. Theorem 1 gives examples and not a description of all such worlds, and the range of ρ is not explicit. Whether real data are closer to a diffusion observed at short intervals or to a world as in Theorem 1 is not addressed. Theorem 5 takes the small-step form of the loss as its definition.

## Reproduce

`python sim/check.py` checks the stationary law and the eigenvector of Proposition 2 exactly and its spectral gap numerically for one and two copies, and computes the worlds of Theorem 1 for two noise laws and several ρ on a grid: the equation (i), the spectrum of S and the kurtosis of z. It also shows that linear dynamics with sech noise do not have a linear optimum. It needs numpy and sympy and takes about 20 seconds.

## References

1. When does LeJEPA learn a world model? arXiv:2605.26379.
2. J. Peters, D. Janzing, A. Gretton, B. Schölkopf. Detecting the direction of causal time series. ICML 2009.
3. Beyond Gaussian worlds: latent geometry matters for JEPAs. arXiv:2609.21656.
4. Beyond the conductor blind spot: eigenfunction identifiability and planning in non-Gaussian worlds. Zenodo, 2026, doi:10.5281/zenodo.20489816.
