# What does a diagonal latent predictor recover when the dynamics is not reversible?

Written 27 Dec 2026.

A joint-embedding world model predicts the next embedding from the current one. With a full predictor matrix, the embedding is determined at best up to a rotation. [1] shows that a *diagonal* predictor removes this freedom: for reversible dynamics with independent factors of distinct persistence, each coordinate of the best embedding is one factor up to sign, provided no nonlinear feature enters the best embedding. A constraint on consecutive embeddings ensures this for every spectrum, whitening alone only for some. That paper names dynamics that are not reversible and dynamics with actions as future work. This page treats both for linear Gaussian dynamics z′ = Az + Ba + e, where A need not be symmetric and the action a is independent of the state z.

- **Selected coordinates.** Among linear encoders, the best coordinates are the eigenvectors of the symmetric part (A + Aᵀ)/2, with or without an action in the loss. They are in general not the modes of A. The rotating part of A is invisible to the predictor: compared with a full matrix a diagonal one loses exactly ‖(A − Aᵀ)/2‖² (Theorem 1).
- **Whitened embeddings.** The best encoders are linear if and only if the smallest |eigenvalue| of (A + Aᵀ)/2 exceeds the largest eigenvalue of an explicit linear map on symmetric matrices. For normal A this reads min |Re λ| > max |λ|². For a rotation by the angle θ with contraction r it reads |cos θ| > r, while a full predictor recovers the state up to a rotation for every θ (Theorem 2).
- **Actions in the predictor.** A linear action term never hurts recovery. A nonlinear action term can make recovery possible and can also destroy it (Theorem 3).
- **Jointly Gaussian consecutive embeddings**, the constraint proposed in [1]. Every encoder that keeps the state and meets it is linear if and only if no direction is in the kernel of both A and Aᵀ. This includes all invertible A, whatever the spectrum (Theorem 4). If there is such a direction and the action term is nonlinear, a nonlinear encoder can be strictly better than every linear one (Theorem 5).

**Setting.** z ~ N(0, I_n), z′ = Az + Ba + e with z, a, e independent, z′ ~ N(0, I_n) and ‖A‖ < 1. Another nonsingular stationary covariance is reduced to this one by whitening the state; ‖A‖ < 1 then says that Cov(Ba + e) is positive definite, which excludes, for example, a position and a velocity where only the velocity is driven by noise. Then u = Ba − E Ba and e are Gaussian by Cramér's theorem. Put Γ = Cov(u), so AAᵀ + Γ + Cov(e) = I. A_s = (A + Aᵀ)/2 has the eigenvalues σ_1, ..., σ_n.

An encoder h: ℝⁿ → ℝⁿ is *whitened* if E h(z) = 0 and Cov h(z) = I. The loss is E|h(z′) − P h(z) − b(a)|², minimized over diagonal P and
- L₀: b = 0,
- L_lin: b linear in Ba (up to a constant),
- L_full: b any square-integrable function.

An *eigenbasis map* is h(z) = Qz where the rows of Q are an orthonormal eigenbasis of A_s.

**Operators.** Tf(z) = E[f(z′) | z], T* its adjoint, S = (T + T*)/2, and Uf = E[f(z″) | z′ = ·], where z′ and z″ share the action and are otherwise independent, so that (z′, z″) is Gaussian with cross-covariance Γ and E|E[f(z′) | a]|² = ⟨f, Uf⟩. All of them preserve the space H_k of Hermite polynomials of degree k ≥ 1, which is identified with the symmetric k-tensors. From here on all operators act on functions with mean zero. On H_1, S acts as A_s and U as Γ. On H_k, T acts as the k-th tensor power of Aᵀ, ‖T‖ ≤ ‖A‖ᵏ and ‖U‖ ≤ ‖Γ‖ᵏ. So T and S are compact, and U is compact if ‖Γ‖ < 1.

With R_j = ⟨h_j, Th_j⟩ = ⟨h_j, Sh_j⟩ and B_h = E[h(z)zᵀ],

L₀ = n − Σ R_j²,  L_full = L₀ − Σ ⟨h_j, Uh_j⟩,  L_lin = L₀ − tr(B_h Γ B_hᵀ),  (1)

since h(z) and functions of a are independent, and the best predictor of h_j(z′) that is linear in u sees only the degree-1 part of h_j. In all three cases the diagonal entries of P are the R_j.

## Results

**Theorem 1 (linear encoders).** Among the maps h(z) = Qz with Q orthogonal, the minimizers of L₀, L_lin and L_full are exactly the eigenbasis maps. They are unique up to order and signs if and only if the σ_i are distinct. The minimum of L₀ is n − ‖A_s‖²; a full matrix in place of P gives n − ‖A‖², which is smaller by ‖(A − Aᵀ)/2‖². (Frobenius norms.)

The part without actions follows from Proposition 7(i) of [1]. For A = [[r₁, c], [−c, r₂]] with r₁ ≠ r₂ the coordinate axes are selected for every c. For a rotation, A = r·Rot(θ), every basis is equally good.

**Lemma.** Let M be the largest |⟨f, Sf⟩| over normalized f with mean zero that are orthogonal to all linear functions. Then M is the largest eigenvalue of the map X ↦ (AXAᵀ + AᵀXA)/2 on symmetric matrices. For A ≠ 0 it is attained only by polynomials of degree 2, and max(‖A_s‖², max|λ(A)|²) ≤ M ≤ ‖A‖² in operator norms.

**Theorem 2 (whitening).** Over whitened encoders, L₀ has a minimizer. The minimizers are exactly the eigenbasis maps if and only if min|σ_i| > M. If min|σ_i| = M there are others as well, and if min|σ_i| < M no eigenbasis map is a minimizer. If A is normal, M = max|λ|² and the condition is min|Re λ| > max|λ|².

For symmetric A > 0 this is Proposition 2 of [1] (stated there for distinct eigenvalues). Examples:
- A = r·Rot(θ) with 0 < r < 1: the condition is |cos θ| > r. If |cos θ| < r, at least one coordinate of every best encoder is a quadratic function of the state, for instance its energy (|z|² − 2)/2, since r² is then the largest |eigenvalue| of S and occurs only in degree 2. With a full matrix P the minimizers are the maps Qz with Q orthogonal, for every θ.
- A = [[0, c], [0, 0]] with 0 < c < 1: σ = ±c/2 and M = c²/2, so the state is recovered for every c, although A is singular.
- If A_s is singular and A ≠ 0, the condition fails, also for invertible A.

**Theorem 3 (actions, whitening).** Let ‖Γ‖ < 1.
(a) If A is symmetric and commutes with Γ, with common eigenvalues (ρ_i, γ_i), the minimizers of L_full over whitened encoders are exactly the eigenbasis maps if and only if min_i(ρ_i² + γ_i) > max_i(ρ_i⁴ + γ_i²).
(b) If A is normal and Γ = γI, the condition is min(Re λ)² + γ > max|λ|⁴ + γ².
(c) For every A and Γ: if the eigenbasis maps are the only minimizers of L₀, or of L_full, they are the only minimizers of L_lin.

In (a) with ρ = (0.5, 0.5) and γ = (0.7, 0), the state is recovered without the action term (0.5 > 0.25) and not with it (0.25 < 0.5525): the square of a strongly actuated state is well explained by the action. With ρ = (0.9, 0.7) and γ = (0, 0.5) it is the other way round (0.7 < 0.81, but 0.81 > 0.6561). So in this model a linear action term is at least as safe as a nonlinear one.

**Proposition (Gaussian embeddings).** Let A = r·Rot(θ), 0 < r < 1. If |cos θ| < 0.5768 r, no linear map minimizes L₀ over the encoders with h(z) ~ N(0, I_2), even if h is required to be bijective up to null sets.

**Theorem 4 (jointly Gaussian pairs).** Let h(z) ~ N(0, I_n), let (h(z), h(z′)) be jointly Gaussian, and let z be a function of h(z) almost surely. Let E = ker A ∩ ker Aᵀ, x the component of z in E and y the component in the complement of E. Then

h(z) = Q(y, ψ(x; y)) with Q orthogonal,

where for almost every y the map ψ(·; y) preserves the standard Gaussian law on E and is injective up to null sets. Conversely all these maps satisfy the assumptions. So all such h are linear if and only if E = {0}. In that case the minimizers of L₀, L_lin and L_full over this class are exactly the eigenbasis maps, for every spectrum. In general min L₀ over this class is n − ‖A_s‖², so nonlinear encoders can tie but not win without an action term.

**Theorem 5 (nonlinear action term).** Let A = diag(a₀, 0), Γ = [[p, s], [s, q]] with |p| < 1, and h(z) = (z₁, sign(z₁)z₂). This h is in the class of Theorem 4, and L_full(h) minus the minimum of L_full over the linear maps is q − V with

V = (2/π)(q arcsin p + s²/√(1 − p²)).

For a₀ = 0.3, p = 0.8, q = 0.1, s² = 0.08, V = 0.1439 > q, so h is strictly better. The eigenbasis maps are minimizers again, for every A, if the action term is linear, or if (h(z′), Ba) is also required to be jointly Gaussian. They are then the only ones if and only if E ∩ ker Γ = {0}.

## Proofs

**Theorem 1.** For h = Qz with rows q_j, the action terms in (1) are both tr Γ. R_j = q_jᵀA_s q_j and Σ R_j² ≤ Σ|A_s q_j|² = ‖A_s‖², with equality iff every q_j is an eigenvector. A full matrix leaves n − ‖A‖², and ‖A‖² = ‖A_s‖² + ‖(A − Aᵀ)/2‖². ∎

**Lemma.** For a real matrix B let w(B) = max|⟨t, Bt⟩| over complex unit vectors t. (i) w(A ⊗ B) ≤ ‖A‖w(B): scale to ‖A‖ = 1 and dilate A to a unitary D on a larger space. D ⊗ B is unitarily equivalent to a direct sum of matrices e^{iφ}B, and A ⊗ B is a compression of it. So on H_k, k ≥ 2, |⟨f, Sf⟩| = |⟨f, Tf⟩| ≤ w(A^{⊗k}) ≤ ‖A‖^{k−2} w(A ⊗ A) for normalized f. (ii) Write a unit t as a matrix X = Σ s_i u_i v_i* (singular value decomposition). As A is real,

|⟨X, AXAᵀ⟩| ≤ Σ s_i s_j |u_i*Au_j||v_i*Av_j| ≤ ½(⟨P, APAᵀ⟩ + ⟨R, ARAᵀ⟩), P = Σ s_i u_i u_i*, R = Σ s_i v_i v_i*.

P and R are positive semidefinite with the norm of X. So w(A ⊗ A) is at most the largest eigenvalue of the self-adjoint map F(X) = (AXAᵀ + AᵀXA)/2 on Hermitian matrices. F preserves the cone of positive semidefinite matrices, so this eigenvalue, which is the norm of F, has an eigenvector P ≥ 0, P ≠ 0. F is real, so Re P is one too; it is symmetric, positive semidefinite and nonzero. On symmetric matrices F is the action of S on H_2. Hence M is attained in degree 2, and for A ≠ 0 the factor ‖A‖^{k−2} < 1 and M > 0 exclude all higher degrees.
Bounds: M ≤ ‖A‖² is clear. X = qqᵀ gives (qᵀA_s q)². For a unit eigenvector c of A with eigenvalue λ, the real symmetric matrix c c* + c̄ cᵀ gives |λ|², since A(cc*)Aᵀ = |λ|²cc*. In particular M > 0 for A ≠ 0: if A is nilpotent, A_s ≠ 0. ∎

**Theorem 2.** Let V be the span of the h_j, with projection P_V. Σ R_j² ≤ Σ|Sh_j|² = tr(P_V S²), which is at most the sum of the n largest eigenvalues of S². The first equality holds iff every h_j is an eigenfunction of S. The bound is attained as S is compact and self-adjoint. If min|σ_i| > M, the n largest eigenvalues of S² are the σ_i² and their eigenspace is H_1, so h = Qz and Theorem 1 applies. If min|σ_i| ≤ M, let f in H_2 be an eigenfunction for M. Putting f in place of the coordinate with the smallest |σ_i| changes Σ R_j² by M² − min σ_i² ≥ 0. For normal A, ‖A‖ = max|λ| and the bounds in the Lemma agree; the eigenvalues of A_s are the Re λ. For a full P the loss is n − Σ_{i,j}⟨h_i, Th_j⟩² ≥ n − tr(P_V T*T), and for A = r·Rot(θ) T*T is r^{2k} on H_k, so the bound is smallest only for V = H_1, where it is attained. ∎

**Theorem 3.** By (1) the score is n − L_full = Σ R_j² + ⟨h_j, Uh_j⟩ ≤ tr(P_V(S² + U)).
(a) In the common eigenbasis S² + U is diagonal on products of Hermite polynomials, with eigenvalue Πρ_i^{2k_i} + Πγ_i^{k_i}. If the degree is at least 2, choose two of its factors, i and j: the eigenvalue is at most ρ_i²ρ_j² + γ_iγ_j ≤ max(ρ_i⁴ + γ_i²), and this is attained by the degree-2 polynomial of one coordinate. If the condition holds, the n largest eigenvalues belong to H_1 and equality forces h = Qz with each h_j an eigenfunction of S. If it fails, put the degree-2 polynomial of the maximizing coordinate in place of the minimizing coordinate; the score does not decrease.
(b) U = γᵏ on H_k, and S² ≤ max|λ|^{2k} there, with equality for k = 2 by the Lemma. The argument is the same.
(c) h is whitened, so B_hᵀB_h ≤ I and tr(B_hΓB_hᵀ) ≤ tr Γ, with equality for h = Qz. So L_lin ≥ L₀ − tr Γ, and L_lin ≥ L_full since the class of action terms is smaller, both with equality for h = Qz. A minimizer of L_lin is then a minimizer of L₀, respectively of L_full. ∎

**Proposition.** Let g(ϱ) = Φ⁻¹(1 − e^{−ϱ²/2}) and h(z) = (g(|z|), Φ⁻¹(arg(z)/2π)) with arg in (0, 2π). |z|²/2 is exponential and independent of the uniform angle, so h(z) ~ N(0, I_2), and h is bijective up to null sets. T commutes with rotations. On radial functions it acts as for θ = 0, as a positive operator, and X − 1 with X = |z|²/2 is a normalized eigenfunction with eigenvalue r². So R_1 ≥ κ²r² with κ = E[g(|z|)(X − 1)] = E[−N log(1 − Φ(N))] = 0.90320 for N ~ N(0, 1). The score is at least κ⁴r⁴, while linear maps have 2r²cos²θ, and κ²/√2 > 0.5768. The value κ² ≈ 0.81577 for this quantile map of an exponential variable is also in [2, equation (17)]. ∎

**Theorem 4.** Let C = E[h(z′)h(z)ᵀ]. By Gaussian regression, and as z is a function of h(z) and z′ the same function of h(z′), Th = Ch and T*h = Cᵀh.
*Step 1.* Wf = f∘h is unitary on L²(N(0, I)): it is isometric since h preserves the law, and onto since z is a function of h(z). It carries the operator T_C of the Gaussian pair (h(z), h(z′)) to T. So T and T_C have the same singular values. The positive ones on centred functions are the products, with at least one factor, of positive singular values of A, respectively of C. All factors are below 1 (for C since T and T_C have the same norm on centred functions), so the factors can be read off one after the other, each time as the largest value not yet explained. Hence A and C have the same positive singular values, m in number.
*Step 2.* T*T(v·h) = (CCᵀv)·h and TT*(v·h) = (CᵀCv)·h. For v in the range of C or of Cᵀ, v·h is thus a sum of eigenfunctions of T*T or of TT* with positive eigenvalues. These operators have norm at most ‖A‖^{2k} on H_k, so each such eigenfunction is a polynomial. A Gaussian polynomial of a Gaussian vector is affine [1, Lemma 13]. So L₁ = {v·h : v in ran C + ran Cᵀ} consists of linear functions.
*Step 3.* T and T* map L₁ into itself, hence also its complement L₁′ in the linear functions. On L₁, T has m positive singular values, as many as on all linear functions. So T = T* = 0 on L₁′, that is, L₁′ consists of functions q·x with q in E. Conversely, if v·h in L₁ is a function q·x, then Cᵀv = Cv = 0, so v is orthogonal to ran C + ran Cᵀ and v = 0. By dimension, L₁′ = {q·x} and L₁ is the set of linear functions of y.
*Step 4.* After a rotation h = (y, g) with g standard Gaussian and independent of y. So g = ψ(x; y), and each slice preserves the Gaussian law. Given y, x is a function of g, so almost every slice is injective up to null sets.
*Converse.* A does not see x, and Aᵀ = 0 on E, so x′ is a function of u + e that is uncorrelated with, hence independent of, (z, y′). So ψ(x; y) and ψ(x′; y′) are standard Gaussian, independent of each other and of (y, y′), and the pair is jointly Gaussian. Given y, the conditional law of x given ψ(x; y) is a point mass for almost every y, so z is a measurable function of h(z).
*Consequences.* If E ≠ {0} there are nonlinear ψ, for example x₁ ↦ x₁ sign(|x₁| − c) with the other coordinates fixed. If E = {0}, Theorem 1 gives the minimizers. In general C = QAQᵀ, as only y enters, so L₀ takes the same values as on the linear maps. ∎

**Theorem 5.** h belongs to the class by Theorem 4, with slices x ↦ ±x. R = (a₀, 0) for h and for h = z, so only ⟨h₂, Uh₂⟩ matters. Let (z′, z″) have cross-covariance Γ, X = z₁′, Y = z₁″ and t² = 1 − p². Regression on (X, Y) gives E[z₂′z₂″ | X, Y] = q + s²p/t² + s²(Y − pX)(X − pY)/t⁴. With E sign(XY) = (2/π)arcsin p, E|XY| = (2/π)(t + p arcsin p) and E[sign(XY)X²] = (2/π)(arcsin p + pt),

E[sign(XY)(Y − pX)(X − pY)] = (1 + p²)E|XY| − 2pE[sign(XY)X²] = (2/π)(t³ − pt² arcsin p).

The terms s²p arcsin p cancel and V remains. In the example Cov(e) = I − A² − Γ is positive definite.
*Last part.* If (h(z′), Ba) is jointly Gaussian, the best action term is linear and L_full = L_lin. The gain is tr(B_hΓB_hᵀ) ≤ tr Γ, and L₀ is at least n − ‖A_s‖² by Theorem 4. So eigenbasis maps are minimizers. By Theorem 4, B_h = Q diag(I, B₂) with B₂ = E[ψxᵀ], since E[ψ | y] = 0. Equality needs tr(Γ_E(I − B₂ᵀB₂)) = 0, where Γ_E is the block of Γ on E. If E ∩ ker Γ = {0}, then Γ_E is positive definite, B₂ is orthogonal, ψ = B₂x, and h is linear. Otherwise a nonlinear ψ that changes only a direction of E ∩ ker Γ leaves all terms unchanged, because that component of z′ is independent of the action. ∎

## Scope and earlier work

- Population statements for linear Gaussian dynamics with exact constraints. The action is independent of the state, so feedback policies are not covered, and the action term is added to the prediction. No network is trained here.
- ‖A‖ < 1 is needed in Theorem 4: for z′ = z every map that preserves the Gaussian law is allowed.
- [1] contains the diagonal predictor, the reversible case, the best linear coordinates for any stationary pair (Proposition 7(i)), the pair constraint and the lemma on Gaussian polynomials. The proofs of Theorems 2 and 4 follow its arguments, with S in place of T and with singular values in place of eigenvalues. Its Appendix D.8 also trains on a process with the diagonal entries 0.95 and 0.5 and the antisymmetric part ±c, c ≤ 0.3, and still finds the coordinate axes almost perfectly, which agrees with Theorem 1. Linear eigenvectors of a symmetrized lag matrix are standard in blind source separation and slow feature analysis [5].
- [2, Theorem 7] has the linear action term for reversible diagonal dynamics and a full linear predictor: nonlinear features get no credit from it, with an exact condition for recovery. Formula (1) extends the first point to all A and to the diagonal predictor, and Theorem 3(c) draws the consequence.
- [3, Theorem 1] and [4, Theorem 4.1] recover the state up to a rotation with predictors that are not diagonal, for dynamics that need not be reversible, [3] also for actions that depend on the state. Both need a condition on the spectrum, and in [4] the action selects the matrix A instead of adding a term. They do not treat the choice of coordinates.
- For invertible A, that h is linear in Theorem 4 also follows from [Theorem 1 of the page on non-reversible dynamics](../nonreversible-dynamics-certificate/).

`sim/check.py` checks the constants, the examples and the Lemma on small matrices.

## References

1. C. Wang, X. Gao. Resolving rotational ambiguity in JEPA world models with anisotropic predictors. arXiv:2612.24874, 2026.
2. M. Marchesi. When does LeJEPA lose fast variables? Temporal alignment in multi-timescale and non-Gaussian worlds. Zenodo, doi:10.5281/zenodo.25311262, 2026.
3. X. Zhang, Y. Guan, B. Zhang, H. Li, Y.-Q. Zhang, S. E. Li. On the identifiability of controlled world models. arXiv:2607.22430, 2026.
4. B. G. Kaplowitz, O. J. Obahor, C. Schroeder de Witt. MA-JEPA: joint-embedding world models for multi-agent reinforcement learning. arXiv:2609.33563, 2026.
5. T. Blaschke, P. Berkes, L. Wiskott. What is the relation between slow feature analysis and independent component analysis? Neural Computation 18, 2006.
