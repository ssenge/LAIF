# Finite-sample identifiability of LeJEPA under measure-preserving deformations

2026-12-11

In the normal world of [1], latents z ∼ N(0, I_N) come in pairs (z, z′) with z′ = ρz + √(1 − ρ²) ξ, ξ ∼ N(0, I_N)
independent, ρ ∈ (0, 1). An encoder trained with the LeJEPA alignment loss under whitening recovers z up to an
orthogonal map Q, and Theorem 3 of [1] makes this stable: an alignment gap δ and a whitening error ε give
E‖h(z) − Qz‖² ≤ D + (ε + D)² with D = δ/(2ρ(1 − ρ)). The result is stated at the population level, and how the error
scales with the sample size is not addressed in [1] (Section 7). Finite-sample identifiability of contrastive
nonlinear ICA is studied in [3] through upper bounds that trade off sample size and function class, and linear slow
feature analysis arises in [4] as a limit of maximum likelihood in a linear Gaussian state-space model.

This folder answers that question, locally and asymptotically, for deformations that preserve the latent law. The
observation is x = T(z) with T close to the identity in the flow of a smooth field that preserves N(0, I_N). Such a T is invisible to the marginal law of x and to any whitening or
SIGReg term: only the pairing between the views carries information about it. For deformations near the identity
the folder gives the exact Fisher information, shows that the limit distribution of the LeJEPA estimator attains it, and
so gives the sharp sample complexity as a function of ρ.

- **Theorem 1 (score identity).** Along every field v with div v = z · v (the fields whose flows preserve N(0, I_N)),
  the derivative of the normalized alignment loss, which has the same minimizers as the LeJEPA alignment loss under
  whitening, is a fixed multiple, 2(1 − ρ²)/ρ, of the score of the pair likelihood.
- **Theorem 2 (Fisher information).** For such a field of pure Hermite degree k, one pair of views carries Fisher
  information I_v = 2ρ²(1 − ρ^{k−1}) ‖v‖²/(1 − ρ²) about the deformation. It tends to (k − 1)‖v‖² as ρ → 1 and behaves
  like 2ρ²‖v‖² as ρ → 0.
- **Theorem 3 (efficiency).** In the local asymptotic minimax sense, no consistent estimator recovers the encoder along
  a field v of pure Hermite degree k ≥ 2 with error below ‖v‖²/(n I_v), and the limit distribution of the whitened
  LeJEPA estimator over a polynomial-type class has this variance. The
  sample size for error ε² along v is therefore (1 − ρ²)/(2ρ²(1 − ρ^{k−1}) ε²) asymptotically. Its leading constant
  tends to 1/((k − 1) ε²) as the two views become equal (ρ → 1), although the factor 1/(1 − ρ) of the population bound
  grows without limit there.
- **Theorem 4 (finite SIGReg weight).** For the two-parameter class aT_θ, with the whitening constraint replaced by a
  SIGReg penalty of fixed weight λ as in LeJEPA training, the estimator along v stays √n-consistent, but its asymptotic variance is 1/(n I_v) times
  an explicit factor 1 + Var R_λ/(a*⁴c²I_v), which is 1 exactly when a residual r vanishes. For fields with
  y·v ≢ 0 and directions spread uniformly, that requires a penalty whose first variation at the fitted law is
  quadratic. For the degree-2 field v₂ and the Epps-Pulley statistic the factor is 1.08 at λ = 30 and 1.11 at
  λ = 10⁵ (ρ = 0.5); the alignment loss alone, with the scale held fixed, would give 4/3.

Status: the algebra of Theorem 1, Theorem 2 for polynomial fields, the bound from the parameter to the encoder, sample size, attainment step and
mixed-degree inequality of Theorem 3, and the penalty expansion and the variance identity of Theorem 4: Lean (section
Lean), with the conclusions of the classical asymptotic results as hypotheses. The remaining steps have
written proofs for polynomial fields (section Further proofs). The scope is stated in section Scope.

## Setting

Write γ for the law N(0, I_N) and ‖v‖² = E‖v(z)‖² for a field v: R^N → R^N. A field is γ-preserving if
div v(z) = z · v(z) for all z; then its flow T_θ maps γ to itself for every θ, and E v(z) = 0. There is no nonzero such
field for N = 1 (the equation v′ = zv has no square-integrable solution), so N ≥ 2 throughout. The fields are assumed
square-integrable with a globally defined flow. For any smooth ψ (of polynomial growth) and any antisymmetric matrix A,
v = A∇ψ − ψAz is γ-preserving. Each Hermite part of a γ-preserving field is again γ-preserving. Two examples in N = 2 with J the rotation by π/2:

    ψ = z₁:            v₂(z) = (z₁z₂, 1 − z₁²),        pure Hermite degree 2, ‖v₂‖² = 3,
    ψ = −(|z|² − 2):   u(z) = (|z|² − 4) J z,          pure Hermite degree 3, ‖u‖² = 16.

The flow of u rotates each circle |z| = r by an angle proportional to r² − 4; no orthogonal map undoes it.

The observation model is x = T_θ(z), x′ = T_θ(z′), with T_θ the flow of a field v and θ near 0. The encoder f is
trained on n pairs (xᵢ, xᵢ′) by the LeJEPA alignment loss

    L̂(f) = (1/n) Σᵢ ‖f(xᵢ) − f(xᵢ′)‖²

under the constraint that the 2n outputs f(xᵢ), f(xᵢ′), centred, have identity empirical covariance. Under this
constraint L̂ differs from the normalized loss
ℓ̃(h) = ‖h − h′‖² − (1 − ρ)(‖h‖² + ‖h′‖²), evaluated on the centred outputs, by the constant 2N(1 − ρ), so both have the
same minimizers, and the estimator does not need to know ρ. For a mean-zero encoder, E ℓ̃(h) = 2 Σ_k (ρ − ρᵏ) E_k(h), with E_k the energy of h in Hermite degree k
(Mehler's formula, as in Appendix C of [1]). So E ℓ̃ vanishes exactly on linear encoders, and the curvature in degree k
is 4(ρ − ρᵏ).

## Results

### Theorem 1

Let v be γ-preserving and let T_θ be its flow. At θ = 0 the pair (x, x′) has the score

    s_v = −ρ [x′ · v(x) + x · v(x′) − ρ (x · v(x) + x′ · v(x′))] / (1 − ρ²).

The derivative of the normalized loss at the identity encoder along v, g_v = d/dt ℓ̃(x + t v(x), x′ + t v(x′)) at
t = 0, satisfies, for all x, x′,

    g_v = 2⟨x − x′, v(x) − v(x′)⟩ − 2(1 − ρ)(x · v(x) + x′ · v(x′)) = (2(1 − ρ²)/ρ) s_v.

*Proof.* The pair density under θ is p₀(T_θ⁻¹x, T_θ⁻¹x′) det DT_θ⁻¹(x) det DT_θ⁻¹(x′), with
log p₀(y, y′) = −(|y|² − 2ρ y · y′ + |y′|²)/(2(1 − ρ²)) + const. At θ = 0, T_θ⁻¹x = x − θv(x) + O(θ²) and
log det DT_θ⁻¹(x) = −θ div v(x) + O(θ²) = −θ x · v(x) + O(θ²). Differentiating gives
s_v = [(x − ρx′) · v(x) + (x′ − ρx) · v(x′)]/(1 − ρ²) − x · v(x) − x′ · v(x′), which is the displayed form. Expanding
the inner product gives g_v = 2[ρ(x · v(x) + x′ · v(x′)) − (x · v(x′) + x′ · v(x))], which equals (2(1 − ρ²)/ρ) s_v. ∎

So along deformations that preserve the latent law, the alignment loss and the log-likelihood of the pair have the
same gradient up to a constant factor.

### Theorem 2

Let v, w be γ-preserving with Hermite parts v_k, w_k. The Fisher information of one pair is

    I_{vw} = E[s_v s_w] = (ρ/(2(1 − ρ²))) H_{vw},    H_{vw} = 4 Σ_k (ρ − ρᵏ) ⟨v_k, w_k⟩.

For v of pure degree k: I_v = 2ρ²(1 − ρ^{k−1}) ‖v‖²/(1 − ρ²). For the two examples, I_{v₂} = 6ρ²/(1 + ρ) and
I_u = 32ρ².

*Proof.* By the score identity, E[g_v s_w] = ∂/∂θ E_θ[g_v] in the direction w at θ = 0, and
E_θ[g_v] = ∂/∂t E ℓ̃(h_t ∘ T_θ) at t = 0, with h_t = id + t v. For mean-zero h, E ℓ̃(h) = B(h, h) with the symmetric
bilinear form B(F, G) = 2 Σ_k (ρ − ρᵏ)⟨F_k, G_k⟩, and B(G, id) = 0 for every G, since the identity has only a degree-1
part and ρ − ρ¹ = 0. The composite is F = z + θw + tv + θt Dv·w + O(θ² + t²), so
∂θ∂t B(F, F) = 2B(Dv·w, id) + 2B(w, v) = 2B(w, v) = H_{vw}. Since g_v = c s_v with c = 2(1 − ρ²)/ρ, the left side is
c I_{vw}. ∎

### Theorem 3

Let T_θ, θ ∈ R^p, be the flow of Σ_j θ_j v_j with γ-preserving fields v_j whose Fisher information matrix I is
nonsingular (equivalently, no nonzero combination of the v_j is linear: a linear γ-preserving field such as Jz is a
rotation and carries no information; in particular k ≥ 2). The error of an encoder f is measured in the aligned frame,
Qᵀ f(T_θ(z)) − z with Q the best orthogonal alignment, and its component along a field v is
⟨Qᵀ f ∘ T_θ − z, v⟩/‖v‖ (inner product in L²(γ)). An encoder is consistent if Qᵀ f − T_θ⁻¹ → 0 in L²(γ) in
probability.

1. (Lower bound.) The pair model is smooth in θ with Fisher information I (Theorem 2). By the local asymptotic minimax
   theorem [2, Theorem 8.11], every sequence of estimators of θ has local asymptotic minimax risk at least the
   corresponding entry of I⁻¹ at θ = 0, and by the convolution theorem [2, Theorem 8.8] every regular estimator has
   asymptotic covariance at least I⁻¹. A consistent encoder f gives the estimate θ̂ = −⟨Qᵀf − z, v⟩/‖v‖² (to first
   order), so for p = 1 the squared component of its error along v is at least ‖v‖²/(n I_v), in the same senses.
   Consistency is needed: an encoder that is wrong by O(1) can have a component along v that does not move with θ.
2. (Attainment.) Let v be of pure Hermite degree k ≥ 2, and let the encoder class be the product class in which every
   output coordinate ranges over the span of the same finitely many scalar functions of pure Hermite degree,
   containing the linear functions and the components of v (as in the simulations). Then the whitened ERM satisfies
   √n · (component of the error along v) ⇒ N(0, ‖v‖²/I_v), and it is regular: the component is asymptotically linear
   in the mean score, so under local alternatives θ = h/√n the limit is shifted by h‖v‖ (Le Cam's third lemma).
   For a smaller class, such as the span of the linear fields and v itself, the choice of the orthogonal alignment
   interacts with the component along v, and the estimator is not regular.

The asymptotic sample size for error ε² along a pure degree-k field is therefore

    n ≈ (1 − ρ²) / (2ρ²(1 − ρ^{k−1}) ε²),

for LeJEPA in terms of the limit distribution and, as a lower bound in the minimax sense, for every other consistent
estimator. The leading constant tends to 1/((k − 1)ε²) as ρ → 1
and grows like 1/(2ρ²ε²) as ρ → 0. In the population bound of [1] the alignment gap is divided by 2ρ(1 − ρ). The
fluctuations of the alignment loss shrink at the same rate (1 − ρ) as its curvature, so no such factor enters the
leading constant.

For a field with parts of several degrees, the ERM is efficient for the larger model in which every degree part is a
parameter of its own; its asymptotic variance for the component along the sum, c Σ_k ‖v_k‖²/(4(ρ − ρᵏ)) / ‖v‖² with
c = 2(1 − ρ²)/ρ, is then above ‖v‖²/I_v by Cauchy-Schwarz unless only one degree is present.

*Proof of 2.* Write the class as h = Cᵀψ with ψ the (orthonormal) features, linear features first. The ERM is a
generalized eigenproblem Â C = Ŝ C Λ with Ĉᵀ Ŝ C = I, where Â is the empirical quadratic form of ℓ̃ on the centred
features and Ŝ their pooled empirical covariance. In the population, A = diag(0 on the linear block, 2(ρ − ρᵏ) on the
degree-k block) and S = I, so the linear block is the null space, with gap 2(ρ − ρ²) to the rest. With
Â = A + Δ_A and Ŝ = I + Δ_S, both O_P(n^{−1/2}), first-order perturbation of the null space gives the nonlinear
coefficients −A_nn⁻¹ (Δ_A)_{n,lin} Q + O_P(1/n). Since the population eigenvalue is 0, Δ_S does not enter at first
order: this is the sense in which the whitening constraint acts at second order. Let ṽ = v/‖v‖. Because
(Δ_A)_{n,lin} applied to the identity is half the empirical gradient, the component of the error along ṽ is
b = −ḡ_ṽ/(4(ρ − ρᵏ)) + o_P(n^{−1/2}), with ḡ_ṽ the empirical mean of g_ṽ = g_v/‖v‖. By Theorem 1,
Var g_ṽ = c² I_v/‖v‖², and by Theorem 2, 4(ρ − ρᵏ) = c I_v/‖v‖². The central limit theorem gives
√n b ⇒ N(0, ‖v‖²/I_v). ∎

### Theorem 4

Take the two-parameter class h_{a,θ} = a T_θ (a > 0, T_θ the flow of a γ-preserving field v) and the penalized
estimator (â, θ̂) that minimizes

    L̂(h) + λ Ŝ(h),  Ŝ = (S_n(h(x₁), …, h(x_n)) + S_n(h(x₁′), …, h(x_n′)))/2,

    S_n(y₁, …, y_n) = (1/M) Σ_u ∫ |φ̂_u(t) − e^{−t²/2}|² W(t) dt,  φ̂_u(t) = (1/n) Σᵢ e^{i t u·yᵢ},

over M fixed unit directions u with an even weight W ≥ 0 (the sliced Epps-Pulley statistic of SIGReg). The law of
a T_θ(x) is N(0, a²I) for every θ, so the population objective is a²P(θ) + λ S(a), where P(θ) = E‖T_θx − T_θx′‖²
differs from E ℓ̃ by a constant. Assume that a² · 2N(1 − ρ) + λ S(a) has a unique, nondegenerate minimizer a* ∈ (0, 1) (for small λ
the minimizer is the collapsed head a = 0). Put c = 2(1 − ρ²)/ρ and

    ι(y) = −(2a*/M) Σ_u (u·v(y)) ∫ W(t) (e^{−a*²t²/2} − e^{−t²/2}) t sin(t a* u·y) dt,
    r(y) = 2a*²(1 − ρ) y·v(y) + (λ/2) ι(y),  R_λ = r(x) + r(x′).

Then √n θ̂ ⇒ N(0, V_λ) with

    V_λ = (1/I_v) (1 + Var R_λ / (a*⁴ c² I_v)),

so V_λ ≥ 1/I_v, with equality if and only if r = 0 almost everywhere. The normalized loss ℓ̃ over the class T_θ,
which uses ρ, attains 1/I_v; Theorem 3 gives the same value for the whitened alignment loss over the product class,
which does not use ρ.

*Proof.* At θ = 0 the population objective has the minimizer (a*, 0), and its Hessian is block diagonal, with
a*²P″(0) = a*²c I_v in θ (Theorems 1 and 2 and the identity of Hessian and Fisher information in Theorem 3), since
P′(0) = 0 and S does not depend on θ. The empirical θ-gradient at (a*, 0) is a*² ḡᵘ + λ ∂_θ Ŝ, with
gᵘ = 2⟨x − x′, v − v′⟩ = g + 2(1 − ρ)(x·v + x′·v′) the derivative of the unnormalized loss. Split
φ̂_u − e^{−t²/2} = (φ̂_u − e^{−a*²t²/2}) + (e^{−a*²t²/2} − e^{−t²/2}). The population mean of ∂_θ φ̂_u vanishes
(the law does not move with θ), so the product of the two centred parts is O_P(1/n), and
∂_θ Ŝ = (1/n) Σᵢ (ι(xᵢ) + ι(xᵢ′))/2 + O_P(1/n). The θ-gradient is therefore the mean of
ζ = a*²gᵘ + (λ/2)(ι(x) + ι(x′)) = a*²g + R_λ, up to O_P(1/n). Each view has law γ for every θ, so
E[s R_λ] = ∂_θ E_θ R_λ = 0, and with g = c s (Theorem 1), Cov(g, R_λ) = 0. Hence
Var ζ = a*⁴c²I_v + Var R_λ and θ̂ = −ζ̄/(a*²c I_v) + o_P(n^{−1/2}). ∎

For directions spread uniformly over the sphere, rotation invariance gives ι(y) = μ(|y|) y·v(y) for a radial
function μ, so r(y) = (2a*²(1 − ρ) + (λ/2)μ(|y|)) y·v(y). A field with y·v ≡ 0, such as u, therefore loses nothing.
For other fields the penalty restores efficiency only if μ is constant, that is, if its first variation at
N(0, a*²I) is a quadratic function of y, as for a penalty on the second moment. The stationarity of a* matches the
two terms of r on average, not pointwise.

For v₂, the weight W(t) = e^{−t²/2} on [−4, 4] and 8 directions, the factor V_λ I_v is 1.081 (λ = 30), 1.099
(λ = 100) and 1.109 (λ = 10⁵) at ρ = 0.5, with values 1.124 at ρ = 0.2 and 1.132 at ρ = 0.9 for λ = 10⁵; 32
directions give the same values to these digits. The term (λ/2)ι is what separates them from the value 4/3 of the alignment loss with the scale
held fixed. The expansion assumes λ fixed as n grows. The remainder λ · O_P(1/n) is of the order of the leading term
once λ is of order √n, so nothing is said about weights that grow with n.

## Further proofs

Here v is a polynomial γ-preserving field whose flow T_θ exists for all times, without a part of degree 1. For v₂ and u
this holds.

**Theorem 1, differentiability in quadratic mean.** For φ on R^{2N} put
(U_θφ)(x, x′) = φ(T_{−θ}x, T_{−θ}x′)(det DT_{−θ}(x) det DT_{−θ}(x′))^{1/2}. This is a strongly continuous unitary group on
L²(R^{2N}), and √p_θ = U_θ√p₀. By the group property the derivative of √p_θ in θ at each point is U_θ(½ s_v√p₀), and
s_v√p₀ ∈ L² as s_v is a polynomial. So √p_θ − √p₀ = ∫₀^θ U_τ(½ s_v√p₀)dτ, and (√p_θ − √p₀)/θ → ½ s_v√p₀ in L². ∎

**Theorem 3, from the encoder to the parameter.** Let Q_θ be the best orthogonal alignment of f ∘ T_θ, f = Q₀(id + δ)
with ‖δ‖ small, and e(f, θ) = ⟨Q_θᵀ f ∘ T_θ − id, v⟩/‖v‖. With θ̂ = −⟨δ, v⟩/‖v‖²,

    e(f, θ) = ‖v‖(θ − θ̂) + O(θ² + |θ|‖δ‖).

*Proof.* As T_θ preserves γ, ‖T_θ − id − θv‖ ≤ ½θ²‖Dv v‖ and ‖v ∘ T_{−θ} − v‖ ≤ |θ|‖Dv v‖. Q_θ is the polar factor of
M(θ) = E[f(z)(T_{−θ}z)ᵀ], and M(θ) − M(0) = −θQ₀E[(z + δ)vᵀ] + O(θ²) = O(|θ|‖δ‖ + θ²), since E[zvᵀ] = 0. M(0) is close to an
orthogonal matrix, so Q_θ − Q₀ has the same order. Hence ‖v‖e(f, θ) = ⟨T_θ, v⟩ + ⟨δ, v ∘ T_{−θ}⟩ + O(|θ|‖δ‖ + θ²)
= θ‖v‖² + ⟨δ, v⟩ + O(|θ|‖δ‖ + θ²). ∎

For consistent encoders and θ = h/√n this gives √n e = −‖v‖(√n θ̂ − h) + o_P(1), under θ = 0 and by contiguity under h/√n.
The minimax theorem for θ̂ with the bounded loss min(‖v‖²t², K), and then K → ∞, gives the lower bound. In the attainment
part the additive constant of the encoder, which the loss and the constraint do not see, is chosen such that the pooled
output mean is 0. Attainment is a statement on the limit distribution; convergence of n E e² is not shown.

**Theorem 4, consistency and linear form.** Assume that T_θ is not linear for 0 < |θ| ≤ θ₀, that |T_θz| is bounded by a
polynomial in |z| uniformly in these θ, that W has a finite fourth moment, and minimize over a ≥ 0 and |θ| ≤ θ₀.
*Population.* P(θ) = 2N(1 − ρ) + 2 Σ_k (ρ − ρᵏ)E_k(T_θ) is larger than P(0) for θ ≠ 0, so (a*, 0) is the only minimizer. By
T_θ = id + θv + O(θ²), P′(0) = 0 and P″(0) = 4 Σ_k (ρ − ρᵏ)‖v_k‖² = cI_v. So the Hessian at (a*, 0) is diagonal with the entry
a*²cI_v in θ. *Consistency.* The empirical mean of |T_θx − T_θx′|² converges to P uniformly in θ, and the penalty to S(a)
uniformly for bounded a. As P ≥ P(0) > 0, â stays bounded, and (â, θ̂) → (a*, 0) almost surely. *Linear form.* The first two
derivatives of T_θz in θ are v(T_θz) and (Dv v)(T_θz), bounded by polynomials, so the empirical Hessian converges uniformly
near (a*, 0). The gradient is ζ̄ + O_P(1/n) in θ and O_P(n^{−1/2}) in a, and a Taylor expansion gives
θ̂ = −ζ̄/(a*²cI_v) + o_P(n^{−1/2}). ∎

## Scope

- The deformation preserves N(0, I_N); the world is the normal world of [1] with views coupled by the stationary
  Gaussian (OU) kernel of correlation ρ; N ≥ 2.
- Theorem 3 is local and asymptotic, around the identity deformation (θ = 0), with convergence in distribution. The
  limits as ρ → 1 and ρ → 0 are limits of the leading constant at fixed ρ; the asymptotics are not uniform in ρ, and
  non-asymptotic bounds are not given.
- The views are noiseless functions of the latents. As ρ → 1 the information comes from the shape of x′ − x at the
  scale √(1 − ρ²); at ρ = 1 the views coincide and carry none.
- The sample size is per direction. Over a large class, the ERM also pays an error of order 1/n in every other
  direction of the class.
- Theorems 1 to 3 are for the alignment loss under exact empirical whitening, as in Theorem 3 of [1]. Theorem 4 covers
  a fixed SIGReg weight for the two-parameter class a T_θ, with full-batch minimization; minibatch estimates of the
  penalty and larger classes are not covered.
- Deformations that change the marginal law are also identifiable from the marginal (for example by SIGReg). They are
  not treated here.
- The attainment in Theorem 3 is proved for classes that are finite-dimensional linear spans of fields of pure Hermite
  degree, and for fields v of pure degree.

## Simulations

Run from this folder with Python 3 and NumPy/SciPy; each script asserts its claims and prints `ok`.

- `sim/efficiency_general.py`: checks div v = z · v by finite differences for v₂ and u, the pointwise identity
  g_v = (2(1 − ρ²)/ρ) s_v, and the Fisher information formula by Monte Carlo (10⁶ pairs, within 5 %, for ρ = 0.1,
  0.6 and 0.95).
- `sim/erm2d_vs_lb.py`: N = 2, at θ = 0, the exact whitened ERM over the product class (a generalized eigenproblem) over all Hermite
  features of degree 1 to 3 (9 features per output), n = 20000, 150 repetitions (Monte Carlo standard error about
  12 %). The squared error along u, in the aligned frame, divided by ‖u‖²/(n I_u) = 1/(2nρ²): 1.11 (ρ = 0.2), 1.07 (0.5), 1.02 (0.8),
  1.14 (0.98), 1.01 (0.999). Also I_u/ρ² = 32 within 5 %. The lower bound itself is the cited theorem and is not
  tested numerically.
- `sim/sigreg_penalty_eff.py`: N = 2, v₂, ρ = 0.5, n = 4000, 400 repetitions, the penalized estimator of Theorem 4
  over the exact flow class (fourth-order Runge-Kutta, 8 steps) against the normalized loss: n Var θ̂ · I_v is 1.18
  against 1.05 (λ = 30) and 1.05 against 0.93 (λ = 100), with variance ratios 1.12 (bootstrap 90 % interval 1.07 to
  1.18) and 1.13 (1.06 to 1.21). A class x + θv that preserves the law only to first order is not used, since there
  the penalty pulls θ̂ towards 0 whatever the deformation.
- `sim/factor_quadrature.py`: the factor V_λ I_v of Theorem 4 for v₂ by quadrature, for 8 and 32 directions.
- `sim/sigreg_influence.py`: the factor V_λ I_v of Theorem 4 by Monte Carlo (4 · 10⁵ pairs) for ρ = 0.2, 0.5, 0.9 and
  λ from 30 to 10⁵, with a* from the closed form of S for N(0, a²I), and the value 4/3 without the penalty term.
- `sim/erm_rate.py`, `sim/asym_const.py`: N = 1 sanity checks of the same estimator over Hermite features of degree 1
  to 4, at θ = 0. The error decays like 1/n at every ρ (median and 90 % quantile), and the first-order constant,
  including the term of the pooled mean, matches the simulated n E err within 14 % (150 repetitions).

## Lean

`lean/FinIdent/Score.lean` (Lean 4, Mathlib), in any real inner product space:

- `hasDerivAt_loss`: `lossDeriv` is the derivative at t = 0 of the normalized loss ℓ̃ along h = x + t v,
  h′ = x′ + t v′.
- `hasDerivAt_logDensity`: `score` is the derivative at θ = 0 of the Gaussian pair log density at
  (x − θv, x′ − θv′) plus the Jacobian term −θ(x · v + x′ · v′), that is, of the deformed model to first order with
  div v = x · v.
- `lossDeriv_eq_score` (the algebra of Theorem 1): `lossDeriv = (2(1 − ρ²)/ρ) · score` for ρ ≠ 0 and ρ² ≠ 1. The
  γ-preserving condition enters through the Jacobian term in the definition of `score`.
- `fisher_of_score`: a pointwise identity g = c s gives ∫ g s = c ∫ s² for every measure; `fisher_closed_form`:
  4(ρ − ρ^{k+1}) n / (2(1 − ρ²)/ρ) = 2ρ²(1 − ρᵏ) n/(1 − ρ²); `fisher_examples`: the values 32ρ² and 6ρ²/(1 + ρ).
- `score_nonvacuous`: at ρ = 1/2 the score and the loss derivative take the nonzero values −2/3 and −2 at an explicit
  point of ℝ, so the algebraic identity is not between zeros and its hypotheses can hold.

`lean/FinIdent/Penalty.lean` checks Theorem 4 on an abstract probability space, with s the score and R the residual:

- `cov_zero_of_law_preserved`: if θ ↦ E_θ R is constant and the score identity d/dθ E_θ R = ∫ s R holds (classical,
  the hypothesis `ScoreIdentity`, [2, Section 7.2]), then ∫ s R = 0.
- `penalized_avar`: for an estimator that is asymptotically linear with influence −(a²c s + R)/(a²c I) (classical
  M-estimation, the hypothesis `AsymptoticVariance`, [2, Theorem 5.21]) and ∫ s R = 0, the asymptotic variance is
  1/I + ∫R²/(a⁴c²I²), with I = ∫ s². Lean computes the second moment of the influence function; that this is the
  asymptotic variance is the cited theorem.
- `penalized_avar_ge`, `penalized_avar_eq_iff`: it is at least 1/I, with equality iff R = 0 almost everywhere.
- `v2_ratio`: (24(1 − ρ)²(1 + ρ) + 4(1 − ρ)²(2 + 2ρ))/(24(1 − ρ)²(1 + ρ)) = 4/3, the value for v₂ without the penalty
  term.
- `penalized_nonvacuous`: on a one-point space s = 1, R = 0 satisfy the hypotheses, and R = s violates the
  orthogonality hypothesis.

`lean/FinIdent/Minimax.lean` checks the steps of Theorem 3 that follow from the classical asymptotics. The minimax theorem
itself is not stated in Lean: the hypothesis `MinimaxBound` is the inequality it gives for the risk.

- `component_lower_bound`, `component_sq`: if the parameter risk is at least 1/(n I) (the local asymptotic minimax
  theorem, the hypothesis `MinimaxBound`, [2, Theorem 8.11]), the component of the encoder error along v, which is
  −‖v‖ times the parameter error, has risk at least ‖v‖²/(n I).
- `attain_avar`: an estimator that is asymptotically linear with influence ‖v‖ s / I (hypothesis
  `AsymptoticVariance`) has asymptotic variance ‖v‖²/I.
- `sample_size_iff`, `one_sub_pow_eq`, `sample_const_tendsto_one`: with I_v = 2ρ²(1 − ρ^{k−1})‖v‖²/(1 − ρ²), the error
  ‖v‖²/(n I_v) equals ε² iff n = (1 − ρ²)/(2ρ²(1 − ρ^{k−1})ε²), and the constant tends to 1/(k − 1) as ρ → 1.
- `mixed_degree_ge`: for a field with parts of several degrees, c Σ_k ‖v_k‖²/(4(ρ − ρᵏ)) / ‖v‖² ≥ ‖v‖²/I_v
  (Cauchy-Schwarz).
- `minimax_nonvacuous`: n = 3 at ρ = 1/2, k = 2, ε = 1; two degrees give a strict inequality in `mixed_degree_ge`.

`lean/FinIdent/Attain.lean` checks the attainment step of Theorem 3 (proof of 2):

- `perturb_identity`: the nonlinear rows of Â C = Ŝ C Λ give C_n + D⁻¹ E_nl C_l = D⁻¹((F_nl C_l + (1 + F_nn) C_n) Λ
  − E_nn C_n), with Â = diag(0, D) + E and Ŝ = 1 + F.
- `perturb_bound`: if ‖E‖, ‖F‖ ≤ ε ≤ 1, ‖C_l‖ ≤ K and ‖C_n‖, ‖Λ‖ ≤ Kε (classical eigenvalue and eigenspace
  perturbation), then ‖C_n + D⁻¹ E_nl C_l‖ ≤ ‖D⁻¹‖(3K² + K)ε²: the whitening term enters only at second order.
- `half_gradient`, `quad_symm`: for a symmetric form Â the derivative of (c + te)ᵀÂ(c + te) at 0 is 2eᵀÂc, so the
  cross block applied to the identity is half the empirical gradient.
- `component_coeff`, `component_avar`, `regular_shift`: the component is −ḡ_ṽ/(4(ρ − ρᵏ)); from Var g_ṽ = c²I_v/‖v‖²
  and 4(ρ − ρᵏ) = cI_v/‖v‖² its variance is ‖v‖²/I_v, and the shift under local alternatives is ‖v‖ per unit of h.
- `sqrt_remainder_tendsto`: a remainder of size Bε_n² with ε_n ≤ M/√n vanishes after scaling by √n.
- `attain_nonvacuous`: an explicit 1 + 1 feature instance of the eigen-equation and the identity.

`lean/FinIdent/Hermite.lean` proves the Hermite decomposition of Theorem 2, for polynomial fields in N variables:

- `hermite_orthogonal`, `hermite_noise_kernel`, `hermiteN_pair`: the Hermite polynomials are orthogonal under the normal
  law, and E[He_a(z) He_b(z′)] = ρ^{|a|} a! if a = b and 0 otherwise.
- `loss_hermite`: E[|h(z) − h(z′)|² − (1 − ρ)(|h(z)|² + |h(z′)|²)] = 2 Σ_k (ρ − ρᵏ) E_k(h), with E_k the energy of h in
  degree k.
- `fisher_polynomial`, `fisher_pure`, `fisher_degree`: for polynomial fields with div v = z · v, the bilinear form
  E[s_v s_w] = (ρ/(2(1 − ρ²))) · 4 Σ_k (ρ − ρᵏ)⟨v_k, w_k⟩, and I_v = 2ρ²(1 − ρ^{k−1})‖v‖²/(1 − ρ²) for degree k. The proof
  integrates by parts and does not differentiate under the integral.
- `fisher_v2`, `fisher_u`: ‖v₂‖² = 3 and I = 6ρ²/(1 + ρ); ‖u‖² = 16 and I = 32ρ². The hypotheses hold for u
  (`fisher_nonvacuous`), and a constant field violates them (`not_preserving_const`).

`lean/FinIdent/PenaltyExp.lean` proves the expansion behind Theorem 4, for continuously differentiable fields with
div v = x · v that grow at most polynomially together with their derivative, and a finite weight measure with a finite
second moment. All statements about the flow T_θ assume that it is global and twice continuously differentiable:

- `law_invariant`: a T_θ(x) has the law N(0, a²I) for every θ, so the population penalty and E_θ[r(x) + r(x′)] do not
  depend on θ.
- `iota_formula`, `integral_abs_remS_le`, `grad_expansion`: for every n, the θ-gradient of L̂ + λŜ at (a, 0) is the sample
  mean of ζ = a²g + R_λ plus a remainder whose expected absolute value is at most C/n.
- `cov_zero`, `var_zeta`: g and the score are orthogonal to r(x) + r(x′) for every square integrable r, and
  E ζ² = a⁴c²I_v + E R_λ² with E ζ = 0.
- `penalized_variance`: for an estimator that is asymptotically linear with influence −ζ/(a²c I_v) (the hypothesis
  `AsymptoticVariance`), the asymptotic variance is 1/I_v + Var R_λ/(a⁴c²I_v²), with equality to 1/I_v iff r = 0 almost
  everywhere.
- `flow_nonvacuous`, `penalized_variance_nonvacuous`: the field u and its flow, and v₂ with a point mass as weight, meet the
  hypotheses, and for v₂ the variance is strictly larger than 1/I_v.

`lean/axioms.txt` lists the axioms of every named theorem: only `propext`, `Classical.choice` and `Quot.sound`.

## Not formalized

The flow and density facts that enter Theorem 1 (T_θ⁻¹x = x − θv(x) + O(θ²), log det DT_θ⁻¹ = −θ div v + O(θ²)); Theorem 2 for fields that are not polynomial; for Theorem 3, the local asymptotic minimax theorem, the classical inputs of the attainment step (Â − A and Ŝ − I of order n^{−1/2}
in probability, the eigenvalue and eigenspace perturbation bounds, the central limit theorem, Slutsky's lemma and
Le Cam's third lemma, all taken as hypotheses) and the first-order relation between the encoder error and the
parameter estimate; for Theorem 4, the step from the gradient expansion to the linear form of the estimator
(consistency of (â, θ̂), the block diagonal Hessian with the value a*²c I_v in θ, and that the fitted scale â has no
first-order effect on θ̂) and the moments behind `v2_ratio`.

## References

1. D. Klindt, Y. LeCun, R. Balestriero. When does LeJEPA learn a world model? arXiv:2605.26379, 2026.
2. A. W. van der Vaart. Asymptotic statistics. Cambridge University Press, 1998.
3. Q. Lyu, X. Fu. On finite-sample identifiability of contrastive learning-based nonlinear independent component
   analysis. ICML 2022, PMLR 162.
4. R. Turner, M. Sahani. A maximum-likelihood interpretation for slow feature analysis. Neural Computation, 2007.
