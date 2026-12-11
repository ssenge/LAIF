# Finite-sample identifiability of LeJEPA under measure-preserving deformations

2026-12-11

In the normal world of [1], latents z ∼ N(0, I_N) come in pairs (z, z′) with z′ = ρz + √(1 − ρ²) ξ, ξ ∼ N(0, I_N)
independent, ρ ∈ (0, 1). An encoder trained with the LeJEPA alignment loss under whitening recovers z up to an
orthogonal map Q, and Theorem 3 of [1] makes this stable: an alignment gap δ and a whitening error ε give
E‖h(z) − Qz‖² ≤ D + (ε + D)² with D = δ/(2ρ(1 − ρ)). The result is stated at the population level, and how the error
scales with the sample size is left open in [1] (Section 7).

This folder answers that question for deformations that preserve the latent law. The observation is x = T(z) with T a
smooth map that pushes N(0, I_N) to itself. Such a T is invisible to the marginal law of x and to any whitening or
SIGReg term: only the pairing between the views carries information about it. For deformations near the identity
the folder gives the exact Fisher information, shows that the LeJEPA estimator attains it, and so gives the sharp
sample complexity as a function of ρ.

- **Theorem 1 (score identity).** Along every field v with div v = z · v (the fields whose flows preserve N(0, I_N)),
  the derivative of the LeJEPA alignment loss is a fixed multiple, 2(1 − ρ²)/ρ, of the score of the pair likelihood.
- **Theorem 2 (Fisher information).** For such a field of pure Hermite degree k, one pair of views carries Fisher
  information I_v = 2ρ²(1 − ρ^{k−1}) ‖v‖²/(1 − ρ²) about the deformation. It tends to (k − 1)‖v‖² as ρ → 1 and behaves
  like 2ρ²‖v‖² as ρ → 0.
- **Theorem 3 (efficiency).** No regular estimator recovers the deformation along v with asymptotic error below 1/(n I_v),
  and the whitened LeJEPA estimator attains this bound. The sample size for error ε² along v is therefore
  (1 − ρ²)/(2ρ²(1 − ρ^{k−1})‖v‖² ε²) up to a factor 1 + o(1), for every estimator. It stays bounded as the two views
  become equal (ρ → 1), although the factor 1/(1 − ρ) of the population bound grows without limit there.

Status: Claim, checked numerically (section Simulations). The scope is stated in section Scope.

## Setting

Write γ for the law N(0, I_N) and ‖v‖² = E‖v(z)‖² for a field v: R^N → R^N. A field is γ-preserving if
div v(z) = z · v(z) for all z; then its flow T_θ maps γ to itself for every θ, and E v(z) = 0. There is no nonzero such
field for N = 1 (the equation v′ = zv has no square-integrable solution), so N ≥ 2 throughout. For any smooth ψ and
any antisymmetric matrix A, v = A∇ψ − ψAz is γ-preserving. Two examples in N = 2 with J the rotation by π/2:

    ψ = z₁:            v₂(z) = (z₁z₂, 1 − z₁²),        pure Hermite degree 2, ‖v₂‖² = 3,
    ψ = −(|z|² − 2):   u(z) = (|z|² − 4) J z,          pure Hermite degree 3, ‖u‖² = 16.

The flow of u rotates each circle |z| = r by an angle proportional to r² − 4; no orthogonal map undoes it.

The observation model is x = T_θ(z), x′ = T_θ(z′), with T_θ the flow of a field v and θ near 0. The encoder f is
trained on n pairs (xᵢ, xᵢ′) by the LeJEPA alignment loss

    L̂(f) = (1/n) Σᵢ ‖f(xᵢ) − f(xᵢ′)‖²

under the constraint that the 2n outputs f(xᵢ), f(xᵢ′), centred, have identity empirical covariance. Under this
constraint L̂ differs from the normalized loss
ℓ̃(h) = ‖h − h′‖² − (1 − ρ)(‖h‖² + ‖h′‖²) only by a constant, so both have the same minimizers, and the estimator does not
need to know ρ. For a mean-zero encoder, E ℓ̃(h) = 2 Σ_k (ρ − ρᵏ) E_k(h), with E_k the energy of h in Hermite degree k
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
E_θ[g_v] = ∂/∂t E ℓ̃(h_t ∘ T_θ) at t = 0, with h_t = id + t v. The composite is z + θw + tv + O(θ² + |θt|), whose
nonlinear part is θw + tv up to second order, while its linear part has no effect on E ℓ̃. With
E ℓ̃(h) = 2 Σ_k (ρ − ρᵏ) E_k(h) the mixed derivative is H_{vw}. Since g_v = c s_v with c = 2(1 − ρ²)/ρ, the left side is
c I_{vw}. ∎

### Theorem 3

Let T_θ, θ ∈ R^p, be the flow of Σ_j θ_j v_j with linearly independent γ-preserving fields v_j, and let the error of an
encoder f be measured after the best orthogonal alignment, E‖f(T_θ(z)) − Qz‖².

1. (Lower bound.) The pair model is smooth in θ with Fisher information I (Theorem 2), so by the local asymptotic minimax
   theorem every estimator of θ has local asymptotic risk at least I⁻¹ at θ = 0 [2, Theorem 8.11]. Along a single field
   v this is 1/(n I_v) for the error in the direction of v.
2. (Attainment.) Let the encoder class be smooth in its parameters, contain the identity, and have a tangent space at the
   identity that is spanned by fields of pure Hermite degree and contains v. If the whitened ERM is consistent, then
   under the usual regularity conditions for M-estimators [2, Theorem 5.23] its error along v satisfies
   n E(error along v) → H_vv⁻² Var(g_v) = 1/I_v. The degree blocks of the curvature are multiples of the identity, so
   the other directions of the class do not affect the component along v.

The sharp sample size for error ε² along a pure degree-k field is therefore

    n ≈ (1 − ρ²) / (2ρ²(1 − ρ^{k−1}) ‖v‖² ε²),

which tends to 1/((k − 1)‖v‖² ε²) as ρ → 1 and grows like 1/(2ρ²‖v‖² ε²) as ρ → 0, for LeJEPA and for every other
regular estimator. In the population bound of [1] the alignment gap is divided by 2ρ(1 − ρ). The fluctuations of the
alignment loss shrink at the same rate (1 − ρ) as its curvature, so no such factor enters the sample size.

*Proof of 2.* The ERM is an M-estimator for ℓ̃ on the whitened set. Its first-order expansion is
θ̂ = −H⁻¹ ḡ + o_P(n^{−1/2}), with ḡ the empirical mean of the gradient of ℓ̃ at the identity. The curvature H is the
Hessian of E ℓ̃, which is 4(ρ − ρᵏ) times the identity on the degree-k block of the tangent space. The whitening
constraint acts at second order in these directions, since E v = 0 and v is orthogonal to the linear fields. By
Theorem 1, g_v = c s_v, so Var(g_v) = c² I_v and H_vv = c I_v. ∎

## Scope

- The deformation preserves N(0, I_N); the world is the normal world of [1] with views coupled by the stationary
  Gaussian (OU) kernel of correlation ρ; N ≥ 2.
- Theorem 3 is local and asymptotic, around the identity deformation (θ = 0). The rate holds for n → ∞ at fixed ρ,
  with the constants of Theorem 2. Non-asymptotic bounds are not given.
- The estimator is the alignment loss under exact empirical whitening, as in Theorem 3 of [1]. With a finite SIGReg
  weight instead of the constraint, the statements are not covered.
- Deformations that change the marginal law are also identifiable from the marginal (for example by SIGReg). They are
  not treated here.
- Theorem 3 assumes the standard regularity conditions of M-estimation (consistency, smoothness of the class,
  interchange of derivative and expectation) and a tangent space spanned by fields of pure Hermite degree.

## Simulations

Run from this folder with Python 3 and NumPy/SciPy; each script asserts its claims and prints `ok`.

- `sim/efficiency_general.py`: checks div v = z · v by finite differences for v₂ and u, the pointwise identity
  g_v = (2(1 − ρ²)/ρ) s_v, and the Fisher information formula by Monte Carlo (10⁶ pairs, within 5 %, for ρ = 0.1,
  0.6 and 0.95).
- `sim/erm2d_vs_lb.py`: N = 2, the exact whitened ERM (a generalized eigenproblem) over all Hermite features of degree 1
  to 3 (9 features per output), n = 20000, 150 repetitions. The error along u divided by the bound 1/(n I_u):
  1.11 (ρ = 0.2), 1.07 (0.5), 1.02 (0.8), 1.14 (0.98), 1.01 (0.999). Also I_u/ρ² = 32 within 5 %.
- `sim/erm_rate.py`, `sim/asym_const.py`: N = 1 sanity checks of the same estimator over Hermite features of degree 1
  to 4. The error decays like 1/n at every ρ (median and 90 % quantile). The constant of the first-order expansion
  matches the simulated n E err within 21 %.

## Not formalized

Theorems 1 to 3 (Claims, checked numerically).

## References

1. D. Klindt, Y. LeCun, R. Balestriero. When does LeJEPA learn a world model? arXiv:2605.26379, 2026.
2. A. W. van der Vaart. Asymptotic statistics. Cambridge University Press, 1998.
