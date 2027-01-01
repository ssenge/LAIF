# The critical teacher temperature of DINO-type self-distillation

2026-12-13

In DINO-type self-distillation [1] a student head and a teacher head map two views of an input to distributions over
K prototypes, the teacher output is sharpened by a lower temperature τ_t < τ_s and centred, and the student is
trained by cross-entropy to match the teacher, with a stop-gradient on the teacher. Two collapse modes are reported
in [1]: a uniform output, and one prototype that takes all inputs. Sharpening counters the first and centering the
second. With τ_s = 0.1, [1] reports collapse to the uniform output for constant teacher temperatures above 0.06, but
not if the temperature starts from a smaller value and is increased during the first epochs; in practice it is warmed
up from 0.04 to 0.07. This folder gives the exact
collapse boundary in a model where it can be computed, a global analysis for two prototypes, and a hysteresis
for five or more prototypes: above the linear boundary a head that starts near uniform collapses, while a head that
was first trained at a lower teacher temperature stays non-uniform, with one or a few prototypes split off from the
rest. Related critical
points appear in [2], from a zero crossing of the loss Hessian of a passive Gaussian mixture probe on an evolving
encoder, and in [3], from a per-mode linear stability analysis of joint-embedding predictive training. Redundant
prototypes in trained DINO-type models (partial prototype collapse) are reported in [4], and centering is derived
from a constraint on the teacher distribution in [5].

The linear threshold τ_t = ρ₁ τ_s, independent of the teacher rate, is also derived in the public notes [7] (dated
from 2 December 2026, public since 17 December 2026). They add a stability condition that couples the centre
momentum m and the teacher momentum β, (1 − m)/(1 − β) > τ_s/τ_t − 1, with training runs on four image data sets;
that condition is not treated here. They also describe a hysteresis of the warm-up, attribute it to features whose
correlation ρ₁ grows during training, and leave open whether there is a window with two stable states. The window found
here arises with fixed features, from the head alone.

## Results

- **The boundary is a canonical correlation.** For a linear head on features with second moment Σ and cross-view
  moment R = E[z′zᵀ] (symmetric), the uniform state is linearly unstable if and only if

  τ_t < ρ₁ τ_s,  ρ₁ = λ_max(Σ^{−1/2} R Σ^{−1/2}),

  the largest eigenvalue of the normalized cross-view moment (the top canonical correlation of the two views when
  no negative eigenvalue is larger in modulus, as for augmentations that keep views positively correlated), for any
  number K ≥ 2 of prototypes. For whitened features the same
  holds with an EMA teacher of any rate. Without sharpening (τ_t = τ_s) the uniform state is never unstable, since
  ρ₁ ≤ 1.
- **Global dynamics for two prototypes.** For jointly Gaussian whitened views with ρ₁ < 1 and K = 2, the head flow is exactly
  ẇ = (2/τ_s)[(1/τ_t)φ(2|w|/τ_t) R w − (1/τ_s)φ(2|w|/τ_s) w], with φ(b) = E σ′(bG). If τ_t ≥ ρ₁ τ_s, every
  trajectory converges to the uniform state. If τ_t < ρ₁ τ_s and ρ₁ > ρ₂, the fixed
  points on the axis e₁ other than 0 are ±r* e₁, with r* the unique root of ρ₁ ψ(2r/τ_t) = ψ(2r/τ_s), ψ(b) = bφ(b), and every trajectory with
  w(0)·e₁ ≠ 0 converges to r* e₁ or −r* e₁, according to the sign of w(0)·e₁. Each further correlation ρ_j > τ_t/τ_s gives
  another pair of fixed points on the axis e_j, which attracts no such trajectory. The head uses only the most invariant direction e₁, even when several canonical
  correlations exceed τ_t/τ_s (here τ_t/τ_s = ρ₁ = 1 is excluded). With an EMA teacher the fixed points are the same, and r* e₁ is locally stable for
  every EMA rate.
- **Centering.** For features z = m + ξ with Cov ξ = I and E ξ′ξᵀ = R, without centering the mean direction
  m̂ = m/|m| is unstable as soon as (m̂ᵀRm̂ + |m|²)/(1 + |m|²) > τ_t/τ_s, which for every τ_t < τ_s holds once |m| is
  large enough: one prototype takes all inputs. Centering the teacher logits removes the |m|² term from the teacher
  side, and the boundary becomes τ_t < ρ̃₁τ_s with ρ̃₁ = λ_max((I + mmᵀ)^{−1/2} R (I + mmᵀ)^{−1/2}). If ρ₁ ≥ 0
  then ρ̃₁ ≤ ρ₁, and for ρ₁ > 0 equality holds iff m is orthogonal to some top eigenvector of R (for ρ₁ < 0 the
  inequality is reversed). If the student input is centred as well, the boundary is τ_t < ρ₁τ_s.
- **Real features.** For a randomly initialized ResNet-18 (seed 0, d = 512) on 4000 CIFAR-10 images with DINO-type
  augmentations, the in-sample estimate of ρ₁ is 0.772, so
  τ_t* = 0.0772 at τ_s = 0.1. A free linear head with K = 2 or K = 16 trained by the centred DINO loss on these frozen
  features (student and teacher inputs centred) leaves the uniform state at τ_t = 0.97 τ_t* and returns to it at
  τ_t = 1.03 τ_t*.
- **Hysteresis for K ≥ 5.** For an isotropic cross-view moment R = ρI and Gaussian whitened views, the head flow with
  an instantaneous teacher is the gradient flow Ẇ = (1/τ_s)∇Φ of

  Φ(W) = ρ F_{τ_t}(W) − F_{τ_s}(W),  F_τ(W) = τ E log Σ_k exp(w_k·g/τ),  g ∼ N(0, I).

  Its bifurcation at τ_t = ρτ_s is supercritical for K ≤ 4 and subcritical for K ≥ 5. Along the direction in which
  one prototype leaves the other K − 1, the fourth-order coefficient of Φ is proportional to
  (K − 1)(K² − 6K + 6)/K⁴, which is positive exactly for K ≥ 5. Hence for K ≥ 5 there are teacher temperatures
  τ_t > ρτ_s at which the uniform state is locally stable and also non-uniform heads W₀ with Φ(W₀) > Φ(0) exist.
  Since Φ does not decrease along the flow, no trajectory started from such a W₀ collapses: the boundary depends on
  the history of τ_t. On the one-dimensional family "one prototype leaves", such heads exist from ρτ_s/τ_t = 0.990
  (K = 8), 0.955 (K = 16), 0.905 (K = 64), 0.855 (K = 1024) and 0.830 (K = 65536), for ρ = 0.8. For a general R
  with a simple top eigenvalue the heads with all rows along e₁ form an invariant set, on which the flow is the same
  gradient flow with ρ = ρ₁.
- **Hysteresis in training.** For Gaussian views with ρ = (0.8, 0.5, 0.3, 0.1), online SGD on the DINO loss with an
  instantaneous teacher from a near-uniform start collapses at each of 1.02, 1.05, 1.1, 1.2 and 1.3 times τ_s ρ₁. After 3000 steps at τ_t = 0.5 τ_s ρ₁ the
  head stays non-uniform at 1.02 and 1.05 times τ_s ρ₁ for K = 16, and up to 1.1 times for K = 256. On the frozen
  CIFAR-10 features the cold start collapses at each of 1.03, 1.06, 1.1 and 1.2 times τ_s ρ₁, and the warm start
  stays non-uniform up to 1.06 times for K = 16 and at 1.2 times for K = 256. In the Gaussian runs the surviving head
  has one or two prototypes split off from the rest. The condition Φ(W₀) > Φ(0) is sufficient, not necessary: the
  split branch stays locally stable somewhat beyond the value c_K (for K = 16 at 1.05 > 1/0.955), up to the fold
  where it meets its saddle branch.
- **EMA teacher, any K.** For zero-mean views with E[z | z′] = ρz′ (for example Gaussian views with R = ρΣ), the
  linearization of the head flow with an instantaneous teacher at any equilibrium W* is a symmetric matrix H on the
  centred heads; for exchangeable zero-mean views this holds at the uniform state. With an EMA teacher of
  any rate η > 0, the linearization at (W*, W*) has exactly as many eigenvalues with positive real part as H has
  positive eigenvalues, no eigenvalue on the imaginary axis away from 0, and a semisimple zero eigenvalue exactly on
  ker H. So the EMA rate changes the stability of no equilibrium. For R = ρI and Gaussian views H = (1/τ_s)∇²Φ, so
  every local maximum of Φ that is nondegenerate up to rotations of the feature space stays locally stable. For
  K ≥ 5 and ρτ_s/τ_t in (c_K, 1) the maximum of Φ is attained at a non-uniform head (Φ is coercive on centred heads);
  if it is nondegenerate in this sense, a stable uniform state and a stable non-uniform head coexist for every EMA
  rate. In the
  Gaussian runs with EMA momentum 0.99 the windows match those of the instantaneous teacher: the cold start decays at
  each of 1.02, 1.05, 1.1 and 1.2 times τ_s ρ₁, and the warm start stays non-uniform at 1.02 and 1.05 times for
  K = 16 and up to 1.1 times for K = 256. With momentum 0.998 the head moves more slowly: for K = 16 the warm start
  at 1.2 times τ_s ρ₁ is still non-uniform after 8000 steps and has decayed to the uniform state after 40000.

## Setting

Two views z, z′ ∈ ℝ^d of the same input, with E z = E z′ = 0 (after centering), Σ = E zzᵀ = E z′z′ᵀ and
R = E z′zᵀ = E zz′ᵀ (symmetric augmentations). The head is W ∈ ℝ^{K×d}; the student output is
p_s(z) = softmax(Wz/τ_s) and the teacher output p_t(z′) = softmax((W̄z′ − c)/τ_t), with c the mean teacher logit.
The loss is L(W; W̄) = E[−Σ_k p_{t,k}(z′) log p_{s,k}(z)], the teacher W̄ is held fixed in the gradient, and the
head follows Ẇ = −∇_W L(W; W̄) with W̄ = W (instantaneous teacher) or W̄′ = η(W − W̄) (EMA teacher, rate η > 0).
Adding a common vector to all rows of W changes no output, so the uniform state is the set PW = 0, P = I − 11ᵀ/K.
Whitened means Σ = I. For K = 2 write w = (w₁ − w₂)/2; the sum w₁ + w₂ is constant along the flow, because the
gradient of the cross-entropy with respect to the logits sums to zero.

## Proofs

**Threshold.** The gradient is ∇_W L = (1/τ_s) E[(p_s(z) − p_t(z′)) zᵀ]. Near the uniform state,
p ≈ (1/K)(1 + P·logits), so

  Ẇ = (1/(K τ_s)) P (W̄ R/τ_t − W Σ/τ_s) + higher order.

With W̄ = W each row moves by the symmetric matrix A = R/τ_t − Σ/τ_s (Σ ≻ 0 assumed). A is congruent to
Σ^{−1/2}AΣ^{−1/2} = M/τ_t − I/τ_s with M = Σ^{−1/2}RΣ^{−1/2}, so by Sylvester's law of inertia A has a positive eigenvalue if and only if max_v vᵀRv/vᵀΣv > τ_t/τ_s, that is ρ₁ > τ_t/τ_s.
For whitened features and an EMA teacher, along an eigenvector of R with eigenvalue ρ the pair (w, w̄) obeys the
matrix [[−a/τ_s, aρ/τ_t], [η, −η]] with a = 1/(K τ_s); its trace is negative and its determinant is
aη(1/τ_s − ρ/τ_t), so the mode is unstable if and only if ρ > τ_t/τ_s, for every η > 0.

**Two prototypes.** For jointly Gaussian views with Cov z = Cov z′ = I, Gaussian integration by parts gives
E[z g(w·z′)] = R w E g′(w·z′) and E[z g(w·z)] = w E g′(w·z). The flow of w is ẇ = (1/τ_s) E[(σ(2w·z′/τ_t) −
σ(2w·z/τ_s)) z], and w·z, w·z′ ∼ N(0, |w|²), which gives the closed form above. Write w = r u with |u| = 1. Then

  u̇ = α(r)(R u − (uᵀRu) u),  ṙ = r (α(r) uᵀRu − β(r)),  α(r) = 2φ(2r/τ_t)/(τ_s τ_t),  β(r) = 2φ(2r/τ_s)/τ_s².

The direction follows the Rayleigh quotient flow with a positive speed α(r), so uᵀRu increases and u → ±e₁ whenever
u(0)·e₁ ≠ 0 and ρ₁ > ρ₂. On the radius, ṙ < 0 exactly when uᵀRu ψ(2r/τ_t) < ψ(2r/τ_s).

- φ is decreasing in b, so ψ(κb) ≤ κψ(b) for κ = τ_s/τ_t ≥ 1, with strict inequality for κ > 1. Hence
  uᵀRu ψ(2r/τ_t) ≤ ρ₁κψ(2r/τ_s), and for ρ₁κ ≤ 1 (excluding ρ₁ = κ = 1) the radius decreases strictly for all
  r > 0. For κ < 1 the same follows from ψ increasing (ψ′(b) = ∫σ′(u)γ(u/b)u²/b³ du > 0) and uᵀRu ≤ ρ₁ ≤ 1. The
  bound ṙ ≤ r(α(r)ρ₁ − β(r)) < 0 is autonomous, so every trajectory converges to the uniform state.
- For uniqueness, write ψ(eˣ) = ∫σ′(u) γ(u e^{−x}) du, with γ the standard normal density. This is the convolution
  in x of the density of Y = log|U| (U logistic), f_Y(y) = 2e^y σ′(e^y), with the kernel exp(−e^{2y}/2)/√(2π). The
  kernel is strictly log-concave. With u = e^y, (log f_Y)″ = −u(tanh(u/2) + (u/2) sech²(u/2)) < 0, so f_Y is
  log-concave. A convolution of log-concave functions is log-concave (the Prékopa theorem), so x ↦ log ψ(eˣ) is
  concave. It is real-analytic and not affine (its slope is 1 as x → −∞ and 0 as x → ∞), so its second derivative
  has only isolated zeros and the function is strictly concave. Hence ψ(κb)/ψ(b) is strictly decreasing in b for
  κ > 1.
- The ratio ρ₁ψ(κb)/ψ(b) runs from ρ₁κ (as b → 0, since ψ(b) ∼ b/4) to ρ₁ (as b → ∞, since ψ → 1/√(2π)). So for
  ρ₁κ > 1 > ρ₁ the radial equation on e₁ has exactly one positive root r*, attracting on (0, ∞), and the origin repels.
- The radius stays bounded: for large r, ṙ ≈ r(uᵀRu − 1)/(√(2π) τ_s r) < 0. Once uᵀRu > τ_t/τ_s, the origin repels.
- The radial equation is asymptotically autonomous as u → ±e₁, so r → r*.

**EMA teacher, two prototypes.** With W̄ ≠ W the closed form holds with the teacher term evaluated at w̄:
ẇ = (2/τ_s)[(1/τ_t)φ(2|w̄|/τ_t) R w̄ − (1/τ_s)φ(2|w|/τ_s) w]. Fixed points satisfy w = w̄, so they coincide with those
above. On the axis e₁ the linearization at r* is
[[−(2/τ_s)B′, (2/τ_s)ρ₁A′], [η, −η]], with A(r) = ψ(2r/τ_t)/2 and B(r) = ψ(2r/τ_s)/2. Its trace is negative, and
since r* is a down-crossing of ρ₁A − B its determinant η(2/τ_s)(B′ − ρ₁A′) is positive. In a transverse direction
with eigenvalue ρ_i of R the determinant is η(2/τ_s)(ρ₁ − ρ_i)A(r*)/r* > 0. So r* e₁ is locally stable for every η.

**EMA teacher, any K.** Let W* be an equilibrium; the EMA flow has the equilibria (W*, W*). On centred heads U, V
put A_s[U, V] = τ_s⁻² E[(Uz)ᵀ J_s (Vz)] and A_t[U, V] = (τ_s τ_t)⁻¹ E[(Uz)ᵀ J_t (Vz′)], with J = diag p − ppᵀ at the
student output p_s(W*z) and the teacher output p_t(W*z′). The form A_s is positive definite on centred heads (Σ ≻ 0
and p_s > 0), and A_t is symmetric under either condition. If E[z | z′] = ρz′, conditioning on z′ gives
A_t[U, V] = ρ(τ_s τ_t)⁻¹ E[(Uz′)ᵀ J_t (Vz′)]. At the uniform state J_t is constant and E zz′ᵀ = E z′zᵀ for
exchangeable views. In general A_t[U, V] − A_t[V, U] = (τ_s τ_t)⁻¹ E[(Uz)ᵀ (J_t(z′) − J_t(z)) (Vz′)] need not vanish,
for example for Gaussian views with an anisotropic R at an equilibrium whose rows span several eigendirections. With E z′ = 0 the centring term c
vanishes identically. The instantaneous flow has the Jacobian H = A_t − A_s. With an EMA teacher the perturbations
(x, y) of (W, W̄) obey x′ = −A_s x + A_t y, y′ = η(x − y); eliminating x = y + y′/η gives the damped system

  y″ + C y′ + K y = 0,  C = ηI + A_s ≻ 0,  K = −ηH.

For an eigenpair (λ, y), with m = |y|², c = y*Cy > 0 and k = y*Ky real, m λ² + c λ + k = 0. On the imaginary axis
the imaginary part gives ωc = 0, so ω = 0. A zero eigenvalue needs Ky = 0, and a Jordan chain Ky₁ = −Cy₀ would give
0 = y₀*Ky₁ = −y₀*Cy₀ < 0. For nonsingular K, deform C to μI along (1 − s)C + sμI: the matrix stays positive
definite, no root crosses the imaginary axis and none escapes, and at s = 1 the system splits along the eigenvectors
of K into λ² + μλ + κ = 0, which has a root with positive real part exactly when κ < 0. A singular K is reduced to
this case by the perturbation K + εΠ, Π the projection on ker K, which moves the semisimple zero eigenvalues into
the left half-plane. For R = ρI and Gaussian views, H = (1/τ_s)∇²Φ, and the kernel contains the tangent space of the
rotation orbit W ↦ WQ.

**Centering.** With z = m + ξ, Cov ξ = I and E ξ′ξᵀ = R, the second moments are I + mmᵀ and R + mmᵀ. Without
centering the linearization is Ẇ = (1/(K τ_s)) P W ((R + mmᵀ)/τ_t − (I + mmᵀ)/τ_s), whose quadratic form in the
direction m has the extra term |m|²(1/τ_t − 1/τ_s) > 0. With c the mean teacher logit, the teacher sees W̄ξ′, and the
matrix becomes R/τ_t − (I + mmᵀ)/τ_s, whose top generalized eigenvalue gives ρ̃₁. Since
vᵀRv/(|v|² + (m·v)²) ≤ vᵀRv/|v|² whenever vᵀRv ≥ 0, ρ₁ ≥ 0 gives ρ̃₁ ≤ ρ₁, and for ρ₁ > 0 equality needs a maximizer v with
m·v = 0 and Rv = ρ₁v. With centred student inputs the
student term is I/τ_s and the boundary is ρ₁.

**Gradient flow.** For R = ρI and Gaussian views, E[z | z′] = ρz′. With p_τ(x) = softmax(Wx/τ) the update of row k
is (1/τ_s)(E[p_{τ_t,k}(z′) z] − E[p_{τ_s,k}(z) z]) = (1/τ_s)(ρ E[p_{τ_t,k}(g) g] − E[p_{τ_s,k}(g) g]), and
∂F_τ/∂w_k = E[p_{τ,k}(g) g]. For a general R and rows w_k = v_k e₁, the outputs depend on z·e₁ and z′·e₁ only, and
E[z | z′·e₁] = ρ₁(z′·e₁)e₁, so every row stays on the line through e₁ and the flow is the scalar problem with ρ₁.

**Fourth-order coefficient.** The logits x = Wg are Gaussian with covariance C = WWᵀ, so F_τ(W) = τ f(C/τ²) with
f(C) = E log Σ_k e^{x_k}. Write log Σ_k e^{x_k} = log K + Σ_n κ_n(x)/n!, with κ_n(x) the cumulants of x_I for an index
I uniform on {1, …, K}. The odd terms have mean zero. For C1 = 0, E κ₂ = tr C/K and
E κ₄ = (3/K)Σ_i C_ii² − (3/K²)((tr C)² + 2‖C‖_F²), so

  f(C) = log K + tr C/(2K) + q(C)/8 + O(‖C‖³),  q(C) = (1/K)Σ_i C_ii² − ((tr C)² + 2‖C‖_F²)/K².

Then Φ = const + a tr C/(2K) + b q(C)/8 + O(‖C‖³) with a = ρ/τ_t − 1/τ_s and b = ρ/τ_t³ − 1/τ_s³, and b > 0 near
a = 0 for τ_t < τ_s. For C = vvᵀ with v the centred spike e₁ − 1/K, q(vvᵀ) = (1/K)Σ_i v_i⁴ − 3|v|⁴/K² = (K − 1)(K² − 6K + 6)/K⁴,
which is positive iff K ≥ 5. At a = 0 the spike family therefore
has Φ > Φ(0) for small amplitude, and by continuity in τ_t the same holds for ρτ_s/τ_t in an interval (c_K, 1).

*K ≤ 4.* Here q(C) < 0 for every covariance matrix C ≠ 0 with C1 = 0, so the bifurcation is supercritical in all
directions: for τ_t at or slightly above ρτ_s every non-uniform head near the uniform state has Φ < Φ(0). Indeed
Σ_{j≠i} C_ij = −C_ii and the Cauchy-Schwarz inequality give ‖C‖_F² ≥ (K/(K − 1))Σ_i C_ii², so it is enough that (K − 2K/(K − 1))Σ_i C_ii² < (tr C)². The factor is −2, 0
and 4/3 for K = 2, 3, 4. For K = 4, C ≼ (tr C)P gives C_ii ≤ (3/4)tr C and Σ_i C_ii² ≤ (3/4)(tr C)², with equality only
if every C_ii is 0 or (3/4)tr C, which is impossible as their sum is tr C. Heads far from the uniform state are not
excluded.

**No collapse from above.** Φ does not decrease along the flow, and Φ(W) ≤ (ρ − 1)E max_k (PWg)_k + ρτ_t log K
with E max_k (PWg)_k ≥ c‖PW‖ for some c > 0, so Φ → −∞ as ‖PW‖ → ∞ for ρ < 1. A trajectory with Φ(W₀) > Φ(0) is
therefore bounded, and Φ stays at least Φ(W₀) > Φ(0) on it, so its distance to the uniform set stays bounded below.
Its ω-limit set is a nonempty compact set of critical points with Φ ≥ Φ(W₀) (LaSalle invariance principle).

## Scope

- The analysis is for a linear head on features held fixed. In [1] the head is a weight-normalized layer behind an
  MLP and the backbone trains jointly, so the canonical correlation of the features at initialization gives a
  prediction of the collapse onset, not of the full training run. The value 0.0772 measured here for a random
  ResNet-18 on CIFAR-10 is an in-sample estimate, biased upward at this sample size (the head is trained on the same
  sample, so the 0.97/1.03 check tests the linearization on that sample). The largest constant
  temperature without collapse reported in [1] for ImageNet is 0.06; the settings differ in data, network and training,
  and no relation is claimed.
- The cross-view moment is assumed symmetric (symmetric augmentations). For an asymmetric moment C the boundary is
  governed by the eigenvalues of C itself and in general differs from the formula with the symmetrized moment.
- The threshold for any K and the centering statement are linear (local) results; the threshold itself needs only
  second moments, which is why it holds on the non-Gaussian real features. The global statements need Gaussian views
  and K = 2. The hysteresis statement needs Gaussian views and an isotropic R for an open set of starts; for a
  general R it covers starts with all rows along e₁, and the training runs cover generic starts. The onset values
  c_K are computed on the one-dimensional spike family, so they bound the hysteresis window from one side only. The
  gradient-flow structure and the no-collapse statement need an instantaneous teacher. With an EMA teacher the
  stability of each equilibrium is covered for every rate, not the basins of attraction and not the global
  convergence. The EMA statement for any K needs zero-mean views with E[z | z′] = ρz′ (or the uniform state); for
  other views the matrix A_t can be non-symmetric at non-uniform equilibria and the eigenvalue count is not covered.

## Simulations

- `k2_flow.py`: the closed form against a Monte Carlo estimate of the DINO update (2 × 10⁶ samples, d = 3); the
  monotonicity of ψ(κb)/ψ(b) on b ∈ [10⁻³, 10³] for κ from 1.01 to 30; and the flow from random initial points of
  three scales for τ_t from 0.03 to 0.12 with ρ = (0.7, 0.5, 0.2) and τ_s = 0.1. Below 0.07 every run ends at ±r* e₁
  with r* from the root equation, above it at the uniform state.
- `real_features.py`: random ResNet-18 features of 4000 CIFAR-10 images, 4 augmented views each (random resized crop
  with scale 0.2 to 1, flip, colour jitter, grayscale), the top canonical correlations (0.772, 0.713, 0.694, ...), and
  a free linear head with a centred teacher trained by SGD for τ_t from 0.5 to 1.3 times τ_s ρ₁ (two seeds each). It
  asserts growth below the boundary and decay above it. Set `CIFAR_DIR` to the folder that holds
  `cifar-10-batches-py`.
- `spike.py`: Φ − Φ(0) on the spike family by quadrature, the smallest ρτ_s/τ_t (grid 0.005) at which it is
  positive, for K from 2 to 65536; asserts that it is never positive below the threshold for K ≤ 4.
- `hysteresis.py`, `hysteresis_real.py`: cold and warm starts of online SGD on the DINO loss (batch 4096 Gaussian
  samples, or 512 view pairs of the frozen features, 6000 steps at the target τ_t), with asserts on collapse of the
  cold start and survival of the warm start.
- `hysteresis_ema.py`: the same Gaussian runs with an EMA teacher, momentum 0.99 and 0.998 per step (8000 steps at
  the target τ_t, 14000 for the cold start, warm phase 6000 steps), with asserts on decay of the cold start and
  survival of the warm start, and (with `SLOW=1`) the decay of the slow warm head over 40000 steps; and
  the eigenvalue count of y″ + Cy′ + Ky = 0 against the negative eigenvalues of K on 300 random instances (n = 6).

## Lean

`lean/DinoTemp/Threshold.lean` (Lean 4, Mathlib rev d875a8de) checks the algebra of the threshold and of the
two-prototype analysis:

- `mode_unstable_iff`, `ema_det_neg_iff`: the per-mode growth rate (1/(K τ_s))(ρ/τ_t − 1/τ_s) is positive, and the
  determinant aη(1/τ_s − ρ/τ_t) of the EMA mode matrix is negative, if and only if τ_t < ρ τ_s (any η > 0).
- `psi_scale_le`: for φ antitone on [0, ∞), ψ(b) = bφ(b) satisfies ψ(κb) ≤ κψ(b) for κ ≥ 1.
- `radial_neg`: for ρκ ≤ 1 and a Rayleigh quotient q ≤ ρ, the radial drift q ψ(κb) − ψ(b) is nonpositive.
- `root_unique`: if b ↦ g(κb)/g(b) is strictly decreasing on (0, ∞), then ρ g(κb) = g(b) has at most one positive
  root.
- `threshold_nonvacuous`, `psi_nonvacuous`, `radial_nonvacuous`, `root_nonvacuous`: the boundary at τ_s = 0.1, ρ = 0.772 separates
  τ_t = 0.07 from τ_t = 0.08; φ(b) = 1/(1 + b) is antitone with a strict inequality at b = 1, κ = 2; and
  the radial drift is strictly negative for q = ρ = 1/2, κ = 3/2, ψ(κb) = 3/4, ψ(b) = 1/2; and
  g(b) = b/(1 + b) with κ = 2 has a strictly decreasing ratio and the root b = 1/2 at ρ = 2/3.

`lean/DinoTemp/ThresholdMatrix.lean` checks the threshold for any K in matrix form, for the linearized flow
W′ = P W A with P = I − 11ᵀ/K and A = R/τ_t − Σ/τ_s symmetric:

- `pos_eigen_of_pos_form`: a symmetric matrix whose quadratic form takes a positive value has an eigenvector with a
  positive eigenvalue (from the spectral theorem).
- `uniform_unstable_iff`: for K ≥ 2, W ↦ P W A has an eigenvector with a positive eigenvalue if and only if
  vᵀAv > 0 for some v.
- `threshold_form_iff`: for τ_t, τ_s > 0, vᵀAv > 0 if and only if vᵀRv > (τ_t/τ_s) vᵀΣv; so the uniform state is
  linearly unstable exactly when some ratio vᵀRv/vᵀΣv exceeds τ_t/τ_s.
- `threshold_matrix_nonvacuous`: A = (1) satisfies the condition and A = (−1) does not.

`lean/DinoTemp/Hysteresis.lean` checks the algebra of the hysteresis statement:

- `spike_q`: along the spike, (1/K)Σv_i⁴ − 3|v|⁴/K² = (K − 1)(K² − 6K + 6)/K⁴.
- `spike_q_pos_iff`: for a natural number K ≥ 2 this is positive iff K ≥ 5.
- `no_collapse_of_lyapunov`: a start strictly above the supremum of Φ on a set U never enters U along a trajectory on
  which Φ does not decrease.
- `spike_nonvacuous`, `lyapunov_nonvacuous`: K = 4 gives a negative and K = 8 a positive coefficient; a constant
  trajectory satisfies the hypotheses of `no_collapse_of_lyapunov`.

`lean/DinoTemp/Ema.lean` and `lean/DinoTemp/EmaMatrix.lean` check the EMA statement for any K, for complex
matrices A_s (the student form) and A_t (the teacher form):

- `ema_eig_iff`: (x, y) is an eigenvector of the EMA linearization x′ = −A_s x + A_t y, y′ = η(x − y) with eigenvalue
  l if and only if x = ((η + l)/η) y and l²y + l(ηy + A_s y) + η(A_s − A_t)y = 0.
- `damped_eig_re_neg`, `ema_eig_re_neg`: if A_s and A_s − A_t are positive semidefinite (H = A_t − A_s negative
  semidefinite) and η > 0, every eigenvalue of the EMA linearization is 0 or has negative real part.
- `damped_zero_semisimple`: for A_s positive definite and A_s − A_t Hermitian, the eigenvalue 0 has no Jordan chain.
- `ema_unstable`: if A_s − A_t takes a negative value, the EMA linearization has an eigenvalue with positive real
  part, for every η > 0, assuming the classical instability theorem for fully damped systems (`DampedInstability`,
  the Kelvin-Tait-Chetaev theorem [6]).
- `damped_root_re_neg`, `damped_no_imag_root`, `decoupled_unstable_iff`: the scalar steps (nonzero roots of
  mλ² + cλ + k with m, c > 0, k ≥ 0 have negative real part; no root on the imaginary axis away from 0; λ² + μλ + κ
  has a root of positive real part iff κ < 0).
- `ema_nonvacuous`, `dampedInstability_unit`, `damped_nonvacuous`, `decoupled_nonvacuous`: an explicit eigenvector
  (A_s = 1, A_t = 0, η = 1, eigenvalue −1) satisfies the hypotheses; `DampedInstability` holds in dimension one, so the
  assumed statement is consistent; both sides of `decoupled_unstable_iff` occur.

`lean/DinoTemp/Symm.lean` checks the symmetry of the teacher form A_t[U, V] = E[(Uz)ᵀ J_t (Vz′)]:

- `teacher_form_eq`: if E[z | z′] = ρz′ (coordinatewise, for a σ-algebra for which z′ and J_t are measurable), then
  A_t[U, V] = ρ E[(Uz′)ᵀ J_t (Vz′)] (pull-out property of the conditional expectation, `integral_mul_of_condExp`).
- `teacher_form_symm`: for symmetric J_t this gives A_t[U, V] = A_t[V, U].
- `teacher_symm_nonvacuous`: the conditional-mean hypothesis holds on a one-point space with z = z′, ρ = 1.

`lean/DinoTemp/Linearize.lean` checks the linearization, the threshold for any K ≥ 2 and the centering statement, for
views with finite second moments on any probability space:

- `softmax_deriv`, `grad_formula`: the derivative of the softmax and the gradient
  (1/τ_s) E[(softmax(Wz/τ_s) − q) zᵀ] of the cross-entropy.
- `head_linearization`: at every uniform head the head flow has the derivative U ↦ (1/(Kτ_s)) P U (R/τ_t − Σ/τ_s).
- `uniform_unstable_iff`, `uniform_stable_iff`: for Σ positive definite, R symmetric and
  ρ₁ = sup_v vᵀRv/vᵀΣv, this derivative has a positive eigenvalue on centred heads iff τ_t < ρ₁τ_s, and only negative ones
  iff τ_t > ρ₁τ_s.
- `mean_direction_unstable`, `centred_teacher_threshold`: the instability of the mean direction without centering, and
  the boundary ρ̃₁τ_s with a centred teacher.
- `pencil_le_of_nonneg`, `pencil_le_fails`: ρ̃₁ ≤ ρ₁ for ρ₁ ≥ 0, and an example with ρ₁ < 0 where it fails.
- `threshold_instance`, `grad_instance`, `centering_instance`: the hypotheses hold in explicit examples.

`lean/DinoTemp/TwoProto.lean` checks the global dynamics for two prototypes, written in w:

- `stein_views`, `flow_closed_form`: Gaussian integration by parts for both views and the closed form of the flow.
- `phi_strictAntiOn`, `psi_strictMono`, `tendsto_psi_div`, `tendsto_psi_atTop`: φ decreases, ψ increases, ψ(b)/b → 1/4 at
  0 and ψ → 1/√(2π) at infinity.
- `ratio_strictAnti`: ψ(κb)/ψ(b) is strictly decreasing for κ > 1. The proof uses a two-point correlation inequality in
  place of the convolution argument above.
- `fixed_point_unique`, `no_fixed_point`: for ρ₁ < 1 the root r* exists and is unique iff τ_t < ρ₁τ_s.
- `collapse`: for ρ₁ < 1 and τ_t ≥ ρ₁τ_s every solution converges to 0.
- `converge_nonzero`: for τ_t < ρ₁τ_s and a simple top eigenvalue ρ₁ < 1, every solution with w(0)·e₁ ≠ 0 converges to
  r* e₁ or −r* e₁, according to the sign of w(0)·e₁.
- `no_root_at_one`, `views_nonvacuous`, `flow_nonvacuous`, `collapse_nonvacuous`: ρ₁ < 1 is needed, and the hypotheses
  hold in examples.

`lean/DinoTemp/GradFlow.lean` checks the hysteresis statement for Gaussian views with R = ρI, d ≥ 1:

- `F_grad`, `flow_is_gradient`: F_τ is continuously differentiable and the head flow is (1/τ_s)∇Φ.
- `Phi_mono`, `Phi_coercive`: Φ does not decrease along solutions, and Φ → −∞ as ‖PW‖ → ∞ for ρ < 1.
- `spike_fourth`: the fourth-order expansion of F_τ along the spike, with the coefficient (K − 1)(K² − 6K + 6)/K⁴ and a
  remainder of order six.
- `hysteresis`: for K ≥ 5 and 0 < ρ < 1 there is ε > 0 such that for every τ_t in (ρτ_s, ρτ_s + ε) some head W₀ has
  Φ(W₀) > Φ(0), and every solution from W₀ keeps a positive distance from all uniform heads. `no_collapse` gives the
  same for every start with Φ(W₀) > Φ(0).
- `hysteresis_nonvacuous`: for K = 5 and ρ = 4/5 such solutions exist throughout the window.

`lean/DinoTemp/Rest.lean` connects these statements and adds the exact count:

- `two_proto_reduction`: for Gaussian whitened views and K = 2, along the head flow w₁ + w₂ is constant and (w₁ − w₂)/2
  solves the flow of w.
- `ema_k2_stable`: for τ_t < ρ₁τ_s and a simple top eigenvalue ρ₁ < 1, the derivative of the EMA flow of (w, w̄) at
  (r* e₁, r* e₁) has only eigenvalues with negative real part, for every EMA rate.
- `forms_are_derivatives`: at every head and for all views with finite second moments, A_s and A_t are the derivatives of
  the flow, with and without the EMA teacher.
- `ema_count`, `ema_block_count`: the number of eigenvalues with positive real part, with multiplicity, equals the number
  of negative eigenvalues of A_s − A_t. `dampedInstability` proves the classical theorem assumed in `ema_unstable`.
- `rank_one_invariant`: for any R and a unit eigenvector e₁, the heads with rows v_k e₁ stay in this form, and the flow on
  them is the gradient flow of the isotropic case with ρ = ρ₁.
- `pencil_eq_iff`: for ρ₁ > 0, ρ̃₁ = ρ₁ exactly when m is orthogonal to some top eigenvector of R.
- `instance_nonvacuous`, `forms_nonvacuous`, `ema_count_nonvacuous` and `pencil_eq_nonvacuous` give examples.

`lean/axioms.txt` lists the axioms of the main theorems: only `propext`, `Classical.choice` and `Quot.sound`. No classical
theorem is assumed without proof. The convergence statements are about given
solutions; global existence of solutions is not formalized.

Not formalized (Claim): the coexistence of stable states for every
EMA rate; the expansion of F_τ beyond the spike, the bifurcation type for K ≤ 4 and the values c_K; the convergence to critical points; the reversed inequality for ρ₁ < 0; that the condition for the mean direction holds for every τ_t < τ_s once |m| is large;
and, for the hysteresis, that a near-uniform start collapses (Lean gives the linear stability of the uniform state).

## References

1. M. Caron, H. Touvron, I. Misra, H. Jégou, J. Mairal, P. Bojanowski, A. Joulin. Emerging properties in
   self-supervised vision transformers. ICCV 2021, arXiv:2104.14294.
2. F. Yang. Feature lottery? A bifurcation theory of concept emergence. arXiv:2605.24057, 2026.
3. J. L. De Melo Costa, S. W. Ahn, F. Popineau, A. Rimmel, B.-L. Doan. Drive vs. decay: on the training dynamics of
   joint-embedding predictive architectures. arXiv:2610.02344, 2026.
4. H. Govindarajan, P. Sidén, J. Roll, F. Lindsten. On partial prototype collapse in the DINO family of self-supervised
   methods. arXiv:2410.14060, 2024.
5. J. Kittler, S. Atito, M. Awais. Information theoretic underpinning of self-supervised learning by clustering.
   arXiv:2605.11870, 2026.
6. E. E. Zajac. The Kelvin-Tait-Chetaev theorem and extensions. Journal of the Astronautical Sciences, 1964.
7. Dutta-06. ijcai-2027: theory notes on centring and sharpening in DINO as a feedback loop.
   https://github.com/Dutta-06/ijcai-2027, 2026.
