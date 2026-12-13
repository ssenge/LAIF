# The critical teacher temperature of DINO-type self-distillation

2026-12-13

In DINO-type self-distillation [1] a student head and a teacher head map two views of an input to distributions over
K prototypes, the teacher output is sharpened by a lower temperature τ_t < τ_s and centred, and the student is
trained by cross-entropy to match the teacher, with a stop-gradient on the teacher. Two collapse modes are reported
in [1]: a uniform output, and one prototype that takes all inputs. Sharpening counters the first and centering the
second. With τ_s = 0.1 the teacher temperature in [1] is warmed up from 0.04 to 0.07, and higher values are
reported as unstable. This folder gives the exact
collapse boundary in a model where it can be computed, and a global analysis for two prototypes. Related critical
points appear in [2], from a zero crossing of the loss Hessian of a passive Gaussian mixture probe on an evolving
encoder, and in [3], from a per-mode linear stability analysis of joint-embedding predictive training.

## Results

- **The boundary is a canonical correlation.** For a linear head on features with second moment Σ and cross-view
  moment R = E[z′zᵀ] (symmetric), the uniform state is linearly unstable if and only if

  τ_t < ρ₁ τ_s,  ρ₁ = λ_max(Σ^{−1/2} R Σ^{−1/2}),

  the largest eigenvalue of the normalized cross-view moment (the top canonical correlation of the two views when
  no negative eigenvalue is larger in modulus, as for augmentations that keep views positively correlated), for any
  number K of prototypes. For whitened features the same
  holds with an EMA teacher of any rate. Without sharpening (τ_t = τ_s) the uniform state is never unstable, since
  ρ₁ ≤ 1.
- **Global dynamics for two prototypes.** For jointly Gaussian whitened views with ρ₁ < 1 and K = 2, the head flow is exactly
  ẇ = (2/τ_s)[(1/τ_t)φ(2|w|/τ_t) R w − (1/τ_s)φ(2|w|/τ_s) w], with φ(b) = E σ′(bG). If τ_t ≥ ρ₁ τ_s, every
  trajectory converges to the uniform state. If τ_t < ρ₁ τ_s and ρ₁ > ρ₂, there is a unique non-collapsed fixed
  point ±r* e₁, with r* the unique root of ρ₁ ψ(2r/τ_t) = ψ(2r/τ_s), ψ(b) = bφ(b), and every trajectory with
  w(0)·e₁ ≠ 0 converges to it. The head uses only the most invariant direction e₁, even when several canonical
  correlations exceed τ_t/τ_s (here τ_t/τ_s = ρ₁ = 1 is excluded). With an EMA teacher the fixed points are the same, and r* e₁ is locally stable for
  every EMA rate.
- **Centering.** For features z = m + ξ with Cov ξ = I and E ξ′ξᵀ = R, without centering the mean direction
  m̂ = m/|m| is unstable as soon as (m̂ᵀRm̂ + |m|²)/(1 + |m|²) > τ_t/τ_s, which for every τ_t < τ_s holds once |m| is
  large enough: one prototype takes all inputs. Centering the teacher logits removes the |m|² term from the teacher
  side, and the boundary becomes τ_t < ρ̃₁τ_s with ρ̃₁ = λ_max((I + mmᵀ)^{−1/2} R (I + mmᵀ)^{−1/2}) ≤ ρ₁ (equality iff
  m ⊥ e₁). If the student input is centred as well, the boundary is τ_t < ρ₁τ_s.
- **Real features.** For a randomly initialized ResNet-18 (seed 0, d = 512) on 4000 CIFAR-10 images with DINO-type
  augmentations, the in-sample estimate of ρ₁ is 0.772, so
  τ_t* = 0.0772 at τ_s = 0.1. A free linear head with K = 2 or K = 16 trained by the centred DINO loss on these frozen
  features (student and teacher inputs centred) leaves the uniform state at τ_t = 0.97 τ_t* and returns to it at
  τ_t = 1.03 τ_t*.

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

**Centering.** With z = m + ξ, Cov ξ = I and E ξ′ξᵀ = R, the second moments are I + mmᵀ and R + mmᵀ. Without
centering the linearization is Ẇ = (1/(K τ_s)) P W ((R + mmᵀ)/τ_t − (I + mmᵀ)/τ_s), whose quadratic form in the
direction m has the extra term |m|²(1/τ_t − 1/τ_s) > 0. With c the mean teacher logit, the teacher sees W̄ξ′, and the
matrix becomes R/τ_t − (I + mmᵀ)/τ_s, whose top generalized eigenvalue gives ρ̃₁. With centred student inputs the
student term is I/τ_s and the boundary is ρ₁.

## Scope

- The analysis is for a linear head on features held fixed. In [1] the head is a weight-normalized layer behind an
  MLP and the backbone trains jointly, so the canonical correlation of the features at initialization gives a
  prediction of the collapse onset, not of the full training run. The value 0.0772 measured here for a random
  ResNet-18 on CIFAR-10 is an in-sample estimate, biased upward at this sample size (the head is trained on the same
  sample, so the 0.97/1.03 check tests the linearization on that sample). It lies near the value 0.07 of [1] for
  ImageNet, without a claim
  that the two settings coincide.
- The cross-view moment is assumed symmetric (symmetric augmentations). For an asymmetric moment C the boundary is
  governed by the eigenvalues of C itself and in general differs from the formula with the symmetrized moment.
- The threshold for any K and the centering statement are linear (local) results; the threshold itself needs only
  second moments, which is why it holds on the non-Gaussian real features. The global statements need Gaussian views
  and K = 2. With an EMA teacher the global convergence is not covered; local stability is.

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

`lean/axioms.txt` lists the axioms of every theorem: only `propext`, `Classical.choice` and `Quot.sound`.

Not formalized (Claim): the linearization, the congruence step and the Gaussian integration by parts; the
monotonicity of φ (a hypothesis of `psi_scale_le`), the limits of ψ, the existence of r* and the strict decrease of
the radius (`radial_neg` is the non-strict algebraic step); the log-concavity of ψ(eˣ) (Prékopa); the convergence of
the Rayleigh flow and of the asymptotically autonomous radial equation; the EMA local stability; the centering
statement.

## References

1. M. Caron, H. Touvron, I. Misra, H. Jégou, J. Mairal, P. Bojanowski, A. Joulin. Emerging properties in
   self-supervised vision transformers. ICCV 2021, arXiv:2104.14294.
2. F. Yang. Feature lottery? A bifurcation theory of concept emergence. arXiv:2605.24057, 2026.
3. J. L. De Melo Costa, S. W. Ahn, F. Popineau, A. Rimmel, B.-L. Doan. Drive vs. decay: on the training dynamics of
   joint-embedding predictive architectures. arXiv:2610.02344, 2026.
