# Five-layer linear networks of width three: gradient flow from almost every start reaches a global minimum

Written 27 Dec 2026.

A linear network with five layers of size 3 × 3 is trained by gradient flow to reproduce an invertible matrix M in the squared loss. If the largest singular value of M is simple, which holds for almost every M, then almost every start converges to a global minimizer.

| Squared loss, gradient flow, five layers, almost every start | Previous best result | Here |
|---|---|---|
| Width 3, M invertible with simple largest singular value | Convergence to a minimizer among the matrices of some rank k, where k is not identified [1]; global minimizer conjectured [1, 2]; k = 0 and k = 2 excluded [3] | Convergence to a global minimizer |

## Setting

Let W₁, …, W₅ and M be real 3 × 3 matrices with M invertible, and

L(W) = ½ |W₅W₄W₃W₂W₁ − M|²

with the Frobenius norm. The flow is W′ = −∇L(W). A set of starts is null if it has Lebesgue measure zero. The singular values of M are σ₁ ≥ σ₂ ≥ σ₃ > 0. The minimum of L is zero.

With three or more layers, L has critical points that are no minimizers although the Hessian has no negative eigenvalue there. The known results on the avoidance of saddle points do not apply to them.

## Results

**Theorem.** The starts converging to a point whose product has rank one, and whose retained singular value is strictly larger than the two discarded ones, form a null set.

**Corollary.** If σ₁ > σ₂, almost every start converges to a point with W₅W₄W₃W₂W₁ = M.

**Rate of approach (Proposition 3.2).** A nonconstant solution that converges to a point of the theorem's kind with positive semidefinite Hessian has excess loss at most C t^(−5/3) and distance to its limit at most C t^(−1/3).

## Idea of the proof

1. An exact change of coordinates turns the loss near such a point into a sum of squares minus the trace of a cyclic product of five 2 × 2 matrices.
2. The direction from which a solution approaches its limit is restricted by the cubic term and by the symmetries of the cyclic product. Two patterns remain: at the limit only the second and fourth of the five matrices are nonzero, or the second, third and fourth.
3. The flow changes volume at the rate −ΔL. Near the limit the Hessian has a negative eigenvalue comparable to its size, so solutions separate and cannot stay near one place for long. Together with the finite length of the path on the sphere of directions [5] this bounds the integral of the trace of the slowly varying part of the Hessian by a multiple of log t.
4. For the first pattern this contradicts the rate at which the loss decreases.
5. For the second pattern volume shrinks at most by the factor t^(−3/4), while the solutions enter a set of volume of order t^(−2). So the starts have measure zero.

The complete proof is in [PROOF.md](PROOF.md).

## Scope

- The proof is a written proof. It uses classical theorems on analytic gradient flows and results proved in [3], [4] and [6].
- Targets with σ₁ = σ₂ are not covered. The case σ₂ = σ₃ < σ₁ is covered.
- The theorem is about gradient flow (continuous time). Gradient descent with a finite step size is not treated.
- `sim/check_five.py` tests the change of coordinates, the formulas for the Hessian and its trace, the list of patterns, the constants for the second pattern and the change of volume on a short time interval, and runs the flow from three random starts and from two starts near critical points of the two patterns. All five runs reach the global minimum. One of them stays near loss 0.28 beyond time 10⁴ before it does.

## Use of AI

The proof and the script were developed with the help of Claude (Anthropic).

## References

1. B. Bah, H. Rauhut, U. Terstiege, M. Westdickenberg. Learning deep linear neural networks: Riemannian gradient flows and convergence to global minimizers. Information and Inference 11 (2022). [arXiv:1910.05505](https://arxiv.org/abs/1910.05505) (Conjecture 41(a)).
2. Y. Chitour, Z. Liao, R. Couillet. A geometric approach of gradient descent algorithms in linear neural networks. [arXiv:1811.03568](https://arxiv.org/abs/1811.03568) (overfitting conjecture).
3. [Linear networks of any depth](../linear-networks-any-depth/README.md), 27 Dec 2026.
4. [Four-layer linear networks](../linear-networks-four-layers/README.md), 27 Dec 2026.
5. K. Kurdyka, T. Mostowski, A. Parusiński. Proof of the gradient conjecture of R. Thom. Annals of Mathematics 152 (2000), 763–792. [arXiv:math/9906212](https://arxiv.org/abs/math/9906212).
6. [Three-layer linear networks](../linear-networks-three-layers/README.md), 27 Dec 2026.
