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

1. Near such a limit q, an exact change of coordinates writes L − L(q) as a sum of squares minus the trace of a cyclic product of five 2 × 2 matrices.
2. The direction from which a solution approaches its limit is restricted by the cubic term and by the symmetries of the cyclic product. Outside a null set of starts, two patterns remain: at the limit only the second and fourth of the five matrices are nonzero, or the second, third and fourth.
3. Full volume has logarithmic rate −ΔL. Along each remaining tail, the Hessian K on the 40 slow spectral directions has least eigenvalue at most −c‖K‖ < 0. Growth in a cone bounds how long both the weights and K can stay within the bounds of Lemma 6.1, outside a null set of starts. With the tail estimates and finite length on the sphere of directions [5], Lemma 6.2 gives ∫₀ᵀ max(tr K, 0) dt = O(log T) and a second integral bound used below. Time starts on the tail.
4. For the first pattern the two integral bounds imply that the integral of the excess loss divided by squared distance to the limit is o(log T). The rate estimates give a lower bound of c log T.
5. For the second pattern, shift time to a suitable tail and group solutions with common bounds. Fix the five fast coordinates there and project onto the fixed 40-dimensional slow space at the chart centre. At large integer times T the projected Jacobian is at least cT^(−3/4), while the projected image has volume at most CT^(−2). Thus each slice is null, and so is the set of starts.

The complete proof is in [PROOF.md](PROOF.md).

## Related results

Critical points without a negative Hessian eigenvalue are also studied in [7], for general functions and by a blow-up of the loss at the point, with linear networks as one motivation. It is shown there that the starts converging to saddles of finite order form a null set under two conditions. On the unit sphere all critical points of the leading homogeneous term of the loss difference must be isolated. At each such point with non-negative value, the Hessian on the sphere must have a negative direction.

Independent concurrent work [8] proves convergence to a global minimizer from almost every start for arbitrary data, depth and widths, with the non-oscillation theorem for gradient flows of arXiv:2612.33902. The proof here does not use that theorem.

## Scope

- The proof is a written proof, without a Lean formalization. It uses classical theorems on analytic gradient flows and results proved in [3], [4] and [6].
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
7. E. M. Achour, U. L. Hryniewicz, M. Westdickenberg. Avoidance of non-strict saddle points by blow-up (2025). [arXiv:2511.23268](https://arxiv.org/abs/2511.23268).
8. L. Osman. *Almost-everywhere global convergence of deep linear gradient flow with arbitrary data.* Zenodo, 2026. doi:10.5281/zenodo.25726361. https://github.com/frostlinex/deep-linear-global-convergence
