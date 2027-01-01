# Linear networks of any depth: gradient flow from almost every start does not end at product zero, and at width two it reaches a global minimum

Written 27 Dec 2026.

A linear network with N layers of size n × n is trained by gradient flow to reproduce an invertible matrix M in the squared loss. For every width and every depth, the starting weights from which the product of the layers tends to zero form a set of measure zero. The same holds for limits whose rank is one below the full rank. So for width two, almost every start converges to a global minimizer at every depth.

| Squared loss, gradient flow, invertible target, almost every start | Previous best result | Here |
|---|---|---|
| Width 2, any depth N ≥ 5 | Convergence to a minimizer among the matrices of some rank k, where k is not identified [1]; global minimizer conjectured [1, 2] | Convergence to a global minimizer |
| Any width, any depth N ≥ 5 | the same | The limit does not have rank 0 or n − 1 |
| Three and four layers | Convergence to a global minimizer [3, 4] | second proof for rank 0 |

## Setting

Let N ≥ 3 and n ≥ 1, let W₁, …, W_N and M be real n × n matrices with M invertible, and

L(W) = ½ |W_N ⋯ W₁ − M|²

with the Frobenius norm. The flow is W′ = −∇L(W). A set of starts is null if it has Lebesgue measure zero. The minimum of L is zero.

With at least three layers, the all-zero weights are a critical point with zero Hessian and positive loss. The strict-saddle theorem requires a negative Hessian eigenvalue. At any critical point with zero product and positive semidefinite Hessian, the whole Hessian vanishes.

## Results

**Theorem 1.** Every solution is bounded, has finite length and converges to a critical point. The following sets of starts are null:

- (a) for n = 1, the starts whose limit is not a global minimizer;
- (b) the starts whose limiting product has rank n − 1;
- (c) the starts whose limiting product is zero.

**Corollary 1.** For n = 2 and every N ≥ 3, almost every start converges to a global minimizer.

**Proposition 3.2 of PROOF.md (a volume criterion).** Outside a null set of starts the following holds. If along a solution the Hessian tends to zero and ΔL ≤ C |Hess L|² from some time on, then the integral of ΔL along the solution is finite. The starts for which this integral is finite and the limit is a critical point form a null set.

## Idea of the proof

1. The flow changes volume at the rate −ΔL. If the integral of ΔL along the solutions stays bounded, a set of starts of positive measure keeps a positive volume, and it cannot shrink into the critical set, which has measure zero.
2. For this loss ΔL is a sum of squares. Near a critical point with product zero and vanishing Hessian it is at most a constant times the square of the norm of the Hessian. So wherever the Hessian is not zero there, it is large compared with its trace and has a negative eigenvalue of the same order.
3. Fix a bounded ball and α > 0. At large integer times m in the ball, suppose the Hessian norm h lies in [1/m, 1] and the least eigenvalue is at most −αh. Growth of a projection in a cone limits a stay within ηh of W(m) to C(1 + log m + J(m))/h outside a null set, where J integrates ΔL from time zero. A separate estimate for h < 1/m and finite length with logarithmic weight bound J when h → 0 and ΔL ≤ Ch² eventually.
4. Width one follows from the conserved quantities. For n > 1 and rank n − 1, discard strict saddles first. On setting the positive-curvature coordinates to zero and subtracting the limiting loss, the leading term is a multiple of a product of scalars. A test from [4] and scaling symmetries exclude the remaining directions up to a null set of starts.

The complete proofs are in [PROOF.md](PROOF.md). It also contains a second proof of (c) for N ≤ 6 that uses the conserved matrices W_{j+1}ᵀW_{j+1} − W_jW_jᵀ.

## Related results

Near zero weights the loss is, up to a constant and higher terms, the homogeneous cost ⟨G, W_N ⋯ W₁⟩ with G = −M. Two works study its flow.

- In [5] the conserved matrices W_{j+1}ᵀW_{j+1} − W_jW_jᵀ are used to show that almost every solution for this cost is unbounded if N = 4, the hidden widths are equal and G has full rank. For larger N and square layers the possible limits are reduced to points with at most one vanishing layer. The second proof of (c) in Section 5 of PROOF.md uses the same matrices for the squared loss.
- In [6] the change of volume is used on the sphere of directions. For every depth, and G with a simple largest singular value, almost every direction tends to a best direction of rank one. For width two and an open set of quadratic costs in which the matrix entries are coupled, [6] also shows convergence to the global minimum as the size of the starting weights tends to zero. The cost ½ |X − M|² is not in this set.

Theorem 1 concerns the squared loss itself and starting weights of any size.

Critical points without a negative Hessian eigenvalue are also studied in [7], for general functions and by a blow-up of the loss at the point, with linear networks as one motivation. It is shown there that the starts converging to saddles of finite order form a null set under two conditions. On the unit sphere all critical points of the leading homogeneous term of the loss difference must be isolated. At each such point with non-negative value, the Hessian on the sphere must have a negative direction.

Independent concurrent work [8] proves convergence to a global minimizer from almost every start for arbitrary data, depth and widths, with the non-oscillation theorem for gradient flows of arXiv:2612.33902. The proof here does not use that theorem.

## Scope

- The proofs are written proofs, without a Lean formalization. They use classical theorems on analytic gradient flows and two results proved in [3] and [4].
- For n ≥ 3 and N ≥ 5 the theorem makes no statement about limits of rank 1 to n − 2. For N = 5 and n = 3 see [Five-layer linear networks of width three](../linear-networks-five-layers/README.md). For limits with at most four singular layers see [Few singular layers](../linear-networks-few-singular-layers/README.md).
- All layers are square and M is invertible. The theorem is about gradient flow (continuous time). Gradient descent with a finite step size is not treated, and no rate is stated.
- `sim/check_deep.py` tests the formulas for the Hessian and its trace, the bound of the trace near points with vanishing Hessian for depths 5 to 8, and runs the flow for n = 2 and N = 3, 5, 7 from 35 starts, part of them near such points.

## Use of AI

The proofs and the script were developed with the help of Claude (Anthropic).

## References

1. B. Bah, H. Rauhut, U. Terstiege, M. Westdickenberg. Learning deep linear neural networks: Riemannian gradient flows and convergence to global minimizers. Information and Inference 11 (2022). [arXiv:1910.05505](https://arxiv.org/abs/1910.05505) (Conjecture 41(a)).
2. Y. Chitour, Z. Liao, R. Couillet. A geometric approach of gradient descent algorithms in linear neural networks. [arXiv:1811.03568](https://arxiv.org/abs/1811.03568) (overfitting conjecture).
3. [Three-layer linear networks: gradient flow from almost every start reaches a global minimum](../linear-networks-three-layers/README.md), 27 Dec 2026.
4. [Four-layer linear networks: gradient flow from almost every start reaches a global minimum, outside one range of widths](../linear-networks-four-layers/README.md), 27 Dec 2026.
5. Y. Shmalo. Avoiding degenerate saddles of the homogeneous cost of deep linear networks (2026). [doi:10.5281/zenodo.24272919](https://doi.org/10.5281/zenodo.24272919).
6. S. Agrawal. Saddle-to-saddle training of deep linear networks can stop twice at the same rank (2026). [doi:10.5281/zenodo.25602336](https://doi.org/10.5281/zenodo.25602336).
7. E. M. Achour, U. L. Hryniewicz, M. Westdickenberg. Avoidance of non-strict saddle points by blow-up (2025). [arXiv:2511.23268](https://arxiv.org/abs/2511.23268).
8. L. Osman. *Almost-everywhere global convergence of deep linear gradient flow with arbitrary data.* Zenodo, 2026. doi:10.5281/zenodo.25726361. https://github.com/frostlinex/deep-linear-global-convergence
