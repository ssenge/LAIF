# Four-layer linear networks: gradient flow from almost every start reaches a global minimum, outside one range of widths

Written 27 Dec 2026.

A linear network with four layers, W₄W₃W₂W₁, is trained by gradient flow to reproduce a target matrix M in the squared loss. For every invertible target and all hidden widths, the set of starting weights from which the flow does not converge to a global minimizer has measure zero. The same holds for every other target and all widths outside one explicit range.

| Squared loss, gradient flow, almost every start | Previous best result | Here |
|---|---|---|
| Two layers | Convergence to a global minimizer [1, 2] | not treated |
| Three layers | Convergence to a global minimizer [3] | not treated |
| Four layers | Convergence to a minimizer among the matrices of some rank k, where k is not identified [1]; global minimizer conjectured [1, 2] | Convergence to a global minimizer, for invertible M with all hidden widths, and for every M outside the range (E) below |
| Four square layers with a balancing term added to the loss, small random starts, M with identical singular values, gradient descent | Loss below any given bound after an explicit polynomial time, with probability close to 1/2 for real and close to 1 for complex weights [4] | not treated: the loss here has no added term, and no time bound is given |

## Setting

Let d₀, …, d₄ ≥ 1 be the widths, Wᵢ a real dᵢ × dᵢ₋₁ matrix, M a real d₄ × d₀ matrix of rank ρ, and

L(W) = ½ |W₄W₃W₂W₁ − M|²

with the Frobenius norm. The flow is W′ = −∇L(W). A global minimizer is a minimizer of L over all weights. If a hidden width is below ρ, this is a best approximation of M among the matrices whose rank the network can reach. A set of starts is null if it has Lebesgue measure zero. For data X, Y with X Xᵀ = I the squared loss of the network has this form with M = Y Xᵀ, up to a constant.

The widths are called exceptional if

(E) ρ ≥ 2, both d₀ and d₄ are at least ρ + 1, and (d₁, d₂, d₃) is componentwise at least (2, 3, 3) or at least (3, 3, 2).

## Results

**Theorem 1.** Every solution converges to a critical point. If the widths are not exceptional, the set of starts whose solution does not converge to a global minimizer is null.

**Corollary.** Almost every start converges to a global minimizer in each of these cases:

- (i) M is invertible, with any hidden widths, also below ρ;
- (ii) d₀ = ρ or d₄ = ρ, with any hidden widths;
- (iii) ρ ≤ 1;
- (iv) neither (3, 2, 3, 3, 3) nor (3, 3, 3, 2, 3) is componentwise at most (d₀, …, d₄).

**Proposition.** For all widths, also the exceptional ones, the following holds for almost every start. If the limit is no global minimizer, then the rank r of its product satisfies 1 ≤ r < ρ, the outer widths are at least ρ + 1, and there are integers β, γ ≥ 0 with β + γ ≥ 1, d₁ ≥ r + β + 1, d₂ ≥ r + β + γ + 1 and d₃ ≥ r + γ + 1.

**Theorem 2.1 of PROOF.md (a local test for homogeneous leading terms).** Consider the gradient flow of a smooth function near a point p of a manifold of critical points. Suppose that, after the directions of positive curvature are split off, the function starts at each point z of the manifold near p with a homogeneous polynomial P_z of degree ℓ ≥ 3 in the directions ξ across the manifold, where P_z depends smoothly on z. If the Hessian of P_p at a direction e has a negative eigenvalue, then p and e have neighbourhoods such that the following starts form a null set: the solution stays in the first neighbourhood, converges to a point of the manifold, and arrives there along a direction of ξ in the second neighbourhood.

## Idea of the proof

1. Near a nonminimal critical point with positive semidefinite Hessian and product rank r, the loss in local coordinates is ½|u|² + ½|X₄X₃X₂X₁ + w(u) − T|². The residual widths are dᵢ − r. At r = 0, u and w are absent. Nearby points are critical points of this kind exactly when u = 0 and the cycle AD, B, C, J of Section 5 of PROOF.md satisfies six relations. Neighbours multiply to zero and opposite matrices cannot both be nonzero.
2. The cubic term beyond the squares restricts the direction from which a solution can arrive. If the two outer matrices vanish at the limit, a quartic term is the leading one in many cases, and Theorem 2.1 applies to it.
3. A change of basis between layers preserves the loss. In the cases where the symmetry argument applies, the expansion along the solution would force L(W(t)) − L(q) to decay faster than every power of the remaining length. The analytic gradient inequality rules this out. Together with the other tests and the width bounds, this excludes bad limits outside (E) up to a null set of starts.

The complete proofs are in [PROOF.md](PROOF.md).

## Related results

Critical points without a negative Hessian eigenvalue are also studied in [5], for general functions and by a blow-up of the loss at the point, with linear networks as one motivation. It is shown there that the starts converging to saddles of finite order form a null set under two conditions. On the unit sphere all critical points of the leading homogeneous term of the loss difference must be isolated. At each such point with non-negative value, the Hessian on the sphere must have a negative direction.

Independent concurrent work [6] proves convergence to a global minimizer from almost every start for arbitrary data, depth and widths, with the non-oscillation theorem for gradient flows of arXiv:2612.33902. The proof here does not use that theorem.

## Scope

- The proofs are written proofs, without a Lean formalization. They use the classical theorems listed in Section 2 of PROOF.md and a criterion proved in [3].
- For exceptional widths every solution still converges to a critical point, and the proposition restricts the limits. For these widths it is not shown that almost every start converges to a global minimizer. The smallest exceptional case has widths (3, 2, 3, 3, 3) or (3, 3, 3, 2, 3) and ρ = 2.
- The theorem is about gradient flow (continuous time) and the loss ½|F − M|². Gradient descent with a finite step size and data with X Xᵀ ≠ I are not treated, and no rate is stated.
- In [4] it is shown that, for real weights that are balanced at the start, the flow stays away from the global minimizers with probability at least 1/2. This agrees with Theorem 1, since the balanced starts form a null set.
- The scripts in `sim/` test the exact change of coordinates and the identities of the symmetry argument at random points, and compare the description of the critical points with the eigenvalues of the full Hessian in ten width patterns. They do not integrate the flow.

## Use of AI

The proofs and the scripts were developed with the help of Claude (Anthropic).

## References

1. B. Bah, H. Rauhut, U. Terstiege, M. Westdickenberg. Learning deep linear neural networks: Riemannian gradient flows and convergence to global minimizers. Information and Inference 11 (2022). [arXiv:1910.05505](https://arxiv.org/abs/1910.05505) (Conjecture 41(a)).
2. Y. Chitour, Z. Liao, R. Couillet. A geometric approach of gradient descent algorithms in linear neural networks. [arXiv:1811.03568](https://arxiv.org/abs/1811.03568) (overfitting conjecture).
3. [Three-layer linear networks: gradient flow from almost every start reaches a global minimum](../linear-networks-three-layers/README.md), 27 Dec 2026.
4. M. Luo, W. Xu, X. Gao, M. Fazel, S. S. Du. Global convergence of four-layer matrix factorization under random initialization. [arXiv:2511.09925](https://arxiv.org/abs/2511.09925).
5. E. M. Achour, U. L. Hryniewicz, M. Westdickenberg. Avoidance of non-strict saddle points by blow-up (2025). [arXiv:2511.23268](https://arxiv.org/abs/2511.23268).
6. L. Osman. *Almost-everywhere global convergence of deep linear gradient flow with arbitrary data.* Zenodo, 2026. doi:10.5281/zenodo.25726361. https://github.com/frostlinex/deep-linear-global-convergence
