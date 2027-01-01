# Three-layer linear networks: gradient flow from almost every start reaches a global minimum

Written 27 Dec 2026.

A linear network with three layers, W₃W₂W₁, is trained on data X, Y with the squared loss by gradient flow. For every data set and all layer widths, the set of starting weights from which the flow does not converge to a global minimizer has measure zero. This proves the three-layer case of two conjectures, stated in [1] and [2].

| Squared loss, gradient flow, almost every start | Previous best or concurrent result | Here |
|---|---|---|
| Two layers | Convergence to a global minimizer [1, 2]; exponential rate from a large set of starts [3] | not treated |
| Three layers | Convergence to a minimizer among the matrices of some rank k, where k is not identified [1]; global minimizer conjectured [1, 2] | Convergence to a global minimizer, for all data X, Y and all widths |
| Three layers, one layer of width one, balanced starts (a null set) | Limit identified for distinct singular values [4] | contained in the null set that the theorem leaves open |
| Rate, three layers, X Xᵀ = I | Independent concurrent work [7, Section 10]: exponential for every solution converging to a global minimizer if ρ = rank(Y Xᵀ) is at least the smallest of the widths d₀, h₁, h₂, d, hence from almost every start | Exponential in the cases of Theorem 2; its cases (c) and (d) include smaller ρ |

## Setting

Let X ∈ R^(d₀×m), Y ∈ R^(d×m), let h₁, h₂ ≥ 1 be the hidden widths, and

L(W₃, W₂, W₁) = ½ |W₃W₂W₁X − Y|²

with the Frobenius norm. The flow is W′ = −∇L(W). A global minimizer is a minimizer of L over all weights. The products W₃W₂W₁X that attain it are the best approximations of Y among the matrices of rank at most min(h₁, h₂) whose rows lie in the row space of X. A set of starts is null if it has Lebesgue measure zero.

With at least three layers, a critical point can have a positive semidefinite Hessian without minimizing the loss. For scalar input and target 1, the all-zero weights have zero Hessian and positive loss. The strict-saddle theorem does not cover them.

## Results

**Theorem 1.** For all X, Y and all widths, the set of starts whose solution does not converge to a global minimizer is null.

**Theorem 2 (rates).** Let X Xᵀ = I, M = Y Xᵀ, ρ = rank M, D₁ = W₂ᵀW₂ − W₁W₁ᵀ and D₂ = W₃ᵀW₃ − W₂W₂ᵀ, which do not change along the flow. A solution that converges to a global minimizer converges exponentially in each of these cases:

- (a) ρ = min(d, d₀);
- (b) min(h₁, h₂) ≤ ρ;
- (c) at the start, D₁ and D₂ are both positive definite, or both negative definite, or D₁ is negative definite and D₂ positive definite;
- (d) M = 0, and a hidden width is one or d = d₀ = 1, for all starts outside an explicit null set.

So in the cases (a) and (b) almost every start converges exponentially to a global minimizer.

**Theorem 3 (a test for degenerate critical points).** Let L be any real analytic function on an open subset of Rⁿ, and S an analytic manifold of critical points of L on which the Hessian is positive semidefinite of constant rank and has a kernel K larger than the tangent space of S. Then for almost every start whose solution converges to a point q of S, the direction v of approach, v = lim (x(t) − q)/|x(t) − q|, lies in K, and the quadratic form a ↦ D³L(q)[v, a, a] is positive semidefinite on K.

For every nonconstant solution that converges to a point q of the domain, the limit direction v exists by the theorem of [5]. The constant solutions in S start from a null set.

## Idea of the proof

1. First reduce the input width to rank X, leaving unused coordinates free. Near each nonminimal critical point with positive semidefinite Hessian, the loss up to a constant is ½|u|² + ½|xyz + w(u) − M′|², with w(u) = O(|u|²). Subtract the fitted rank r from each effective width to get the widths of xyz. For r = 0, u and w are absent. These critical points form a union of manifolds. The cubic on the Hessian kernel can vanish.
2. By Theorem 3, almost every solution that ends at such a point comes in along a direction v in which this cubic does not produce negative curvature. This forces the cubic form belonging to v to vanish.
3. No solution comes in along such a direction. The loss does not change if one layer is scaled up and the next one down, and in the output directions that the target does not use, the gradient has a sign. Together they show that the gradient component along v is not positive up to a small error, while a solution that arrives along v needs a positive one. The comparison uses that the remaining length of a solution divided by its distance to the limit tends to 1 [5].

The complete proofs are in [PROOF.md](PROOF.md).

## Related results

Critical points without a negative Hessian eigenvalue are also studied in [6], for general functions and by a blow-up of the loss at the point, with linear networks as one motivation. It is shown there that the starts converging to saddles of finite order form a null set under two conditions. On the unit sphere all critical points of the leading homogeneous term of the loss difference must be isolated. At each such point with non-negative value, the Hessian on the sphere must have a negative direction.

Independent concurrent work [7] proves convergence to a global minimizer from almost every start for arbitrary data, depth and widths, with the non-oscillation theorem for gradient flows of arXiv:2612.33902. The proof here does not use that theorem.

## Scope

- The proofs are written proofs, without a Lean formalization. They use the classical theorems listed in Section 2 of PROOF.md, among them the theorem of [5] on limit directions and on the remaining length.
- The theorem is about gradient flow (continuous time). Gradient descent with a finite step size and four or more layers are not treated here. Gradient descent on three layers under a small-step condition is covered in [linear-networks-gradient-descent](../linear-networks-gradient-descent/README.md).
- "Almost every" cannot be replaced by "every": for example, the start W₁ = W₂ = W₃ = −1 with target 1 in one dimension converges to 0.
- For X Xᵀ = I, no rate is given when 1 ≤ ρ < min(d, d₀) and both hidden widths exceed ρ, outside case (c). For other data only convergence is stated.
- `sim/check_three_layers.py` checks the change of coordinates, the scaling identities and the exceptional set of case (d) numerically, and runs the flow from 20 random starts in four small width patterns.

## Use of AI

The proofs and the script were developed with the help of Claude (Anthropic).

## References

1. B. Bah, H. Rauhut, U. Terstiege, M. Westdickenberg. Learning deep linear neural networks: Riemannian gradient flows and convergence to global minimizers. Information and Inference 11 (2022). [arXiv:1910.05505](https://arxiv.org/abs/1910.05505) (Conjecture 41(a)).
2. Y. Chitour, Z. Liao, R. Couillet. A geometric approach of gradient descent algorithms in linear neural networks. [arXiv:1811.03568](https://arxiv.org/abs/1811.03568) (overfitting conjecture).
3. S. Zhang, G. Peyré. Global exponential convergence of two-layer linear network training. [arXiv:2610.09356](https://arxiv.org/abs/2610.09356).
4. K. Chen, D. Lin, Z. Zhang. On non-local convergence analysis of deep linear networks. ICML 2022, PMLR 162.
5. K. Kurdyka, T. Mostowski, A. Parusiński. Proof of the gradient conjecture of R. Thom. Annals of Mathematics 152 (2000). [arXiv:math/9906212](https://arxiv.org/abs/math/9906212).
6. E. M. Achour, U. L. Hryniewicz, M. Westdickenberg. Avoidance of non-strict saddle points by blow-up (2025). [arXiv:2511.23268](https://arxiv.org/abs/2511.23268).
7. L. Osman. *Almost-everywhere global convergence of deep linear gradient flow with arbitrary data.* Zenodo, 2026. doi:10.5281/zenodo.25726361. https://github.com/frostlinex/deep-linear-global-convergence
