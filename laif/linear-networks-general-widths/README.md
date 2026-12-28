# Linear networks of all widths: from almost every start, gradient flow converges to a global minimizer for almost every target, and for every target with three to five layers

Written 28 Dec 2026.

Status: Proof.paper; assuming [6, Theorem 1.1] for Theorems 2 and 3 and the corollary.

A linear network with N ≥ 3 layers of any widths is trained by gradient flow on the squared loss with inputs X and targets Y. If Y Xᵀ has the largest rank that X and the output width allow, almost every start converges to a global minimizer, for every depth and all widths. For each X this covers almost every Y. For three, four and five layers the conclusion holds for all widths and all data.

| Squared loss, almost every start | Earlier results | Here, using [6, Theorem 1.1] |
|---|---|---|
| N ≥ 3 layers, X of full row rank, all widths | The limiting product minimizes the loss among matrices of its own rank [1, Theorem 39(a)]. Convergence to a global minimizer was conjectured in [1, Conjecture 41(a)]. | Convergence to a global minimizer for almost every Y, and for every Y if N ≤ 5 |
| Assumptions 1 to 3 of [2], with the flow in the transformed weights used there | Conjecture 1 of [2], proved there for one hidden layer under an additional assumption | Convergence to a global minimizer for every number of hidden layers |
| Four layers, squared distance to a matrix M | Convergence to a global minimizer outside regime (E) of [4] | Convergence to a global minimizer for all widths and every M, and for arbitrary data |

## Setting

Let N ≥ 3, let d₀, …, d_N be positive integers, and let W_i be a real d_i × d_{i−1} matrix. For X with d₀ rows and Y with d_N rows, and equally many columns, let

L(W) = ½ |W_N ⋯ W₁X − Y|²

with the Frobenius norm. The flow is W′ = −∇L(W). A set of starts is null if it has Lebesgue measure zero, and almost every start means all starts outside a null set. The minimum of L is taken over all weights. It can be positive, for example when a hidden layer is narrow.

## Results

**Theorem 1.** For arbitrary X and Y every solution exists for all t ≥ 0, is bounded, has finite length and converges to a critical point.

**Theorem 2.** If rank(Y Xᵀ) = min(rank X, d_N), almost every start converges to a global minimizer, for every N ≥ 3 and all widths. For each X this holds for almost every Y.

**Theorem 3.** For N = 3, 4, 5, all widths and arbitrary X and Y, almost every start converges to a global minimizer.

**Corollary.** Conjecture 1 of [2] holds under its Assumptions 1 to 3 for every number of hidden layers. It concerns the flow in transformed weights. For two or more hidden layers this is the flow above for whitened data. One hidden layer means N = 2 and is treated by a direct argument in Section 5 of PROOF.md. For the flow in the original weights with X Xᵀ invertible, the conclusion of Conjecture 41(a) of [1] holds for N = 3, 4, 5 and every Y, and for every N ≥ 3 if Y Xᵀ is zero or has rank min(d₀, d_N).

Theorem 1, the case Y Xᵀ = 0 and the case of one hidden layer do not use [6]. Without [6], the conclusion of Theorem 3 is proved for three layers and arbitrary data in [3], and for four layers and a matrix target outside (E) in [4].

## Idea of the proof

1. After a change of variables the loss is a constant plus half the squared distance from the product to an effective target M, whose rank is that of Y Xᵀ. Near a bad limit with positive semidefinite Hessian, block elimination leaves a residual network whose product is zero at the limit. Its target contains the positive singular values of M that the limit misses. Any remaining directions of positive curvature are eliminated by solving the corresponding gradient equations.
2. By [6] every semialgebraic condition on the weights eventually holds or eventually fails along a solution. An extension of the comparison argument of [5] then shows that, outside a null set of starts, the Hessian of the reduced loss divided by its norm h tends to a positive semidefinite matrix of norm one.
3. If M has full row or column rank, the mixed second derivatives with the first and the last residual layer bound every first derivative of the residual product by a multiple of h. All diagonal entries of the Hessian are then O(h²), so the limit in step 2 would have trace zero, which is impossible. This proves Theorem 2.
4. In general let s be the distance to the limit and K the product of the middle residual layers. The gradient equations give |K| ≥ c s^(N−2). Step 2 and the kernel of the Hessian at the limit give h = O(s²). The negative curvature of the residual loss is o(h) and bounds |K| up to a constant, so |K| = o(s²). This excludes bad limits for N = 3 and N = 4.
5. For five layers a second null set is removed. It consists of the starts whose solution has a largest expansion rate that tends to zero but is eventually at least t^(−1+ε) for some ε > 0. Solutions with the same rounded Taylor coefficients on short time intervals form groups, and within each fibre the groups are few compared with the contraction backwards in time. If the fourth residual layer has a nonzero limit, estimates along the singular directions of the second exclude the remaining solutions. A nonzero limit of the second layer is treated in the same way after transposition. If both limits vanish, the normalized Hessian again has limiting trace zero.

The complete proofs are in [PROOF.md](PROOF.md).

## Scope

- Theorems 2 and 3 use [6, Theorem 1.1]. The authors of [6] provide a Lean formalization of that theorem. The results here are written proofs, without a Lean formalization. They use classical results quoted in [3] and adapt the block coordinates of [4] and [7] and the comparison argument of [5].
- For six or more layers, convergence to a global minimizer is covered when M is zero or has full row or column rank. The null set of starts may depend on the data.
- The theorems are about gradient flow (continuous time). Gradient descent with a finite step size is not treated, and no rate of convergence to the global minimizers is stated.
- `sim/check_general_widths.py` tests the reduction of the data, the loss formula in block coordinates without the treatment of tied singular values, and the product identity behind the lower bound in step 4. On constructed four-layer examples of bad points it tests criticality, positive semidefiniteness and the Hessian formula. For five layers it samples the constants in two of the estimates at three scales. It does not test the comparison argument or the statements about null sets.

## Use of AI

The proofs and the script were developed with the help of Claude (Anthropic).

## References

[1] B. Bah, H. Rauhut, U. Terstiege, M. Westdickenberg. *Learning deep linear neural networks: Riemannian gradient flows and convergence to global minimizers.* Information and Inference 11, 2022. arXiv:1910.05505.

[2] Y. Chitour, Z. Liao, R. Couillet. *A geometric approach of gradient descent algorithms in linear neural networks.* arXiv:1811.03568.

[3] [Three-layer linear networks](../linear-networks-three-layers/README.md).

[4] [Four-layer linear networks](../linear-networks-four-layers/README.md).

[5] [Square linear networks of every depth and width](../linear-networks-every-depth/README.md).

[6] T. Do, A. Jentzen, B. Kuckuck. *Non-oscillation of gradient trajectories for definable potentials.* arXiv:2612.33902, 2026.

[7] [Square linear networks of any depth](../linear-networks-any-depth/README.md).
