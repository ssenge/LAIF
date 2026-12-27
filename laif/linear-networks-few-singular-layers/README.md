# Linear networks of any depth: gradient flow almost never ends at a wrong point with at most four singular layers

Written 27 Dec 2026.

A linear network with N layers of size n × n is trained by gradient flow to reproduce an invertible matrix M in the squared loss. For every width and every depth, the starts whose limit is not a global minimizer and has at most four singular layers form a set of measure zero. So if a solution from a typical start misses the minimum, at least five layers become singular in the limit.

| Squared loss, gradient flow, invertible target, almost every start | Previous best result | Here |
|---|---|---|
| Any width, any depth N ≥ 5 | Convergence to a minimizer among the matrices of some rank k, where k is not identified [1]; global minimizer conjectured [1, 2]; k = 0 and k = n − 1 excluded [3] | Global minimizer, or a limit with at least five singular layers |
| Five layers, any width | the same; for width 3 global minimizer if the largest singular value of M is simple [4] | Global minimizer, or all five layers are singular and the ranks satisfy the conditions below |

## Setting

Let N ≥ 3 and n ≥ 1, let W₁, …, W_N and M be real n × n matrices with M invertible, and

L(W) = ½ |W_N ⋯ W₁ − M|²

with the Frobenius norm. The flow is W′ = −∇L(W). A set of starts is null if it has Lebesgue measure zero. Every solution converges [3]. A limit is called bad if it is not a global minimizer. For a bad limit let r be the rank of the product, r_j the rank of layer j, and p the number of singular layers. M may have repeated singular values, except where stated.

## Results

**Theorem A.** The starts with a bad limit and p ≤ 4 are null.

**Theorem B.** The starts with a bad limit that satisfies a two-cut condition are null. The condition concerns the cyclic product of p small matrices that describes the loss near the limit. It holds, for example, in these cases, at every depth:

- all singular layers have rank r, or only one of them has larger rank;
- exactly two singular layers have larger rank, they are neighbours among the singular layers, and the product of their two small matrices vanishes;
- the singular layers of rank larger than r form one run, the numbers n − r_j over this run add up to less than n − r, and at least three other singular layers remain.

**Theorem C (comparison of two solutions).** If the Hessian along two solutions near a set of critical points is close to a positive multiple of one fixed matrix with a negative eigenvalue, then the solutions separate, and the starts of such a family are null. For p = 5 this has the following consequence. Let s be the distance to the limit and y the part of the displacement on which the third derivative of L acts. Outside a null set, the pair (s², y)/(s² + |y|) does not converge along a solution with a bad limit.

**Five layers.** Outside a null set, a bad limit has five singular layers, 1 ≤ r ≤ n − 2, and

n ≤ r_j + r_{j+1} ≤ n + r for j = 1, …, 4, and r₅ + r₁ ≤ n + r.

If the r-th singular value of M is strictly larger than the next one, the starts with r₁ = r₅ = r and max(r₂, r₄) ≥ n − 1 are null, and so are those with r₁ = r₃ = r₅ = r.

## Idea of the proof

1. An exact change of coordinates turns the loss near a bad limit into a sum of squares minus the trace of a cyclic product of small matrices, one for each singular layer. This also works for repeated singular values.
2. An inequality for cyclic products bounds the excess loss from below along the solution. Together with the limiting direction of the solution [5] it shows that no part of the leading variation can be split off by a projection.
3. If two cuts divide the cycle into a run with nonzero product and a run of zero matrices, one coefficient of the Hessian is a product of two nonzero matrices. It has to vanish by a test for homogeneous leading terms from [6]. With at most four singular layers such cuts always exist.
4. For Theorem C, the difference of two solutions stays in a cone around the most expanding direction and grows there, while both solutions converge. So their starting points lie on a Lipschitz graph of lower dimension.
5. The last statement on five layers compares the rate at which the flow shrinks volume with the rate at which solutions approach their limits.

The complete proofs are in [PROOF.md](PROOF.md).

## Scope

- The proofs are written proofs. They use classical theorems on analytic gradient flows and results proved in [3], [6] and [7].
- For five or more singular layers and width n ≥ 3 the results exclude the listed cases only. They do not show convergence to a global minimizer for almost every start.
- All layers are square and M is invertible. The results are about gradient flow (continuous time). Gradient descent with a finite step size is not treated.
- `sim/check_few.py` tests the coordinates and the loss identity, the entries of the Hessian, the algebraic step behind Theorem C on 12 examples, and the two-cut condition on 674 patterns of diagonal matrices for cycles of length 3 to 6. It does not simulate the flow.

## Use of AI

The proofs and the script were developed with the help of Claude (Anthropic).

## References

1. B. Bah, H. Rauhut, U. Terstiege, M. Westdickenberg. Learning deep linear neural networks: Riemannian gradient flows and convergence to global minimizers. Information and Inference 11 (2022). [arXiv:1910.05505](https://arxiv.org/abs/1910.05505) (Conjecture 41(a)).
2. Y. Chitour, Z. Liao, R. Couillet. A geometric approach of gradient descent algorithms in linear neural networks. [arXiv:1811.03568](https://arxiv.org/abs/1811.03568) (overfitting conjecture).
3. [Linear networks of any depth](../linear-networks-any-depth/README.md), 27 Dec 2026.
4. [Five-layer linear networks of width three](../linear-networks-five-layers/README.md), 27 Dec 2026.
5. K. Kurdyka, T. Mostowski, A. Parusiński. Proof of the gradient conjecture of R. Thom. Annals of Mathematics 152 (2000), 763–792. [arXiv:math/9906212](https://arxiv.org/abs/math/9906212).
6. [Four-layer linear networks](../linear-networks-four-layers/README.md), 27 Dec 2026.
7. [Three-layer linear networks](../linear-networks-three-layers/README.md), 27 Dec 2026.
