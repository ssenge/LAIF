# Deep linear networks: assuming a non-oscillation theorem, gradient flow converges to a global minimizer from almost every start, for every depth, all widths and all data

Written 28 Dec 2026.

Status: Proof.paper; assuming [6, Theorem 1.1] for Theorems 2 and 3 and the corollary.

A linear network of any depth and any widths is trained by gradient flow on the squared loss with inputs X and targets Y. Assuming the non-oscillation theorem [6, Theorem 1.1], for all X and Y almost every start converges to a global minimizer. The proof uses a theorem about polynomial gradient flows, which also assumes [6, Theorem 1.1]. The starts of bounded solutions along which the largest eigenvalue of the Jacobian of the field, the largest expansion rate, tends to zero and is at least c/t for some c > 0 and all sufficiently large t form a null set.

| Squared loss, almost every start | Earlier results | Here, using [6, Theorem 1.1] |
|---|---|---|
| N ≥ 3 layers, X of full row rank, all widths | The limiting product minimizes the loss among matrices of its own rank [1, Theorem 39(a)]. Convergence to a global minimizer was conjectured in [1, Conjecture 41(a)]. | Convergence to a global minimizer for every N, all widths and every Y. The rank of X can be arbitrary. |
| Assumptions 1 to 3 of [2], with the flow in the transformed weights used there | Conjecture 1 of [2], proved there for one hidden layer under an additional assumption | Convergence to a global minimizer for every number of hidden layers |

## Setting

Let N ≥ 1, let d₀, …, d_N be positive integers, and let W_i be a real d_i × d_{i−1} matrix. For X with d₀ rows and Y with d_N rows, and equally many columns, let

L(W) = ½ |W_N ⋯ W₁X − Y|²

with the Frobenius norm. The flow is W′ = −∇L(W). A set of starts is null if it has Lebesgue measure zero, and almost every start means all starts outside a null set. The minimum of L is taken over all weights. It can be positive, for example when a hidden layer is narrow.

## Results

**Theorem 1.** For arbitrary X and Y every solution exists for all t ≥ 0, is bounded, has finite length and converges to a critical point.

Theorems 2 and 3 and the corollary assume the non-oscillation theorem [6, Theorem 1.1]. Theorem 1 does not.

**Theorem 2.** Let V be the gradient of a real polynomial on ℝⁿ and let λ(x) be the largest eigenvalue of DV(x). The starts of bounded solutions of x′ = V(x) with λ(x(t)) → 0 and lim inf t λ(x(t)) > 0 form a null set.

**Theorem 3.** For every N ≥ 1, all widths and arbitrary X and Y, almost every start converges to a global minimizer of L.

**Corollary.** Conjecture 41(a) of [1] holds: if X Xᵀ is invertible, almost every start converges to a global minimizer, for every N ≥ 3, all widths and every Y. Conjecture 1 of [2] holds under its Assumptions 1 to 3 for every number of hidden layers. It concerns the flow in transformed weights, which is the flow above with identity input.

For N ≥ 3, square layers, X = I and invertible Y, [5, Corollary 2] gives the same conclusion assuming [6, Theorem 1.1]. Without [6], [3, Corollary 1] proves the conclusion for three layers and arbitrary data. For four layers with X = I, [4, Theorem 1(c)] proves it without [6] outside the regime (E) defined there in terms of the widths and the rank of Y.

## Idea of the proof

1. For N = 1 the flow is solved explicitly, and for N = 2 every bad critical point, meaning a critical point that is not a global minimizer, is a strict saddle. Let N ≥ 3 from here on. After a change of variables the loss is a constant plus half the squared distance from the product to a matrix M. Strict saddles attract only a null set of starts. Near a bad limit q with positive semidefinite Hessian, block elimination leaves a residual network whose product is zero at q. Its target T contains the positive singular values of M that the limit misses. Let K be the product of its middle layers.
2. For Theorem 2, compare positions and finitely many time derivatives. The first scale h₀ is the largest expansion rate λ. Further scales represent successively larger orders of magnitude of contracting eigenvalues of DV. Divide the kth derivative by the product of the first k scales. Non-oscillation [6] and the bounds on the scales give a finite limit for t h′/h for each scale h. Differentiate the tuple of position and scaled derivatives with respect to position, holding the scales fixed. Along each trajectory the image of this differential converges to a fixed plane. At a late time T, fix all local coordinates except those in the most expanding subspace. This defines a fibre. Within each of countably many classes, matching labels and sufficiently close scales keep the scaled differences near a common model plane. For distinct points of one fibre these differences start inside a cone where their projection onto the most expanding directions grows. They stay inside while the scales remain close. At times T exp(kA), record rounded values of log h after subtracting a common linear trend in log time for each scale. Matching records keep the scales close between samples. For large A, the growth in the number of records is outweighed by the decrease in the volumes of the balls covering their sets of free coordinates at T. Each fibre is therefore null. Fubini's theorem and the time maps give nullity of the starts.
3. For X ≠ 0, exclude stationary starts, starts converging to strict saddles and the exceptional sets of Lemma 2 in PROOF.md, over the countable cover of its Section 5. Consider a remaining trajectory with a nonminimizing limit q. Its largest expansion rate λ tends to zero. To apply Theorem 2, suppose for a contradiction that lim inf tλ ≤ 0. Along a sequence tending to infinity, max(0, λ) = o(1/t). Let s be the distance to q and e = L(W(t)) − L(q). Evaluate K and the residual loss Hessian at the nearby point obtained by setting the fast coordinates to zero while keeping the corrected slow coordinates fixed. Let ν be the magnitude of the negative part of the least eigenvalue of this Hessian. Along the sequence, ν = o(e/s²), ν² = o(e) and |K| = O(ν). If dK(q) were nonzero, the endpoint estimates would make the term pairing the residual product with its target o(e), although its contribution to the loss is asymptotic to e. Thus dK(q) = 0.
4. In this case the first middle layers have product zero at q, and so do the last ones, with no layer in common. Each of the two groups has a variation of size O(s) that reproduces K to first order, and together they reproduce K to second order. The mixed second derivative of the residual loss in these two variations is asymptotic to e. Each individual layer component of either variation changes K to first order by O(|K|). Since the product is affine in that layer, the residual Hessian plus ν times the identity has quadratic value O(|K|² + νs²) = o(e) on each component. Cauchy-Schwarz and summation give o(e) for the mixed value of the residual Hessian plus ν times the identity. The two variations have disjoint supports, so the identity term does not contribute, and the mixed second derivative of the residual loss is o(e). This contradiction proves lim inf tλ > 0. Theorem 2 now gives nullity of the remaining starts with bad limits.

The complete proofs are in [PROOF.md](PROOF.md).

## Scope

- Independent concurrent work [7] proves convergence to a global minimizer from almost every start for every depth N ≥ 2, all widths and all data, also using the non-oscillation theorem of [6]. It shows that the starts with a bad limit have packing dimension at most D − 1, with D the dimension of the weight space, which implies measure zero, and that this bound is attained for suitable data. Its main theorem and the two conjectures it implies are verified in Lean, together with the Lean proof of the non-oscillation theorem by the authors of [6].
- Theorems 2 and 3 and the corollary use [6, Theorem 1.1]. The authors of [6] provide a Lean formalization of that theorem. The results here are written proofs, without a Lean formalization.
- The null set of starts may depend on the data. The theorems are about gradient flow (continuous time). Gradient descent with a finite step size is not treated here; for three layers with steps under a small-step condition see [linear-networks-gradient-descent](../linear-networks-gradient-descent/README.md). The theorems give no general rate of convergence to a global minimizer. An exponential rate from almost every start is shown in [linear-networks-exponential-rate](../linear-networks-exponential-rate/README.md), assuming [6, Theorem 1.1] for three or more layers.
- `sim/check_general_widths.py` tests the reduction of the data, the loss formula in block coordinates without the treatment of tied singular values, and the Hessian formula at constructed examples of bad points. It samples the constants in two of the estimates for five layers. `sim/check_middle_product.py` tests the two variations of step 4 on random products of two to six middle layers. Along one numerical solution in four variables, `sim/check_limit_plane.py` checks that the gap between the image of the scaled differential and the plane constructed from the current spectral data decreases at six sample times. The scripts do not test the comparison of solutions or the statements about null sets.

## Use of AI

The proofs and the scripts were developed with the help of Claude (Anthropic).

## References

[1] B. Bah, H. Rauhut, U. Terstiege, M. Westdickenberg. *Learning deep linear neural networks: Riemannian gradient flows and convergence to global minimizers.* Information and Inference 11, 2022. arXiv:1910.05505.

[2] Y. Chitour, Z. Liao, R. Couillet. *A geometric approach of gradient descent algorithms in linear neural networks.* arXiv:1811.03568.

[3] [Three-layer linear networks](../linear-networks-three-layers/README.md).

[4] [Four-layer linear networks](../linear-networks-four-layers/README.md).

[5] [Square linear networks of every depth and width](../linear-networks-every-depth/README.md).

[6] T. Do, A. Jentzen, B. Kuckuck. *Non-oscillation of gradient trajectories for definable potentials.* arXiv:2612.33902, 2026.

[7] L. Osman. *Almost-everywhere global convergence of deep linear gradient flow with arbitrary data.* Zenodo, 2026. doi:10.5281/zenodo.25726361. https://github.com/frostlinex/deep-linear-global-convergence
