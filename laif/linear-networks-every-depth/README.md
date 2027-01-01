# Square linear networks of every depth and width: gradient flow reaches a global minimum from almost every start

Written 28 Dec 2026.

Status: Proof.paper; assuming [6, Theorem 1.1] for Corollary 2.

A linear network with N layers of size n × n is trained by gradient flow to reproduce an invertible matrix M in the squared loss. For every width n and every depth N ≥ 3, the flow converges to a global minimizer from almost every start. Theorem 1 shows that among starts for which membership in each of a fixed family of sets eventually stabilizes, only a null set can have a bad limit. By [6], membership stabilizes for every solution.

| Square layers, squared loss and invertible target | Earlier and concurrent results | Here |
|---|---|---|
| Any n ≥ 1 and N ≥ 3, almost every start | The limiting product minimizes the loss among matrices of its own rank [1]. Global convergence was conjectured in [1] and under extra assumptions in [2]. | Convergence to a global minimizer using [6, Theorem 1.1] |
| Every solution converging to a bad point q with positive semidefinite Hessian | These powers are not stated in [1, 2]. They follow by integration from the gradient inequality of independent concurrent work [10, Proposition 10.1]. | Excess over L(q) is O(t^(−N/(N−2))). Distance to q is O(t^(−1/(N−2))). If only k < N layers of q are singular, the faster powers of Theorem 2 hold. |

## Setting

Let N ≥ 3 and n ≥ 1, let W₁, …, W_N and M be real n × n matrices with M invertible, and

L(W) = ½ |W_N ⋯ W₁ − M|²

with the Frobenius norm. The flow is W′ = −∇L(W). A set of starts is null if it has Lebesgue measure zero. The minimum of L is zero. A critical point is bad if it is not a global minimizer.

Bad critical points whose Hessian has a negative eigenvalue attract only a null set of starts. With at least three layers there are also bad critical points with positive semidefinite Hessian, for example all layers zero. They need another argument.

## Results

**Theorem 1.** There is a countable family 𝒜 of semialgebraic sets of weights, fixed before any start is chosen, with the following property. The starts whose solution converges to a bad critical point, and for which each set of 𝒜 eventually contains the solution or eventually does not, form a null set.

**Corollary 2.** For every N ≥ 3, n ≥ 1 and invertible M, almost every start converges to a global minimizer. By [6, Theorem 1.1], along any solution of this polynomial gradient flow the times of membership in any semialgebraic set form a finite union of intervals and points. This also follows from [7, Corollary 1.3] since every solution converges.

**Theorem 2.** Near a bad critical point q with positive semidefinite Hessian and k singular layers, one has 3 ≤ k ≤ N and |∇L(W)| ≥ c |L(W) − L(q)|^(1−1/k). For each k the exponent is the best possible. A solution that converges to q satisfies L(W(t)) − L(q) = O(t^(−k/(k−2))) and |W(t) − q| = O(t^(−1/(k−2))).

Theorems 1 and 2 do not use [6] or [7].

## Idea of the proof

1. At a bad limit of product rank r with positive semidefinite Hessian, the residual network has width n−r and zero product. Its Hessian H vanishes there and satisfies 0 ≤ tr H ≤ C|H|² nearby. When present, the contracting coordinates are forced by the residual gradient. Tails on which they dominate decay exponentially and arise from a null set of starts.
2. On the remaining nonstationary tails with stabilized tests, h = |H| is positive and H/h tends to a matrix of norm one and trace zero. It has eigenvalues of both signs. After accounting for the metric, the residual flow has an expanding direction with rate comparable to h.
3. Compare two tails at a small common scale σ close to both values of h. Suppose the derivatives of their residual velocities divided by σ are close to the same matrix D. A common label from a finite list then makes the residual velocity difference close to σD times the coordinate difference. If the expanding component dominates initially, it grows while these conditions hold.
4. Fix the comparison data and all coordinates outside the expanding block at a common time. If th tends to a positive finite limit, a narrow common band for th leaves at most one point in each fibre. If th tends to infinity, group points in each fibre by recording which interval contains log h at m successive times. The interval index stays fixed or falls by one at each step. With the initial index fixed, there are at most 2^m groups and their diameters shrink faster than 2^(−m). Each fibre is null, so the sets of starts are null by integration over the fixed coordinates and a countable union.
5. Stabilization of the tests in 𝒜 gives limits for the normalized derivatives and controls how h decreases. It also gives a band of scales on which one label applies throughout the tail. For Corollary 2, [6] supplies stabilization.

The complete proofs are in [PROOF.md](PROOF.md).

## Related results

- For three layers the conclusion holds for all training data and widths [3]. For four layers with a matrix target it holds outside regime (E) of [4], which depends on the widths and target rank. In particular it holds for every invertible target. Neither result uses [6]. For square layers and an invertible target, [5] covers width two at every depth N ≥ 3 and excludes limiting product ranks 0 and n−1 for almost every start.
- The finiteness question answered in [6, 7] was raised in [8].
- Critical points without a negative Hessian eigenvalue are also studied by blow-up in [9], for general functions. Theorem 1.3 there gives a null set of starts converging to saddles of finite order under two conditions. On the unit sphere all critical points of the leading homogeneous term of the loss difference must be isolated. At each such point with non-negative value, the Hessian on the sphere must have a negative direction.

## Scope

- Independent concurrent work [10] proves convergence to a global minimizer from almost every start for every depth N ≥ 2, all widths and all data, also using the non-oscillation theorem of [6]. It shows that the starts with a bad limit have packing dimension at most D − 1, with D the dimension of the weight space, which implies measure zero, and that this bound is attained for suitable data. Its main theorem and the two conjectures it implies are verified in Lean, together with the Lean proof of the non-oscillation theorem by the authors of [6]. It also gives a gradient inequality with an explicit exponent near every critical point [10, Proposition 10.1]. The powers in the table, which are the case k = N of Theorem 2, follow from it by integration.
- Corollary 2 uses [6, Theorem 1.1]. The authors of [6] provide a Lean formalization of that theorem. Theorems 1 and 2 are written proofs, without a Lean formalization. They use classical theorems and results proved in [3], [4] and [5].
- All layers are square and M is invertible. The theorem is about gradient flow (continuous time). Gradient descent with a finite step size is not treated here; for three layers with steps under a small-step condition see [linear-networks-gradient-descent](../linear-networks-gradient-descent/README.md). No rate of convergence to the global minimizers is stated here. An exponential rate from almost every start is shown in [linear-networks-exponential-rate](../linear-networks-exponential-rate/README.md), assuming the non-oscillation theorem cited there for three or more layers.
- `sim/check_every_depth.py` tests the gradient formula, the cyclic trace inequality and the sharpness example. On three small networks it tests non-negativity of the trace, prints tr H / |H|² and tests the decrease of |g| / |H|. It estimates both decay rates on one balanced solution with n = 1 and N = 3.

## Use of AI

The proofs and the script were developed with the help of Claude (Anthropic).

## References

[1] B. Bah, H. Rauhut, U. Terstiege, M. Westdickenberg. *Learning deep linear neural networks: Riemannian gradient flows and convergence to global minimizers.* Information and Inference 11, 2022. arXiv:1910.05505.

[2] Y. Chitour, Z. Liao, R. Couillet. *A geometric approach of gradient descent algorithms in linear neural networks.* arXiv:1811.03568.

[3] [Three-layer linear networks](../linear-networks-three-layers/README.md).

[4] [Four-layer linear networks](../linear-networks-four-layers/README.md).

[5] [Linear networks of any depth](../linear-networks-any-depth/README.md).

[6] T. Do, A. Jentzen, B. Kuckuck. *Non-oscillation of gradient trajectories for definable potentials.* arXiv:2612.33902, 2026.

[7] Y. Ding. *Non-oscillation of real analytic gradient trajectories.* arXiv:2612.21513, 2026.

[8] K. Kurdyka, T. Mostowski, A. Parusiński. *Proof of the gradient conjecture of R. Thom.* Annals of Mathematics 152, 763-792, 2000.

[9] E. M. Achour, U. L. Hryniewicz, M. Westdickenberg. *Avoidance of non-strict saddle points by blow-up.* arXiv:2511.23268, 2025.

[10] L. Osman. *Almost-everywhere global convergence of deep linear gradient flow with arbitrary data.* Zenodo, 2026. doi:10.5281/zenodo.25726361. https://github.com/frostlinex/deep-linear-global-convergence
