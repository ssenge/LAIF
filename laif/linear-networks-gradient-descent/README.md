# Gradient descent on linear networks with three layers, and with four layers for almost every target, converges to a global minimizer from almost every start

Written 28 Dec 2026.

Status: Proof.paper.

A linear network is trained by gradient descent on the squared loss with inputs X and targets Y. For two layers it is known that almost every start leads to a global minimizer [1, 7]. The same was conjectured for three or more layers in [1, 7]. Here it is proved for three layers, for all widths, under the step size condition of [1], for constant steps and for steps that tend to zero not faster than C/k. For four layers it is proved for all widths, fixed X and almost every target Y. For every number of layers N ≥ 2, fixed X ≠ 0 and almost every target Y, almost every start fails to converge to a point with W_N ⋯ W₁X = 0. This holds under the step conditions of Theorem 1 with N in place of 3 (X of full row rank) and under those of Theorem 2. If in addition one of d₁, …, d_N or the rank of X is one, almost every start converges to a global minimizer. For gradient flow, the limit of small steps, the same question was raised in [2]. It is answered for every depth in [4], assuming a non-oscillation theorem for gradient flows. No such assumption is used here.

| Squared loss, gradient descent, X of full row rank, almost every start in a bounded set | Earlier results [1, 7] | Here |
|---|---|---|
| Two layers | Convergence to a global minimizer | Also covered by the proof |
| Three layers | The limiting product minimizes the loss among matrices of its own rank k [1, 7]. Convergence to a global minimizer was conjectured [1, 7]. | Convergence to a global minimizer, for all widths and every Y, under the same step size condition |
| Four layers | As for three layers | Convergence to a global minimizer, for all widths, fixed X and almost every Y, under the same step size condition |
| Five or more layers | As for three layers | For all widths, fixed X and almost every Y: the starts that converge to a point with W_N ⋯ W₁X = 0 form a null set. Convergence to a global minimizer if in addition one of the widths is one, and in the cases of Theorems 3 and 5 |

## Setting

Let W_i be a real d_i × d_{i−1} matrix for i = 1, …, N. For X with d₀ rows and Y with d_N rows, and equally many columns, let

L(W) = ½ |W_N ⋯ W₁X − Y|², W(k+1) = W(k) − η_k ∇L(W(k)).

The norm | · | is the Frobenius norm and ‖ · ‖ is the spectral norm. The steps η_k > 0, k = 1, 2, …, are fixed in advance. Almost every start means all starts outside a set of Lebesgue measure zero, which may depend on the data and the steps.

The step size condition of [1] reads as follows. Let X have full row rank and let B be a bounded set of starts. Put L_B = sup_B L and M_B = (√(2L_B) + ‖Y‖)/σ_min(X), where σ_min(X) > 0 is the smallest of the d₀ singular values of X. Suppose that ‖W_{j+1}ᵀW_{j+1} − W_jW_jᵀ‖ ≤ αδ on B for all j < N, with δ > 0 and 0 ≤ α < 1. Put K = M_B^(2/N) + (N+1)²δ and B_δ = 2eN K^(N−1) ‖X‖² + √e N K^(N/2−1) ‖XYᵀ‖. Then the condition is

(L) η_k ≤ 2(1−α)δ / (4L_B + (1−α)δB_δ) for all k,

and the steps are either constant, or satisfy η_k ≥ C/k for some C > 0 and η_k → 0.

## Results

**Theorem 1.** Let N = 3, let X have full row rank and let the steps satisfy the condition above. Then almost every start in B converges to a global minimizer of L. This is the case N = 3 of the conjecture stated after Theorem 2.6 of [1].

**Theorem 2.** Let N, X and Y be arbitrary and let B be bounded. There is an explicit η₀(B) > 0, given in formula (1) of [PROOF.md](PROOF.md), such that for all steps 0 < η_k < η₀(B) with Σ η_k = ∞ every start in B converges to a critical point. For N ≤ 3 almost every start in B converges to a global minimizer.

**Theorem 3.** Let d = rank X > 0, let U be a d₀ × d matrix whose orthonormal columns span the column space of X, and put S = UᵀXXᵀU and M = Y XᵀU S^(−1/2). Almost every start in B converges to a global minimizer, under the conditions of Theorem 1 with N in place of 3 and also under the conditions of Theorem 2, in these cases:

- N = 2, for all widths and every Y,
- N = 4, and M has full row rank or full column rank, or the middle hidden width d₂ is one,
- any N, and Y Xᵀ = 0 or all hidden widths are one.

**Corollary (four layers, almost every target).** Let N = 4 and fix X ≠ 0. For almost every Y the matrix M has full rank, so Theorem 3 applies for all widths. If X has full row rank, this is the case N = 4 of the conjecture for almost every Y. The exceptional set of Y does not depend on B or the steps.

**Theorem 4 (limiting direction).** Let L be a real polynomial on ℝⁿ, let the steps be bounded by η̄ with Σ η_k = ∞, and let x(k+1) = x(k) − η_k∇L(x(k)) converge to q without reaching a critical point. Suppose that η̄ ‖D²L(q)‖ < 2 and |∇L(x(k))| = o(|x(k) − q|). Then the direction (x(k) − q)/|x(k) − q| converges, and the sum of its changes is finite. There are a rational p > 2 and l > 0 with L(x(k)) − L(q) ~ l |x(k) − q|^p, and, as k → ∞, |x(k) − q|^(2−p) is comparable to η₁ + … + η_{k−1}.

For gradient flows, the convergence of the direction is a classical conjecture of Thom that has been proved [3]. For gradient descent, limiting directions were studied in [5] at strongly convex minima and in [6] for generic functions. Theorem 4 treats the case of slow convergence, where the limiting direction lies in the kernel of the Hessian at q.

**Theorem 5 (further widths).** Let N ≥ 4. Almost every start in B converges to a global minimizer, under the conditions of Theorem 1 with N in place of 3 and also under the conditions of Theorem 2, in these cases:

- every pair of consecutive hidden widths contains a one, for every X and Y allowed by these conditions,
- N ≤ 6 and d₁ = d_{N−1} = 1, for every X and Y allowed by these conditions,
- N = 5 and two hidden widths are one, for fixed X ≠ 0 and almost every Y,
- d₁ = d_{N−1} = 1, or rank X = d_N = 1, for every N and all other widths, if in addition Σ η_k² (1 + t_k)^(−2/(N−2)) < ∞ with t_k = η₁ + … + η_{k−1}.

The last condition holds for steps η_k = c/√k and fails for constant steps. [PROOF_DEEPER.md](PROOF_DEEPER.md) gives more general conditions on the positions of the widths equal to one, among them the rank of M.

**Theorem 6 (every depth, limits with zero product).** Let N ≥ 2, let all widths be arbitrary, and let rank M = min(d_N, rank X) > 0, with M as in Theorem 3. Under the conditions of Theorem 1 with N in place of 3, and also under the conditions of Theorem 2, the starts in B that converge to a point with W_N ⋯ W₁X = 0 form a null set. If in addition one of rank X, d₁, …, d_N is one, almost every start in B converges to a global minimizer.

For fixed X ≠ 0 the rank condition on M holds for almost every Y. The exceptional set of Y does not depend on the hidden widths, the depth, B or the steps. Constant steps within the step bounds are included. The proof is in [PROOF_ZERO_PRODUCT.md](PROOF_ZERO_PRODUCT.md).

For gradient flow of a smooth function on a Riemannian manifold, Theorem 1.3 of [8] shows that the initial points whose flow converges to a tamed weakly strict saddle form a null set. Tamed is a condition on the lowest-order nonzero Taylor term at the saddle, and the class includes saddles with a degenerate Hessian. This is a result for gradient flow and is not used here.

## Idea of the proof

1. By [1] every start in B converges to a critical point. Only a null set of starts converges to critical points with a negative Hessian eigenvalue. For three layers there can be further critical points q that are not global minimizers and have a positive semidefinite Hessian. The remaining task is to show that they attract only a null set.
2. Near such a point the loss is described by a residual network with three factors X₃, X₂, X₁ and a target D of omitted singular values. At q the factor X₂ and the blocks of X₁ and X₃ that act on D vanish. Eliminate the directions in which the Hessian is positive. Iterates that never come close to the resulting surface, compared with the size of the gradient there, converge exponentially fast in the elapsed time η₁ + … + η_{k−1}, and their starts form a null set. The others follow the surface slowly, so Theorem 4 gives a limiting direction.
3. The loss is a quadratic polynomial in the middle factor X₂. Scaling X₂ by a factor λ changes the loss, to first order at λ = 1, at a rate at least equal to the excess loss. Combined with Theorem 4 this shows that X₂ is not negligible: its component of the limiting direction is not zero.
4. The first nonconstant Taylor term of the loss on the surface is then a cubic. It contains the trace of the product of D, these two outer blocks and X₂. Changing the two outer blocks together gives this cubic a negative second derivative at the limiting direction.
5. Compare two iterations with nearby limiting points and directions. In the negative direction their difference grows by factors whose product is infinite, so it cannot stay bounded unless the two agree in a suitable projection. The starts converging to such points therefore lie, up to countably many pieces, on graphs of lower dimension, which are null sets.

For Theorem 5, widths equal to one cut the product into scalar chains with separate variables. Steps 4 and 5 are applied to the leading term of the product of these chains: the negative direction comes from a mixed second derivative of two factors, or from a single short chain. If the endpoint term vanishes in the limiting direction, the expansion in step 5 is taken in the joint positive spectral space of the endpoint form and the middle Hessian. The two cases with the series condition on the steps use in addition an estimate for the volume of a set of starts along the iteration.

For Theorem 6 the volume of a set of starts is followed along the iteration. Near a limit with zero product the loss of volume in one step of size η is at most of the order of η times the sum of the squared Hessian and the squared gradient. This holds because the product is linear in each weight entry, so that the Laplacian of the loss is the squared norm of the derivative of the product, and the rank condition on M bounds this near such a limit by the gradient and the Hessian. Where the Hessian is large compared with the gradient, it has a negative eigenvalue of comparable size, so nearby starts separate exponentially fast and only a small set of them can stay close to each other for long. A count of the time intervals on which this happens shows that the total loss of volume is finite for almost every start whose iterates stay in a small ball around the limit. A set of positive volume can therefore not be compressed onto the set where the product vanishes.

The complete proofs are in [PROOF.md](PROOF.md), in [PROOF_DEEPER.md](PROOF_DEEPER.md) for the corollary and Theorem 5, and in [PROOF_ZERO_PRODUCT.md](PROOF_ZERO_PRODUCT.md) for Theorem 6. They use static facts about the loss from [4] and, under condition (L), the boundedness and convergence results of [1].

## Scope

- For four layers, targets with rank-deficient M outside the cases above are not covered here. For five or more layers, limits with a nonzero product outside the cases of Theorems 3, 5 and 6 and the conditions of [PROOF_DEEPER.md](PROOF_DEEPER.md) are not covered.
- The results are written proofs, without a Lean formalization. Theorems 1 to 3, 5 and 6 give no rate of convergence. The condition (L) of [1] allows only small steps, and the theorems say nothing about larger ones.
- `sim/check_descent.py` concerns three layers. It checks the descent inequality under (L) on random starts with X = I and widths 2 and 3, follows starts near four critical points that are not global minimizers until the loss is below 0.001, and compares Theorem 4 with two polynomials in the plane. It does not test the statements about null sets.

## Use of AI

The proofs and the script were developed with the help of Claude (Anthropic).

## References

[1] G. M. Nguegnang, H. Rauhut, U. Terstiege. *Convergence of gradient descent for learning linear neural networks.* Advances in Continuous and Discrete Models, 2024. arXiv:2108.02040 (theorem numbers as in the arXiv version).

[2] B. Bah, H. Rauhut, U. Terstiege, M. Westdickenberg. *Learning deep linear neural networks: Riemannian gradient flows and convergence to global minimizers.* Information and Inference 11, 2022. arXiv:1910.05505.

[3] K. Kurdyka, T. Mostowski, A. Parusiński. *Proof of the gradient conjecture of R. Thom.* Annals of Mathematics 152, 2000.

[4] [Linear networks of every depth with general widths](../linear-networks-general-widths/README.md).

[5] S. Chen, X. Li, J. Peng, Y. Zhao. *On the convergence direction of gradient descent.* International Conference on Learning Representations, 2026.

[6] P. Bégout, J. Bolte, T. Mariotti, F. J. Silva Álvarez. *Gradient extremals, talwegs, valleys, and directional alignment for generic gradient descent.* arXiv:2604.11213, 2026.

[7] G. M. Nguegnang. *Convergence analysis of training deep linear neural networks.* Doctoral thesis, LMU Munich, 2026. doi:10.5282/edoc.37407. Theorem 4.3.6.

[8] E. M. Achour, U. L. Hryniewicz, M. Westdickenberg. *Avoidance of non-strict saddle points by blow-up.* arXiv:2511.23268, 2025.
