# Deep linear networks: assuming a non-oscillation theorem, gradient flow reaches a global minimizer exponentially fast from almost every start

Written 28 Dec 2026.

Status: Proof.paper; Theorem 1 assumes [2, Theorem 1.1]. Theorems 2 and 3, the corollary and the proposition do not.

A linear network of any depth and any widths is trained by gradient flow on the squared loss with inputs X and targets Y. Assuming the non-oscillation theorem [2, Theorem 1.1], for all X and Y the loss approaches its minimum exponentially fast from almost every start. The rate depends on the start. For two layers the assumption is not needed. Some exceptional starts give only polynomial decay.

| Squared loss, gradient flow | Earlier results | Here |
|---|---|---|
| Two layers | Convergence to a global minimizer from almost every start for X of full row rank [3]. Exponential rate from every start for which the covariance of the stacked incoming and outgoing weights of the hidden neurons has a positive support gap [4]. A positive definite covariance suffices, so this covers almost every start when the hidden width is at least p₀ + p₂, with p₀ and p₂ the input and output dimension. For gradient descent with small steps on matrix factorization, linear rate from almost every start of the form (M A, B), with M the matrix to factorize and (A, B) in a bounded open set [5, Theorem 4.15]. | Exponential rate from almost every start, for all widths and all X and Y |
| Three or more layers | Convergence to a global minimizer from almost every start, assuming [2, Theorem 1.1] in general [1]. Exponential rates for three layers with X Xᵀ = I in some cases [6], and for depth at least three with a layer of width one, X Xᵀ = I, distinct singular values of Y Xᵀ and a set of balanced starts [8]. | Exponential rate from almost every start, for every depth, all widths and all X and Y, assuming [2, Theorem 1.1] |

If all hidden widths are at least the input dimension p₀ and rank(Y P_X) is the output dimension, with P_X the projection onto the row space of X, every global minimizer has Kurdyka-Łojasiewicz exponent 1/2 [5, Proposition 4.19]. Gradient flow solutions converging to such a minimizer converge exponentially. In this case the exponential rate from almost every start follows from the convergence results in the table: for two layers when X has full row rank [3], and for more layers assuming [2, Theorem 1.1] [1]. The results here also cover narrow layers, targets of lower rank and, for two layers, X without full row rank. If rank(Y Xᵀ) is at least the smallest of rank X and the other widths, this also follows from independent concurrent work [10].

Related work on gradient descent for matrix sensing with two factors gives exponential rates with high probability from small imbalanced random starts [7].

## Setting

Let N ≥ 1, let p₀, …, p_N be positive integers, and let W_i be a real p_i × p_{i−1} matrix. For X with p₀ rows and Y with p_N rows, and equally many columns, let

L(W) = ½ |W_N ⋯ W₁X − Y|²

with the Frobenius norm. The flow is W′ = −∇L(W). Almost every start means all starts outside a set of Lebesgue measure zero. The minimum of L is taken over all weights and can be positive.

A global minimizer q is Morse-Bott if the critical points near q form a smooth manifold whose tangent space at q is the kernel of the Hessian of L at q. The loss then grows quadratically in every direction transverse to the minimizers.

## Results

**Theorem 1.** Assume [2, Theorem 1.1]. For every depth, all widths and arbitrary X and Y, almost every start gives a solution converging to a Morse-Bott global minimizer W_∞. There are C, c > 0 depending on the start with

L(W(t)) − min L ≤ C e^(−ct) and |W(t) − W_∞| ≤ C e^(−ct) for all t ≥ 0.

**Theorem 2.** For two layers the conclusion of Theorem 1 holds without the assumption, for all widths and arbitrary X and Y.

**Theorem 3 (a rank test).** Let d = rank X > 0, d₀ = d and d_i = p_i for i ≥ 1, let ρ = rank(Y Xᵀ) and let b be the smallest of d₀, …, d_N. At a global minimizer put l_i = rank(W_i ⋯ W₁X) and s_i = rank(W_N ⋯ W_{i+1}), with l₀ = d, s_N = d_N and s₀ = min(b, ρ).

- If b ≤ ρ, every global minimizer is Morse-Bott.
- If ρ < b, put m_i = l_{i−1} − l_i, n_i = s_i − s_{i−1} and h_i = d_i − l_i − s_i + ρ. The minimizer is Morse-Bott exactly when there is no pair 1 ≤ i < j ≤ N with m_i n_j > 0 and h_i h_{i+1} ⋯ h_{j−1} > 0.

PROOF.md also gives the rank of the Hessian in both cases.

**Corollary.** For three layers with Y Xᵀ = 0 and a hidden layer of width one, the conclusion of Theorem 1 holds without the assumption.

**Proposition.** For every N ≥ 2 and a > 0 there are data and a start with

L(W(t)) − min L = ½ (a^(−(2N−2)) + (2N−2)t)^(−N/(N−1)).

So "almost every start" cannot be replaced by "every start that converges to a global minimizer".

## Idea of the proof

1. If the limit is Morse-Bott, the gap f = L − min L satisfies f′ = −|∇L|² ≤ −cf near it, and both bounds follow. By [1], almost every start converges to a global minimizer (for three or more layers this uses the assumption). It remains to exclude limits that are not Morse-Bott.
2. If ρ < b, coordinates near a minimizer split off the retained singular directions and leave a residual product P of the layers, which has the form P = T(y + R) with T invertible. Here y consists of free coordinates, and the entries of R are products of an entrance block A, some middle layers and an exit block B. All A and B vanish at the limit and at every nearby minimizer with the same prefix and suffix ranks l_i and s_i. The minimizer is Morse-Bott exactly when R vanishes identically, which gives the rank test.
3. Solutions that converge exponentially to minimizers that are not Morse-Bott form a null set. They are determined, with Lipschitz dependence, by their limit and by their initial components in the directions of positive curvature. The limits lie in the zero set of a nonzero polynomial in the remaining coordinates.
4. Suppose the convergence is slower than exponential. Then |∇L|² = o(f), and the other coordinates contribute to the loss only in lower order. Replace A by e^τ A and B by e^(−τ) B. This leaves the loss unchanged. Differentiating twice shows that the Hessian of L has the value −4f + o(f) on the velocity of this curve, whose length is at most a constant times the distance s to the limit. Non-oscillation [2, Theorem 1.1] gives s² ≤ Ctf. The largest expansion rate of the flow is therefore at least c/t, and by [1, Theorem 2], which also assumes [2, Theorem 1.1], such starts form a null set.
5. For two layers R = BA is a single product. After rescaling with the square root of the time, slow solutions converge to a critical point of a quartic function minus a quadratic form. The direction of step 4 makes differences of two such solutions grow, which again leaves only a null set.

The complete proofs are in [PROOF.md](PROOF.md). They use results of [1].

## Scope

- Independent concurrent work [10] proves convergence to a global minimizer from almost every start for every depth N ≥ 2, all widths and all data, also using the non-oscillation theorem of [2]. It shows that the starts with a bad limit have packing dimension at most D − 1, with D the dimension of the weight space, which implies measure zero, and that this bound is attained for suitable data. Its main theorem and the two conjectures it implies are verified in Lean, together with the Lean proof of the non-oscillation theorem by the authors of [2]. On the speed, it shows that every solution converging to a global minimizer does so exponentially if rank(Y Xᵀ) is at least the smallest of rank X and the other widths, which is the first case of Theorem 3. Together with its convergence theorem this gives an exponential rate from almost every start in that case. For a smaller rank of Y Xᵀ it gives the bound O(t^(−N/(N−1))) for the gap along every such solution; the Proposition above shows that this order is attained, and Theorem 1 gives an exponential rate from almost every start also for smaller rank.
- Theorem 1 uses [2, Theorem 1.1]. The authors of [2] provide a Lean formalization of that theorem. The results here are written proofs, without a Lean formalization.
- The constants C and c depend on the start, and no lower bound for c is given. The theorems are about gradient flow (continuous time). For gradient descent on three layers, convergence without a rate is treated in [9].
- `sim/check_rank_test.py` compares the rank formula and the rank test with independent computations modulo a prime at minimizers with ρ < b, X = I and Y equal to the product of the weights. It covers all networks of two or three layers with widths up to three and of four layers with widths up to two. Up to a change of basis in each layer there are 3239 such minimizers in total. `sim/check_flow.py` follows, for X = I and targets of rank zero or one, nine random starts with two to four layers until the gap is 1e-20. The decay rate changes by less than 1% while the gap falls from 1e-12 to 1e-20. It also confirms the formula of the proposition for two to four layers. The scripts do not test the statements about null sets.

## Use of AI

The proofs and the scripts were developed with the help of Claude (Anthropic).

## References

[1] [Linear networks of every depth with general widths](../linear-networks-general-widths/README.md).

[2] T. Do, A. Jentzen, B. Kuckuck. *Non-oscillation of gradient trajectories for definable potentials.* arXiv:2612.33902, 2026.

[3] B. Bah, H. Rauhut, U. Terstiege, M. Westdickenberg. *Learning deep linear neural networks: Riemannian gradient flows and convergence to global minimizers.* Information and Inference 11, 2022. arXiv:1910.05505.

[4] S. Zhang, G. Peyré. *Global exponential convergence of two-layer linear network training.* arXiv:2610.09356, 2026.

[5] C. Josz, W. Ouyang. *Computing Kurdyka-Łojasiewicz exponents via composition and symmetry.* arXiv:2602.22553, 2026.

[6] [Three-layer linear networks](../linear-networks-three-layers/README.md).

[7] N. Xiong, L. Ding, S. S. Du. *How over-parameterization slows down gradient descent in matrix sensing: the curses of symmetry and initialization.* arXiv:2310.01769, 2023. Theorems 8 and 9.

[8] K. Chen, D. Lin, Z. Zhang. *Global convergence analysis of deep linear networks with a one-neuron layer.* arXiv:2201.02761, 2022. Theorems 4.8 and 4.9.

[9] [Gradient descent on three-layer linear networks](../linear-networks-gradient-descent/README.md).

[10] L. Osman. *Almost-everywhere global convergence of deep linear gradient flow with arbitrary data.* Zenodo, 2026. doi:10.5281/zenodo.25726361. https://github.com/frostlinex/deep-linear-global-convergence
