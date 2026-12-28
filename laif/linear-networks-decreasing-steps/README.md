# Gradient descent with steps of order 1/k on linear networks of every depth: assuming a non-oscillation theorem, almost every start leads to a global minimizer

Written 28 Dec 2026.

Status: Proof.paper; the theorem assumes [3, Theorem 1.1].

A linear network of any depth and any widths is trained by gradient descent on the squared loss with inputs X and targets Y. The step sizes are bounded by a constant times 1/k, and their sum is infinite. Assuming the non-oscillation theorem [3, Theorem 1.1] for gradient flows, almost every start in a given bounded set leads to a global minimizer, for all X and Y, when the steps also stay below an explicit bound. For X of full row rank, under the step size condition of [1] and for steps between c/k and C/k with constants 0 < c ≤ C, this gives the conclusion conjectured in [1]. Constant steps are not covered here.

| Squared loss, gradient descent, X of full row rank, almost every start in a bounded set | Earlier results | Here |
|---|---|---|
| Two layers | Convergence to a global minimizer [1, 2] | Also covered by the proof, for steps O(1/k), assuming [3, Theorem 1.1] |
| Three or more layers | The limiting product minimizes the loss among matrices of its own rank k [1, 2]. Convergence to a global minimizer was conjectured for constant steps and for steps that tend to zero not faster than C/k [1, 2]. It holds for three layers, for four layers and almost every Y, and in further cases [4]. | Convergence to a global minimizer for every depth, all widths and every Y, for steps O(1/k), assuming [3, Theorem 1.1] |

## Setting

Let W_i be a real d_i × d_{i−1} matrix for i = 1, …, N. For X with d₀ rows and Y with d_N rows, and equally many columns, let

L(W) = ½ |W_N ⋯ W₁X − Y|², W(k+1) = W(k) − η_k ∇L(W(k)), t_k = η₁ + … + η_{k−1}.

The norm | · | is the Frobenius norm. The steps η_k > 0, k = 1, 2, …, are fixed in advance. Let B be a bounded set of starts. Almost every start means all starts outside a set of Lebesgue measure zero, which may depend on the data and the steps.

The steps satisfy one of two bounds from [4]. The first is η_k < η₀(B) with an explicit η₀(B) > 0, for arbitrary X and Y. The second is the step size condition of [1], for X of full row rank. Both are written out in [PROOF.md](PROOF.md), Sections 1 and 2.

## Results

**Theorem.** Assume [3, Theorem 1.1]. Let N ≥ 2, let all widths and X, Y be arbitrary, and let the steps satisfy one of the two bounds, Σ η_k = ∞ and η_k = O(1/k). Then almost every start in B converges to a global minimizer of L.

The condition η_k = O(1/k) can be replaced by the weaker condition

η_k ≤ C exp(−c t_k^α) for all large k, with α = 1 − 1/(2N − 2) and some C, c > 0.

It includes steps of order (log k)^b / k for b ≤ 1/(2N − 3). Constant steps and steps of order k^(−a) with a < 1 do not satisfy it.

## Idea of the proof

1. Every sequence is bounded and converges to a critical point. Multiplying the gradients of the layers gives an inequality between the gradient and the loss with an exponent that depends only on N. It bounds the distance to the limit by a constant times t_k^(−1/(2N−2)).
2. At a limit that is not a global minimizer the Hessian can be assumed positive semidefinite, and so can its first variation along the scaled limit direction on the kernel. Limits that violate either condition have a null set of starts. Split the space into the directions in which the Hessian is positive and its kernel. Along the kernel the field changes only slowly.
3. The error of one step against the flow over the same time is of order η_k². For the steps considered here it decays faster than nearby flow lines can separate. So there is a flow line that stays close to the sequence and has the same limit.
4. On each of countably many sets of tails starting at a common index J, the distance between the corresponding flow starts is at least half the distance between the iterates at J. Thus a null set of flow starts gives a null set of iterates at J. Pulling back through the first J−1 steps gives a null set of starts of gradient descent.
5. For the flow, almost every start converges to a global minimizer [5]. This is the only place where [3, Theorem 1.1] is used.

The complete proof is in [PROOF.md](PROOF.md).

## Scope

- The theorem uses [3, Theorem 1.1] through [5]. The authors of [3] provide a Lean formalization of that theorem. The result here is a written proof, without a Lean formalization.
- Constant steps are not covered here. For N ≥ 4, if the effective target M defined in Section 2 of [PROOF.md](PROOF.md) has full row or column rank, the decay condition above can be relaxed by taking α = 1 − 1/(N−2). See [4] for results on constant and more slowly decreasing steps in special cases.
- For almost every start in B, the distance to the limiting global minimizer is O(t_k^(−1/(2N−2))). The exceptional set may depend on the steps.

## Related work

A strict saddle is a critical point whose Hessian has a negative eigenvalue. For C² losses and steps that tend to zero and are at least of order 1/k, gradient descent avoids strict saddles from almost every start under conditions on the step maps. In [6] this is shown for functions with Lipschitz gradient, saddles with an invertible Hessian and step maps that are diffeomorphisms. In [7] the saddles may be non-isolated, and preimages of null sets under the step maps have to be null sets. For three or more layers the loss can also have critical points that are neither global minimizers nor strict saddles. For scalar weights and X = Y = 1, all weights zero is an example. The proof here deals with such points by comparison with the flow.

## Use of AI

The proof was developed with the help of Claude (Anthropic).

## References

[1] G. M. Nguegnang, H. Rauhut, U. Terstiege. *Convergence of gradient descent for learning linear neural networks.* Advances in Continuous and Discrete Models, 2024. arXiv:2108.02040. The conjecture follows Theorem 2.6 of the arXiv version.

[2] G. M. Nguegnang. *Convergence analysis of training deep linear neural networks.* Doctoral thesis, LMU Munich, 2026. doi:10.5282/edoc.37407. Theorem 4.3.6.

[3] T. Do, A. Jentzen, B. Kuckuck. *Non-oscillation of gradient trajectories for definable potentials.* arXiv:2612.33902, 2026.

[4] [Gradient descent on linear networks with three and more layers](../linear-networks-gradient-descent/README.md).

[5] [Linear networks of every depth with general widths](../linear-networks-general-widths/README.md).

[6] I. Panageas, G. Piliouras, X. Wang. *First-order methods almost always avoid saddle points: the case of vanishing step-sizes.* Advances in Neural Information Processing Systems 32, 2019. arXiv:1906.07772.

[7] A.-A. Muşat, N. Boumal. *A non-autonomous center-stable set theorem for saddle avoidance in optimization.* arXiv:2603.02782, 2026.
