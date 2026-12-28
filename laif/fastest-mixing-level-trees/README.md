# Fastest mixing chains on trees that never stay at an inner vertex

*28 December 2026*

**Setting.** A rooted tree has n ≥ 1 levels of edges, and every vertex of level i < n has m_i ≥ 1 children, with m_0 ≥ 2. A Markov chain moves along the edges or stays where it is, and it is reversible for a given law that has the same weight π_k on all vertices of level k. The weights need not be normalized. Its speed is measured by μ(P) = max(λ₂, -λ_N), where λ₂ is the second largest and λ_N the smallest eigenvalue. A chain is fastest mixing if μ is as small as possible.

Let P\* be the chain that never stays at an inner vertex, averaged over the vertices of each level. There is at most one such chain. It is computed from the root down: with the total weights Π_k = m_0 ⋯ m_{k-1} π_k (Π_0 = π_0) the flows between the levels are Q_1 = Π_0 and Q_{k+1} = Π_k - Q_k, and P\* exists if and only if all Q_k ≥ 0 and Q_n ≤ Π_n. Let p_k = Q_k/Π_k be the probability of a step up from level k.

It was asked in [1, Section 6] which trees have a fastest mixing chain that never stays at an inner vertex, with trees of this kind as the next case, and whether the conditions in [2, Section 7.2.2] on the weights are sufficient.

## Results

**Theorem 1 (criterion).** Let P\* exist and let all Q_k > 0. Let f be the eigenfunction of P\* for λ₂ on one branch, f_0 = 0 at the root, d_k = f_k - f_{k-1}, and compute w_n = 0, w_{k-1} = d_k² - w_k. Then P\* is fastest mixing if and only if -λ_N(P\*) ≤ λ₂(P\*) and w_k ≥ 0 for all k < n. In this case it is the only fastest mixing chain. If some Q_k = 0, P\* is not fastest mixing.

So for each tree the question is decided by one tridiagonal eigenvalue problem per end of the spectrum.

**Theorem 2 (the two ends of the spectrum).** If Π_1 ≥ 2Π_0 and Π_1 ≤ Π_2 ≤ ... ≤ Π_n, then -λ_N(P\*) ≤ λ₂(P\*), with equality only if all p_k = 1/2. In particular this holds for the uniform law.

**Corollary (uniform law).** If all m_i ≥ 2, then P\* is the only fastest mixing chain.

**Theorem 3 (uniform law, levels with one child).**

| levels | P\* is fastest mixing if and only if |
|---|---|
| n ≤ 2 | always |
| n = 3 | m_1 ≥ 2, or m_0 = 2 |
| n = 4 | m_1, m_2 ≥ 2, or (m_0, m_1) = (2, 1), or m_1 = 2, m_2 = 1 and m_0 ≥ 2m_3 + 2 |
| any n | all w_k ≥ 0; this fails if m_i = 1 and m_{i-1} ≥ 3 for some 1 ≤ i ≤ n - 2 |

**Theorem 4 (conditions on the weights).** The sufficient conditions stated in [2, Section 7.2.2], in the form [1, (1.2)], are Π_1 > 2Π_0 and 2Π_{i-1}Π_{i+1} > Π_i² for 1 ≤ i < n. For n ≤ 2 they are sufficient for P\* to be the only fastest mixing chain. For n ≥ 3 exact examples suggest that they may need a further hypothesis. For n = 3, Π = (2, 5, 7, 5) satisfies them, and P\* has -λ_N > 37/40 > λ₂, while 0.997 P\* + 0.003 I has μ < 37/40. For n = 4, Π = (1, 3, 5, 5, 9) satisfies them, and P\* does not minimize λ₂. For every n ≥ 5 there are weights that satisfy them for which P\* does not exist. With the additional conditions p_k ≤ 1/2 for 3 ≤ k < n and Π_n ≥ Π_{n-1} they are sufficient for every n.

## Before and here

| | before | here |
|---|---|---|
| m_i = r ≥ 2 for all i, uniform law | P\* is the only fastest mixing chain [1, Theorem 1.2]; optimality stated for r ≥ 3 in [2, Section 7.2.2] | |
| m_i ≥ 2, uniform law | P\* minimizes an upper bound of 1/(1 - λ₂) [3, Theorem 4.3.4]; optimality stated in [2, Section 7.2.2] if m_0 ≥ 3 and 2m_i > m_{i-1} for 1 ≤ i < n | P\* is the only fastest mixing chain |
| levels with one child, uniform law | optimality stated for the path m = (2, 1, ..., 1) in [2, Section 7.3] | criterion; explicit for n = 3, 4 |
| weights π_k | sufficient conditions stated in [2, Section 7.2.2]; for n = 2 also in [2, Section 7.2.1, Case 4] | criterion; sufficient conditions with proof |
| -λ_N(P\*) ≤ λ₂(P\*) | conjectured with < in [3, Section 4.3.5] for m_i ≥ 2 and the uniform law; proved for m_i = r [1, Lemma 4.2]; announced in [4], according to [1], for all symmetric chains on trees with positive edge probabilities at most 1/2 | also for weights with Π_1 ≥ 2Π_0 and nondecreasing Π_k, and for p_k > 1/2 |

If negative entries P(x,x) are allowed, the optimal weights are in general different; for the uniform law they were studied in [5].

## Idea of the proof

The full proof is in [`PROOF.md`](PROOF.md), where the Corollary, Theorem 3 and Theorem 4 of this page are Corollary A, Theorem 4 and Theorem 5.

1. Averaging over the automorphisms of the tree reduces the problem to chains with one flow per level. As m_0 ≥ 2, λ₂ of each such chain is the largest eigenvalue of one tridiagonal matrix, and this eigenvalue is simple if all flows are positive. The same reduction is used in [2, Appendix D] and [1, Lemma 4.1].
2. If all w_k ≥ 0, one test function gives λ₂(P) ≥ λ₂(P\*) for every chain P, as in [1]. If some w_k < 0, the optimality conditions of the convex problem fail.
3. For Theorem 2, -λ_N(P\*) is shown to be the largest eigenvalue of the walk in which the probabilities up and down are exchanged. An identity for the two eigenvectors, with the coefficients 1 - p_k - p_{k+1} ≥ 0, then compares the two walks.

## Files

- [`PROOF.md`](PROOF.md): statements and proofs.
- [`sim/exact.py`](sim/exact.py): the examples of Theorem 4 in exact rational arithmetic.
- [`sim/check.py`](sim/check.py): numerical cross-check against a semidefinite program with one variable per edge, `python check.py seed seconds`. It needs numpy, cvxpy with Clarabel, and mpmath. It is not part of the proof. Cases in which the solver cannot separate P\* from the optimum are printed and decided with 60 digits.

## Scope

For the uniform law with n ≥ 5 and a level with one child the criterion decides each tree, but no explicit rule in the m_i is given. The case m_0 = 1 is treated only for the uniform law, where P\* is never fastest mixing. The proof is not formalized. To our knowledge the results are new where the last column of the table says so.

## References

1. D. Ireland. The fastest mixing Markov chain on complete binary trees. Hexagon 2612.07356v1, 2026.
2. S. Jafarizadeh. Fastest mixing reversible Markov chain: clique lifted graphs and subgraphs. IEEE Trans. Signal Inf. Process. Netw. 6 (2020), 88-104. Cited from arXiv:2501.02421.
3. F. Bénézit. Distributed average consensus for wireless sensor networks. Thesis no. 4509, EPFL, Lausanne, 2009. doi:10.5075/epfl-thesis-4509.
4. Z. He. Comparing the two spectral ends of a stochastic matrix on a tree. Note, 15 December 2026. Cited as reported in [1].
5. S. Jafarizadeh. Fastest distributed consensus averaging problem on perfect and complete n-ary tree networks. arXiv:1005.2662, 2010.
