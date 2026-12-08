# Quantum construction of (2k − 1)-spanners by clustering

Written 8 Dec 2026.

**Setting.** G is an undirected graph with n vertices, m edges and positive edge weights, given by adjacency lists: a query returns the degree d(v) of a vertex, or the i-th neighbour of v together with the weight of that edge. Ties between weights are broken by the vertex identifiers. As in [1], a quantum algorithm may use a quantum random access memory (QRAM) that reads classical data written during the run, and time counts queries, elementary gates and QRAM operations. For an integer k ≥ 2, a (2k − 1)-spanner of G is a subgraph H with the same vertices in which d_H(u, w) ≤ (2k − 1) d_G(u, w) for all u, w.

| | Problem | Previous best bound | This folder | Status |
|---|---|---|---|---|
| Thm 1 | (2k − 1)-spanner with O(k n^{1+1/k}) edges in expectation | Õ(k n^{1/k} √(mn)) time [1, Theorem 13]; O(km) classically [2] | Õ(k n^{1/(2k)} √(mn)) expected time | Claim; checked by script; counting steps in Lean |
| Cor 2 | 3-spanner (k = 2) | Õ(n √m) time [1] | Õ(n^{3/4} √m) expected time | Claim |

Theorem 1 gains a factor n^{1/(2k)} over [1] for every constant k, and it is polynomially below the classical O(km) whenever m ≥ n^{1+1/k+ε}. For k of order log n, the setting of the sparsification algorithm of [1], both bounds are Õ(√(mn)). Every (2k − 1)-spanner of a graph of girth above 2k has all its edges, so outputting one needs time of the order of the extremal number of such graphs; for stretch 7 and 8, Ω(n^{5/4}) queries are needed in the general graph model [3].

## 1. The clustering algorithm

The algorithm is the clustering algorithm of [2], run with quantum searches in place of the scan of each adjacency list. Write p = n^{−1/k}. A clustering C_i is a set of disjoint vertex sets, each with a centre; C_0 consists of all singletons. An edge is *alive* until it is deleted.

Phase i = 1, …, k − 1. All vertices act on the edges that are alive at the start of the phase. Each cluster of C_{i−1} is sampled independently with probability p; the sampled clusters form C_i. Every vertex v that is in a cluster of C_{i−1} but not in a sampled one looks at its alive edges:

- (a) if none of them leads to a sampled cluster, v adds the lightest alive edge to every adjacent cluster of C_{i−1}, deletes all its alive edges and leaves the clustering;
- (b) otherwise let e be the lightest alive edge from v to a sampled cluster c. Then v adds e, joins c in C_i, and for every adjacent cluster c' whose lightest alive edge to v is lighter than e it adds that edge; it deletes all edges to c and to these clusters c'.

At the end of the phase every alive edge with both ends in one cluster of C_i is deleted. In phase k, every vertex adds the lightest alive edge to every adjacent cluster of C_{k−1}.

By [2], the output H is a (2k − 1)-spanner with O(k n^{1+1/k}) edges in expectation.

## 2. Testing whether an edge is alive

For every vertex v and phase j the algorithm stores in QRAM the cluster cl_j(v) of v in C_j (or none) and the hash set D_j(v) of the clusters of C_{j−1} to which v deleted all edges in phase j.

**Lemma 1.** At the start of phase i, an edge {v, x} is alive if and only if both v and x lie in clusters of C_{i−1}, and for no j < i: cl_j(v) = cl_j(x), cl_{j−1}(x) ∈ D_j(v) or cl_{j−1}(v) ∈ D_j(x). Hence the test takes O(k) QRAM lookups.

*Proof.* An edge is deleted in exactly three ways: as an edge inside a cluster of C_j at the end of phase j; by one of its ends in step (a) or (b) of phase j, which deletes all edges from that end to the cluster of C_{j−1} of the other end; and, in step (a), together with all edges of a vertex that leaves the clustering, which is the second way for every adjacent cluster. A vertex that has left the clustering has no alive edges, so its edges fail the first condition. ∎

## 3. Searching one adjacency list

**Lemma 2.** In phase i < k, a vertex v carries out its step in Õ(k √(d(v)(a_v + 1))) time, where a_v is the number of edges it adds; in phase k the same holds with a_v the number of clusters adjacent to v.

*Proof.* The items are the d(v) list positions of v. Give the position of an edge {v, x} the type cl_{i−1}(x) and the value w(v, x) if the edge is alive, and the value +∞ otherwise; by Lemma 1 one item costs one query and O(k) lookups. Minimum finding [5] over the items whose type is sampled gives e and its weight w_0 in Õ(√d(v)), or reports that there is none (w_0 = +∞). The problem "find d smallest values of different type" is solved in O(√(d N)) queries on N items [4, Theorem 6], and its output contains, for every type whose minimum is among the d smallest type minima, that minimum. Run it with d = 1, 2, 4, … (once d exceeds d(v)/2, read the whole list instead, at cost O(d(v)) = O(√(d d(v)))) until the output has fewer than d finite values below w_0; it then holds the lightest edge of each of the a_v clusters lighter than w_0, and the cost is a geometric sum O(√(d(v)(a_v + 1))). Each run is repeated O(log n) times to make its error n^{−3}. ∎

## 4. The bound

**Theorem 1.** A (2k − 1)-spanner of G with O(k n^{1+1/k}) edges in expectation can be computed in Õ(k n^{1/(2k)} √(mn)) expected time.

*Proof.* Correctness and size are those of [2], since every step computes what the classical step computes. In phase i < k, order the clusters adjacent to v by their lightest alive edge to v. The sampling of phase i is independent of this order, and a_v is at most the number of clusters up to and including the first sampled one, so E[a_v] ≤ Σ_{j ≥ 0} (1 − p)^j = 1/p = n^{1/k}. In phase k, a_v is at most the number of clusters of C_{k−1}, which is n p^{k−1} = n^{1/k} in expectation. By Lemma 2 and the concavity of the square root, the expected time of phase i is Õ(Σ_v √(d(v)(n^{1/k} + 1))), and by the Cauchy-Schwarz inequality Σ_v √(d(v)) ≤ √(n · 2m). Summing over the k phases gives Õ(k² n^{1/(2k)} √(mn)), which is Õ(k n^{1/(2k)} √(mn)) since one may assume k ≤ log₂ n: a (2⌈log₂ n⌉ − 1)-spanner is a (2k − 1)-spanner for every larger k. The O(kn) searches each fail with probability at most n^{−3}, so all succeed with high probability. ∎

**Corollary 2.** A 3-spanner with O(n^{3/2}) edges in expectation can be computed in Õ(n^{3/4} √m) expected time.

Cutting a run off at four times its expected time and restarting it O(log n) times turns the expected bounds into bounds that hold with high probability.

## Scripts

`sim/lemmas.py` runs the algorithm of Section 1 exactly, with an explicit set of alive edges, on 300 random graphs with 5 to 40 vertices for k = 2, 3 and 4, with unit, tied and random weights. At the start of every phase it asserts that the test of Lemma 1 agrees with the alive set, and for every vertex that the doubling rule of Lemma 2 returns exactly the clusters lighter than w_0 and stops at d ≤ 2(a_v + 1); it then asserts stretch at most 2k − 1 for all 900 runs.

`sim/check.py` runs a simplified version of the clustering, without the deletions of earlier phases, on random graphs G(n, p) with 300 to 600 vertices and on the polarity graph of PG(2, 19) (381 vertices, no 4-cycles), with unit weights and with random weights, for k = 2 and 3. It asserts that every edge of G has stretch at most 2k − 1 in H, and it adds up the search cost of Lemma 2, Σ √(d(v)) + √(d(v)(a_v + 1)) over all vertices and phases. The ratio of this cost to k n^{1/(2k)} √(mn) lies between 1.0 and 1.6 on all 16 runs, and the ratio of |H| to k n^{1+1/k} lies between 0.25 and 0.6.

## Lean

`lean/QSpanner` (Lean 4, Mathlib revision pinned in `lean/lakefile.toml`) checks the counting steps.

- `geom_le_inv`: Σ_{j<N} (1 − p)^j ≤ 1/p for 0 < p ≤ 1, the bound E[a_v] ≤ n^{1/k} in Theorem 1.
- `sum_sqrt_le`: (Σ_v √(d(v)))² ≤ n Σ_v d(v), the Cauchy-Schwarz step.
- `doubling_sum`: if x_{j+1}² = 2 x_j² and all x_j ≥ 0, then Σ_{j ≤ J} x_j ≤ 4 x_J, the geometric sum of the doubling in Lemma 2.
- Non-vacuity: `geom_content` shows that `geom_le_inv` holds with equality for p = 1.

`lean/axioms.txt` lists the axioms of all four theorems: only `propext`, `Classical.choice` and `Quot.sound`.

**Not formalized:** Lemmas 1 and 2, Theorem 1 and Corollary 2 apart from the steps above; the clustering algorithm and its analysis [2], minimum finding [5] and the search for smallest values of different type [4] are cited.

## Use of AI

Claude Opus 5.5 (Anthropic) was used to develop the algorithm and proofs, to write the check script and the Lean file, and to draft the text.

## References

[1] S. Apers, R. de Wolf. Quantum speedup for graph sparsification, cut approximation and Laplacian solving. FOCS 2020. arXiv:1911.07306.

[2] S. Baswana, S. Sen. A simple and linear time randomized algorithm for computing sparse spanners in weighted graphs. Random Structures and Algorithms 30(4), 2007.

[3] Y. Chen, A. Mukherjee, M. Yang. Quantum query lower bounds for triangle-listing and spanners. arXiv:2609.37091.

[4] C. Dürr, M. Heiligman, P. Høyer, M. Mhalla. Quantum query complexity of some graph problems. SIAM J. Comput. 35(6), 2006. arXiv:quant-ph/0401091.

[5] C. Dürr, P. Høyer. A quantum algorithm for finding the minimum. arXiv:quant-ph/9607014.
