# Quantum construction of (2k − 1)-spanners by clustering

Written 8 Dec 2026.

**Setting.** G is an undirected graph with n vertices, m edges and positive edge weights, given by adjacency lists: a query returns the degree d(v) of a vertex, or the i-th neighbour of v together with the weight of that edge. Ties between weights are broken by the vertex identifiers. As in [1], a quantum algorithm may use a quantum random access memory (QRAM) that reads classical data written during the run, and time counts queries, elementary gates and QRAM operations. For an integer k ≥ 2, a (2k − 1)-spanner of G is a subgraph H with the same vertices in which d_H(u, w) ≤ (2k − 1) d_G(u, w) for all u, w.

| | Problem | Previous best bound | This folder | Status |
|---|---|---|---|---|
| Thm 1 | (2k − 1)-spanner with O(k n^{1+1/k}) edges in expectation | Õ(k n^{1/k} √(mn)) time [1, Theorem 13]; O(km) classically [2] | Õ(k n^{1/(2k)} √(mn)) expected time | Claim; checked by script; counting steps in Lean |
| Cor 2 | 3-spanner (k = 2) | Õ(n √m) time [1] | Õ(n^{3/4} √m) expected time | Claim |
| Thm 3 | Lower bound for any (2k − 1)-spanner, k ∈ {2, 3, 5}, n ≤ m ≤ n²/C | to our knowledge only output-size arguments; Ω(n^{5/4}) for stretch 7 and 8 in the general graph model [3] | Ω(min{m, √(m n^{1+1/k})}) queries | Claim; checked by script; steps in Lean |
| Cor 4 | (2k − 1)-spanner, k ∈ {2, 3, 5}, n ≤ m ≤ n²/C | Õ(k n^{1/k} √(mn)) [1]; O(km) [2] | Θ̃(min{m, √(m n^{1+1/k})}) queries and time; 3-spanners Θ̃(min{m, n^{3/4} √m}) | Claim |

Theorem 1 gains a factor n^{1/(2k)} over [1] for every constant k, and it is polynomially below the classical O(km) whenever m ≥ n^{1+1/k+ε}. For k of order log n, the setting of the sparsification algorithm of [1], both bounds are Õ(√(mn)). For k = 2, 3 and 5, Theorem 3 shows that Theorem 1 is optimal up to polylogarithmic factors whenever n^{1+1/k} ≤ m ≤ n²/C, and that the better of Theorem 1 and reading all lists is optimal whenever n ≤ m ≤ n²/C (Corollary 4). Its hard graphs hide each edge of a graph of large girth in one of s positions and use the two weights 1 and 2k; for unweighted graphs, Ω(n^{5/4}) queries are needed for stretch 7 and 8 in the general graph model [3].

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

## 5. A lower bound

For k ∈ {2, 3, 5} and a prime q, the incidence graph of a generalized (k + 1)-gon of order q (the projective plane, the generalized quadrangle W(q) and the split Cayley hexagon) is bipartite and (q + 1)-regular, has girth 2k + 2 and has N_q = 2(q^{k+1} − 1)/(q − 1) vertices; for k = 2 this is the classical incidence graph of PG(2, q), and for k = 3 and 5 see [7]. Call its two sides points and lines.

**Theorem 3.** Let k ∈ {2, 3, 5}. There is a constant C such that for all n ≥ C and 2 ≤ m ≤ n²/C, every quantum algorithm that outputs, with probability at least 2/3, a (2k − 1)-spanner of every weighted graph with n vertices and at most m edges makes Ω(min{m, √(m n^{1+1/k})}) queries.

*Proof.* Let q be the largest prime with 4q^k ≤ n/2. By Bertrand's postulate q^k ≥ n/2^{k+3}, so the incidence graph has N_q ≤ n/2 vertices and K_q = (q + 1)N_q/2 ≥ q^{k+1} edges, at least c_k n^{1+1/k} for a constant c_k > 0. If m ≥ 2K_q, let P be the incidence graph, K = K_q and s = ⌊m/(2K)⌋ ≥ m/(4K); otherwise let P be a subgraph of it with K = ⌊m/2⌋ edges and s = 1. In both cases 2Ks ≤ m and K√s = Ω(min{m, √(m n^{1+1/k})}).

Add two sets F_1 and F_2 of r = ⌊n/4⌋ filler vertices. Write each edge of P as e = {u, v} with u a point and v a line, and give every slot (e, j), j < s, fillers w ∈ F_1 and w' ∈ F_2 such that no point gets the same w twice, no line gets the same w' twice and no pair (w, w') is used twice. Such fillers can be chosen greedily: a vertex of P has D = (q + 1)s slots, so a slot excludes at most 2Dr + Ks of the r² pairs, and 2Dr + Ks < r² once C is large, since D ≤ max{q + 1, 2^{k+2} m/n} and Ks ≤ m/2. Isolated vertices fill the vertex set up to n.

An input is y = (y_e) with y_e ∈ {⊥, 0, …, s − 1}. The graph G(y) has, for each slot (e, j) with fillers w and w', the edges {u, v} of weight 1 and {w, w'} of weight 2k if y_e = j, and the edges {u, w} and {v, w'} of weight 2k otherwise. Each vertex lists its slots in a fixed order, so all degrees are fixed, and the list entry of slot (e, j) at u is v or w, at v it is u or w', at w it is w' or u, and at w' it is w or v. The choice of fillers and the fact that at most one slot of e is switched on make G(y) simple. Each entry depends on the single bit x_{e,j} = [y_e = j], so one query to G(y) costs two queries to x.

Let y_e ≠ ⊥. A second path from u to v of weight at most 2k − 1 has no edge of weight 2k, so all its edges are edges of P, and together with e it closes a cycle of length at most 2k in P, which has girth 2k + 2. So every (2k − 1)-spanner of G(y) contains e. Its edges of weight 1 are then exactly the edges e with y_e ≠ ⊥, and their number is the number of entries of y different from ⊥.

Let t = ⌈K/2⌉, let X be the inputs with exactly t entries different from ⊥ and Y those with t − 1, and relate x ∈ X to y ∈ Y when y arises from x by setting one entry to ⊥. Each x has t partners and each y has (K − t + 1)s, and for every bit x_{e,j} at most one partner of a given input differs from it in that bit. The adversary bound of [6] gives Ω(√(t(K − t + 1)s)) = Ω(K√s) queries to x to tell X from Y, and a spanner of G(y) tells them apart. ∎

**Corollary 4.** Let k ∈ {2, 3, 5} and n ≤ m ≤ n²/C. Computing a (2k − 1)-spanner in the model of the Setting takes Θ̃(min{m, √(m n^{1+1/k})}) queries, and Theorem 1 and reading all lists attain this in time. For 3-spanners this is Θ̃(min{m, n^{3/4} √m}).

*Proof.* Theorem 1 gives Õ(k n^{1/(2k)} √(mn)) = Õ(√(m n^{1+1/k})) for constant k, and reading all lists in O(n + m) = O(m) queries followed by [2] gives O(m). The lower bound is Theorem 3. ∎

## Scripts

`sim/lemmas.py` runs the algorithm of Section 1 exactly, with an explicit set of alive edges, on 300 random graphs with 5 to 40 vertices for k = 2, 3 and 4, with unit, tied and random weights. At the start of every phase it asserts that the test of Lemma 1 agrees with the alive set, and for every vertex that the doubling rule of Lemma 2 returns exactly the clusters lighter than w_0 and stops at d ≤ 2(a_v + 1); it then asserts stretch at most 2k − 1 for all 900 runs.

`sim/check.py` runs a simplified version of the clustering, without the deletions of earlier phases, on random graphs G(n, p) with 300 to 600 vertices and on the polarity graph of PG(2, 19) (381 vertices, no 4-cycles), with unit weights and with random weights, for k = 2 and 3. It asserts that every edge of G has stretch at most 2k − 1 in H, and it adds up the search cost of Lemma 2, Σ √(d(v)) + √(d(v)(a_v + 1)) over all vertices and phases. The ratio of this cost to k n^{1/(2k)} √(mn) lies between 1.0 and 1.6 on all 16 runs, and the ratio of |H| to k n^{1+1/k} lies between 0.25 and 0.6.

`sim/lb_check.py` builds the graphs G(y) of Theorem 3 for k = 2 from the projective planes PG(2, q) with q = 2, 3 and 5 and s up to 4, with fillers in F_1 and F_2 chosen by random trials under the three distinctness rules of the proof, for 30 random inputs. It asserts that G(y) is simple and symmetric, that the slot lists do not depend on y, that flipping one bit changes only the entries of its slot, that every edge of weight 1 has no other path of weight at most 3 between its ends, and that the number of edges of weight 1 is the number of entries of y different from ⊥. It also enumerates the relation of the adversary bound for small K, s and t and asserts the partner counts used in the proof.

## Lean

`lean/QSpanner` (Lean 4, Mathlib revision pinned in `lean/lakefile.toml`) checks the counting steps.

- `geom_le_inv`: Σ_{j<N} (1 − p)^j ≤ 1/p for 0 < p ≤ 1, the bound E[a_v] ≤ n^{1/k} in Theorem 1.
- `sum_sqrt_le`: (Σ_v √(d(v)))² ≤ n Σ_v d(v), the Cauchy-Schwarz step.
- `doubling_sum`: if x_{j+1}² = 2 x_j² and all x_j ≥ 0, then Σ_{j ≤ J} x_j ≤ 4 x_J, the geometric sum of the doubling in Lemma 2.
- Non-vacuity: `geom_content` shows that `geom_le_inv` holds with equality for p = 1.
- `light_of_sum_le`: a list of weights in {1, 2k} with sum at most 2k − 1 has only weights 1, the first step of the forced edges in Theorem 3.
- `forced_edge`: if P has girth above 2k and uv is an edge of P, there is no other path from v to u in P of length at most 2k − 1, the second step.
- `adv_prod`: K² ≤ 4t(K − t + 1) for t = ⌈K/2⌉, so the adversary bound in Theorem 3 is at least K√s/2.
- `slots_ge`: m ≤ 4K⌊m/(2K)⌋ for m ≥ 2K ≥ 2, the bound s ≥ m/(4K).
- Non-vacuity: `forced_edge_hyp` shows that the hypotheses of `forced_edge` hold for the edge of the complete graph on two vertices and k = 1.

`lean/axioms.txt` lists the axioms of all nine theorems: only `propext`, `Classical.choice` and `Quot.sound`.

**Not formalized:** Lemmas 1 and 2, Theorems 1 and 3 and Corollaries 2 and 4 apart from the steps above; the clustering algorithm and its analysis [2], minimum finding [5] and the search for smallest values of different type [4] are cited, as are the adversary bound [6] and the generalized polygons [7].

## Use of AI

Claude Opus 5.5 (Anthropic) was used to develop the algorithm, the lower bound and the proofs, to write the check scripts and the Lean file, and to draft the text.

## References

[1] S. Apers, R. de Wolf. Quantum speedup for graph sparsification, cut approximation and Laplacian solving. FOCS 2020. arXiv:1911.07306.

[2] S. Baswana, S. Sen. A simple and linear time randomized algorithm for computing sparse spanners in weighted graphs. Random Structures and Algorithms 30(4), 2007.

[3] Y. Chen, A. Mukherjee, M. Yang. Quantum query lower bounds for triangle-listing and spanners. arXiv:2609.37091.

[4] C. Dürr, M. Heiligman, P. Høyer, M. Mhalla. Quantum query complexity of some graph problems. SIAM J. Comput. 35(6), 2006. arXiv:quant-ph/0401091.

[5] C. Dürr, P. Høyer. A quantum algorithm for finding the minimum. arXiv:quant-ph/9607014.

[6] A. Ambainis. Quantum lower bounds by quantum arguments. Journal of Computer and System Sciences 64(4), 2002. arXiv:quant-ph/0002066.

[7] C. T. Benson. Minimal regular graphs of girths eight and twelve. Canadian Journal of Mathematics 18, 1966.
