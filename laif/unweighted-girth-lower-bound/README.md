# Approximating the girth of unweighted networks: a lower bound, and shorter cycles for even girth

Posted 27 Dec 2026. Status: Proof.paper, with the proofs below and numerical checks in [`sim/`](sim/).

## Result

The model is randomized CONGEST: an undirected unweighted connected graph on n vertices with hop diameter D, synchronous rounds, and messages of O(log n) bits. The girth g is the length of a shortest cycle. An α-approximation is an algorithm after which, with probability at least 2/3, every vertex knows a number M with g ≤ M ≤ αg.

**Theorem 1 (lower bound).** Let f ≥ 2 be an integer and 0 < ε < 1 a constant, and assume the Erdős girth conjecture for exponent 1 + 1/(f − 1). Then every (f − ε)-approximation of the girth needs Ω(n^{1/f}/log n) rounds, also on graphs of diameter O(f²/ε). For f = 2, 3, 4 and 6 no assumption is needed.

An f-approximation takes Õ(n^{1/f} + D) rounds for every constant integer f > 2 [1]. So the exponent 1/f, with which the algorithm reaches the factor f, is necessary for every factor that is smaller by a constant. This narrows the gap for unweighted graphs stated in [2, Section 9] and does not close it: for a fixed factor α with f ≤ α < f + 1 the exponent lies between 1/(f + 1) and 1/f.

**Theorem 2 (algorithm).** For every constant integer f ≥ 1 there is an algorithm that with high probability computes in Õ(n^{1/f} + D) rounds a number M with g ≤ M, and M ≤ f(g − 2) + 2 if g is even, M ≤ f(g − 1) + 1 if g is odd.

The algorithm of [1] is stated with M ≤ fg, and its proof gives f(g − 1) + 1 for odd girth. For f = 2 the bound is known: 2g − 2 for even and 2g − 1 for odd girth [3, Lemma 15]. Theorem 2 carries the step for even girth in [3] to every level of the algorithm in [1]. In the other direction, the proof of Theorem 1 shows that for every constant even g ≥ 4 (g ≥ 6 if f = 2) the guarantee M < f(g − 2) on graphs of girth g needs Ω(n^{1/f}/log n) rounds, under the same assumption. So Õ(n^{1/f} + D) rounds suffice for the guarantee f(g − 2) + 2 and are necessary, for small D and up to logarithmic factors, for every guarantee below f(g − 2). Whether fewer rounds suffice for f(g − 2) + 2, or a better guarantee is possible in this time, is not determined.

| Factor, undirected unweighted girth, small D | Previous best lower bound | Here | Algorithm |
|---|---|---|---|
| f − ε, integer f ≥ 3, ε < 1/2 | Ω̃(n^{1/(f+1)}) [3, proof of Theorem 2.A] | Ω̃(n^{1/f}) | f in Õ(n^{1/f} + D) [1] |

| Length of the cycle found in Õ(n^{1/f} + D) rounds, even g | Previous best bound | Here |
|---|---|---|
| f ≥ 3 | fg [1] | fg − 2f + 2 |

The construction for Theorem 1 is adapted from [3], where every factor below f − 1/2 is covered. The change is that it starts from a bipartite graph, whose girth is larger by one, as is also done for weighted graphs in [2]; one further vertex keeps the network connected.

## Proof of Theorem 1

Let k = f − 1. The girth conjecture states that for every large N there is a graph on N vertices with girth at least 2k + 1 and Ω(N^{1+1/k}) edges; this is known for k = 1, 2, 3 and 5. A bipartite subgraph H with at least half of the edges has no cycle of length 2k + 1, so its girth is at least 2k + 2. We may assume that H has m = Θ(N^{1+1/k}) edges, by deleting edges if necessary.

**Construction.** Let t be a constant with (k + 1)t/(t + 1) > k + 1 − ε, for example t = ⌈(k + 1)/ε⌉. For x, y ∈ {0,1}^m, indexed by the edges of H, the graph G(x, y) has

- two copies u^a, u^b of every vertex u of H, joined by a *matching edge*;
- for every edge e = uv of H a path of t edges from u^a to v^a, and one from u^b to v^b. One fixed edge of the first path is deleted if x_e = 0, and one fixed edge of the second if y_e = 0;
- a vertex z, joined to every u^a by a path of L = (k + 1)t edges, and one more cycle of length 2L through z, so that the girth is always finite.

G(x, y) is connected, its diameter is at most 2(L + t + 1) = O(k²/ε), and the number of vertices is n = Θ(m) for constant k and t. It does not depend on x and y. Isolated paths are never created, since what remains of a path with a deleted edge hangs at its ends.

**Girth.** If x_e = y_e = 1 for some e = uv, the two paths of e and the matching edges at u and v form a cycle of length 2t + 2.

Suppose that there is no such e, and let C be a cycle other than the additional one, which has length 2L = (2k + 2)t. If C contains z, it contains two of the paths at z and at least one further edge, so |C| ≥ 2L + 1 > (2k + 2)t. Otherwise C uses no path with a deleted edge, and it runs through every other path fully or not at all. Contracting the matching edges turns C into a closed walk in H. Each edge of H has at most one complete path in the two copies, so the walk uses each edge of H at most once. It is not empty, since the matching edges form no cycle. A nonempty closed walk without repeated edges contains a cycle of H, so it has at least 2k + 2 edges, and |C| ≥ (2k + 2)t.

So the girth is at most 2t + 2 if x and y have a common 1, and exactly (2k + 2)t otherwise. The ratio is (k + 1)t/(t + 1) > k + 1 − ε, so a (k + 1 − ε)-approximation distinguishes the two cases: in the first case M ≤ (k + 1 − ε)(2t + 2) < (2k + 2)t.

**Communication.** One player knows x and simulates the vertices u^a, the paths between them, z, its paths and the additional cycle. The other knows y and simulates the rest. Only the N matching edges join the two parts, so R rounds are simulated with O(RN log n) bits. Set disjointness on m bits needs Ω(m) bits with constant error probability. Hence R = Ω(m/(N log n)) = Ω(N^{1/k}/log n), and with n = Θ(N^{1+1/k}) this is Ω(n^{1/(k+1)}/log n) = Ω(n^{1/f}/log n). For values n between two sizes of the construction, further vertices are attached to z. ∎

**Every even girth.** Let t ≥ 1 be a parameter, and attach pendant vertices to z so that n = Θ(N^{1+1/k} t) for constant k. The two cases have girth exactly g = 2t + 2 and (2k + 2)t = f(g − 2). So for every even g ≥ 4 (g ≥ 6 if f = 2) the guarantee M < f(g − 2) on graphs of girth g needs Ω((n/g)^{1/f}/log n) rounds, on graphs of diameter O(g) for constant f.

## Proof of Theorem 2

**Algorithm.** Let A₀ be the set of all vertices, and for 1 ≤ i < f let A_i be a random set that contains every vertex independently with probability min(1, Θ(n^{−i/f} log n)). For a suitable k = Θ(n^{1/f} log n) and every i, source detection [1, Lemma 3.1] gives every vertex v in O(k + D) rounds its *list*: the k vertices s of A_i closest to v, ties broken by identifiers, with the distance d(s, v) and a parent p(s, v), the next vertex on a shortest path from v to s. Neighbours exchange their lists in O(k) rounds. Then every vertex y records

- (E) d(s, x) + d(s, y) + 1 for every neighbour x and every s in the lists of x and y with p(s, x) ≠ y and p(s, y) ≠ x;
- (V) d(s, x) + d(s, x′) + 2 for any two different neighbours x, x′ and every s in the lists of x and x′ with p(s, x) ≠ y and p(s, x′) ≠ y.

M is the smallest number recorded at any vertex and for any i. Rule (E) is that of [1]. Rule (V), in which y need not have s in its list, is a check from [3, Algorithm 6, line 14], here used at every level and without a condition that the two parents differ.

**M ≥ g.** For (E) see [1, Lemma 3.2]. In (V), a shortest path from s to x that ends with p(s, x) ≠ y does not contain y, since otherwise the edge yx would shorten it. The same holds for x′. The two paths together contain a path from x to x′ without y, and with y it forms a cycle of length at most d(s, x) + d(s, x′) + 2.

**Lemma.** Let g = 2t + 2, let C be a shortest cycle, u a vertex of C and u* the vertex of C opposite to u. If s is in the list of every vertex of C except possibly u*, then M ≤ 2d(s, u) + g.

Proof. Let d = d(s, u), and let x, x′ be the two neighbours of u* on C. Their distance from u is at most t, so d(s, x), d(s, x′) ≤ d + t. If u* is the parent of neither, rule (V) at u* records at most 2(d + t) + 2 = 2d + g. Otherwise u* lies on a shortest path from s to x, say. Every source that precedes s in the order at u* also precedes it at x, so s is in the list of u* because it is in that of x. Then all vertices of C have s in their lists, and rule (E) gives M ≤ 2d(s, C) + g ≤ 2d + g by [1, Lemma 3.2]. ∎

**Even girth.** Let Q_i(v) be the set of the ⌈n^{i/f}⌉ vertices closest to v, ties broken by identifiers. With high probability, for all v, the set Q_i(v) contains a vertex of A_i for 1 ≤ i < f, and Q_{i+1}(v) contains at most k vertices of A_i for 0 ≤ i < f [1, Claim 3.1]. So a vertex of A_i in Q_{i+1}(v) is in the list of v. Let g = 2t + 2 and let C be a shortest cycle. We find x_i ∈ A_i and u_i ∈ C with d(x_i, u_i) ≤ it for i = 0, 1, …, until the lemma applies. Start with a vertex x₀ = u₀ of C. Given x_i and u_i, if x_i ∈ Q_{i+1}(v) for every v ∈ C except possibly the vertex opposite to u_i, then M ≤ 2it + g by the lemma. Otherwise there is such a v with x_i ∉ Q_{i+1}(v), and d(v, u_i) ≤ t. The set Q_{i+1}(v) contains a vertex x_{i+1} of A_{i+1}, which is not farther from v than x_i, so d(x_{i+1}, v) ≤ d(x_i, u_i) + t ≤ (i + 1)t, and we set u_{i+1} = v. As Q_f(v) contains all vertices, the lemma applies at the latest for i = f − 1. So M ≤ 2(f − 1)t + g = (f − 1)(g − 2) + g = f(g − 2) + 2.

**Odd girth.** For g = 2t + 1 any two vertices of C have distance at most t. The same induction with rule (E), where x_i has to be in the list of every vertex of C, gives M ≤ 2(f − 1)t + g = f(g − 1) + 1. ∎

## Numerical checks

- `sim/gadget.py`: for the incidence graphs of the projective planes of order 2 and 3 (k = 2) and of the generalized quadrangle of order 2 (k = 3), several t and random, empty and full x and y, the girth in both cases, the diameter and the connectedness are as stated.
- `sim/rule_v.py`: on random and structured graphs with girth between 3 and 14, for every source and every list length, rules (E) and (V) never record less than the girth, and the lemma holds. The number of rounds is not simulated.

## Scope

- The lower bound does not exclude a faster algorithm with factor exactly f.
- For f = 5 and f ≥ 7 the lower bound rests on the girth conjecture.
- The comparison with [1] and [3] refers to their arXiv versions.
- Cited and not proved here: source detection and the sampling estimate of [1], the girth conjecture and its known cases, and the communication complexity of set disjointness.
- Not formalized in Lean.

## References

1. S. Chechik, G. Lifshitz, D. Mukhtar. Girth Approximations in the CONGEST Model. PODC 2026. arXiv:2603.27601.
2. Y.-J. Chang, Y. Chen, D. Dey, Y. Jiang, G. Mishra, H. T. Nguyen. The Complexity of Distributed Minimum Weight Cycle Approximation. arXiv:2603.25368, 2026.
3. V. Manoharan, V. Ramachandran. Improved Approximation Bounds for Minimum Weight Cycle in the CONGEST Model. arXiv:2308.08670.
