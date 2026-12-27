# Approximating the girth of unweighted networks: a lower bound that matches the algorithm at every integer factor

Posted 27 Dec 2026. Status: Proof.paper, with the proof below and a numerical check of the construction in [`sim/`](sim/).

## Result

The model is randomized CONGEST: an undirected unweighted connected graph on n vertices with hop diameter D, synchronous rounds, and messages of O(log n) bits. The girth g is the length of a shortest cycle. An α-approximation is an algorithm after which, with probability at least 2/3, every vertex knows a number M with g ≤ M ≤ αg.

**Theorem.** Let f ≥ 2 be an integer and 0 < ε < 1 a constant, and assume the Erdős girth conjecture for exponent 1 + 1/(f − 1). Then every (f − ε)-approximation of the girth needs Ω(n^{1/f}/log n) rounds, also on graphs of diameter O(f²/ε). For f = 2, 3, 4 and 6 no assumption is needed.

An f-approximation takes Õ(n^{1/f} + D) rounds for every constant integer f > 2 [1]. So at every integer factor f the exponent 1/f is reached by the algorithm and cannot be improved for any factor smaller by a constant. This is the relation that is known between upper and lower bound for weighted graphs [2], and it addresses the gap for unweighted graphs stated in [2, Section 9].

| Factor, undirected unweighted girth, small D | Previous best lower bound | Here | Algorithm |
|---|---|---|---|
| f − ε, integer f ≥ 3, ε < 1/2 | Ω̃(n^{1/(f+1)}) [3, proof of Theorem 2.A] | Ω̃(n^{1/f}) | f in Õ(n^{1/f} + D) [1] |

The construction is adapted from [3], where every factor below f − 1/2 is covered. The change is that it starts from a bipartite graph, whose girth is larger by one, as is also done for weighted graphs in [2]; one further vertex keeps the network connected.

## Proof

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

**Growing girth.** Let t ≥ 1 be a parameter, and attach pendant vertices to z so that n = Θ(N^{1+1/k} t) for constant k. The two cases have girth exactly 2t + 2 and (2k + 2)t. So for every even g = 2t + 2 a factor below (k + 1)(1 − 2/g) needs Ω((n/g)^{1/(k+1)}/log n) rounds on graphs of diameter O(g).

## Numerical check

- `sim/gadget.py`: for the incidence graphs of the projective planes of order 2 and 3 (k = 2) and of the generalized quadrangle of order 2 (k = 3), several t and random, empty and full x and y, the girth in both cases, the diameter and the connectedness are as stated.

## Scope

- For factors in [f, f + 1) that are fixed, the lower bound is Ω̃(n^{1/(f+1)}) and the algorithm of [1] takes Õ(n^{1/f} + D) rounds; the exponent in between is not determined here. The bound does not exclude a faster algorithm with factor exactly f.
- For f = 5 and f ≥ 7 the bound rests on the girth conjecture.
- The comparison with [1] and [3] refers to their arXiv versions.
- Cited and not proved here: the girth conjecture and its known cases, and the communication complexity of set disjointness.
- Not formalized in Lean.

## References

1. S. Chechik, G. Lifshitz, D. Mukhtar. Girth Approximations in the CONGEST Model. PODC 2026. arXiv:2603.27601.
2. Y.-J. Chang, Y. Chen, D. Dey, Y. Jiang, G. Mishra, H. T. Nguyen. The Complexity of Distributed Minimum Weight Cycle Approximation. arXiv:2603.25368, 2026.
3. V. Manoharan, V. Ramachandran. Improved Approximation Bounds for Minimum Weight Cycle in the CONGEST Model. arXiv:2308.08670.
