# Connected dominating sets of planar networks in a constant number of rounds

Posted 11 Dec 2026. Status: Claim, with the proofs below and numerical checks of the connection step in [sim](sim/).

## Result

The model is LOCAL: synchronous rounds, messages of unbounded size, unique identifiers and unbounded local computation. The input is a connected planar graph G with at least two vertices, which is also the communication network. A set S of vertices is a connected dominating set if every vertex is in S or has a neighbour in S, and S induces a connected subgraph. It is a total dominating set if every vertex, including those in S, has a neighbour in S. We write γ(G), γ_t(G) and γ_c(G) for the minimum sizes of a dominating set, a total dominating set and a connected dominating set, with γ_f(G) and γ_{t,f}(G) for the optima of the linear relaxations of the first two. A connected dominating set with at least two vertices is total dominating, so γ_{t,f}(G) ≤ γ_t(G) ≤ γ_c(G) whenever γ_c(G) ≥ 2, that is, whenever no vertex is adjacent to all others.

**Theorem 1.** For every ε ∈ (0, 1] there is a deterministic algorithm that, on every connected planar network with at least two vertices, computes a connected dominating set S with

|S| ≤ (12 + ε) · γ_{t,f}(G) ≤ (12 + ε) · γ_t(G)

in O(1/ε) rounds. In particular |S| ≤ (12 + ε) · γ_c(G) whenever γ_c(G) ≥ 2.

**Theorem 2.** For every ε ∈ (0, 1] there is a deterministic algorithm that computes, in O(1/ε) rounds, a connected dominating set S with |S| ≤ (21 + ε) · γ_f(G).

Theorem 2 is stated against the fractional dominating set optimum, against which Theorem 1 gives only 24 + 2ε, since γ_{t,f}(G) ≤ 2 γ_f(G).

**Corollary 3.** For every ε ∈ (0, 1] there is a randomized algorithm with a constant number of rounds, depending on ε, that always outputs a connected dominating set S, with expected size E|S| ≤ (2 + ε) · γ_t(G), so E|S| ≤ (2 + ε) · γ_c(G) whenever γ_c(G) ≥ 2.

For deterministic algorithms with a constant number of rounds, the previous best bound is a ratio of 36 against γ_c(G), implied by the connection step of [2, Lemma 16], which enlarges a dominating set by a factor of 6, applied to the total dominating set of [1]. For randomized algorithms the same connection step applied to the scheme of [1, Theorem D] implies a ratio of about 6 in expectation. The algorithms below use the dominating sets of [1] and a different connection step, which uses planarity. Sparse connected spanning subgraphs of large girth also give the linear-size skeletons of [3].

## Connection step

The input is a total dominating set T, or for Theorem 2 a dominating set D, which takes its place below. Let L ≥ 3 be an integer.

1. Every vertex v joins the cell of a member of T: v itself if v ∈ T, otherwise its neighbour in T with the smallest identifier. Each cell is a star around its centre.
2. Let H be the graph on T in which a and b are adjacent if some edge of G joins the cells of a and b. The cost of such an edge xy, with x in the cell of a and y in the cell of b, is the number of its ends outside T, which is 0, 1 or 2. For every edge ab of H fix the realizing edge xy of smallest cost, and among those the one with the smallest pair of identifiers, and give ab the key (cost, max(id a, id b), min(id a, id b)), ordered lexicographically. Distinct edges of H have distinct keys.
3. For every cycle of H with at most L edges, delete its edge with the largest key. Let K be the graph on T of the remaining edges.
4. Output S = T ∪ {x, y : xy realizes an edge of K}.

## Proofs

**H is a connected planar graph.** Every cell is connected, so H arises from G by contracting the cells and dropping loops and parallel edges. It is a minor of G, hence planar, and connected because G is.

**K is connected and contains the minimum spanning tree of H.** Let M be the minimum spanning tree of H for the keys, which is unique since the keys are distinct. An edge that is the largest edge of some cycle is not in M, so no edge of M is deleted and M ⊆ K. Since M spans H, K is connected. This holds for every family of cycles, including overlapping cycles and cycles that share their largest edge.

**K has girth larger than L.** A cycle of K with at most L edges is also a cycle of H, so its largest edge was deleted, which is impossible.

**Edges of K.** K is a connected planar graph on |T| vertices. If it is a tree it has |T| − 1 edges. Otherwise its girth g is at least L + 1, and by Euler's formula a connected planar graph with girth g has at most g (|V| − 2)/(g − 2) edges, so |E(K)| ≤ (L + 1)(|T| − 2)/(L − 1). In both cases |E(K)| − (|T| − 1) < 2 |T|/(L − 1).

**Cost of M.** Two adjacent members of T lie in different cells, so every edge of G[T] gives an edge of H of cost 0. Let c be the number of components of G[T]. The edges of cost 0 connect each of them, so the minimum spanning tree has at most c − 1 edges of positive cost, each of cost at most 2. Every member of T has a neighbour in T, so every component of G[T] has at least two vertices, c ≤ |T|/2, and the cost of M is at most 2(c − 1) ≤ |T| − 2.

**Size of S.** Every edge of K adds at most its cost to S. The edges of M cost at most |T| − 2 together, and the at most 2|T|/(L − 1) other edges of K cost at most 2 each, so

|S| ≤ |T| + (|T| − 2) + 4 |T|/(L − 1) < (2 + 4/(L − 1)) |T|.

For a dominating set D in place of T, the same count without the bound on the cost of M gives |S| ≤ |D| + 2 |E(K)| ≤ (3 + 4/(L − 1)) |D|.

**S is a connected dominating set.** It contains T, so it dominates G. For an edge ab of K realized by xy, the vertex x is a or a neighbour of a, and y is b or a neighbour of b, so a, x, y, b is a walk inside S. Since K is connected and contains all of T, S is connected.

**Proof of Theorem 1.** On planar graphs, which belong to the class C_3 of [1], the deterministic constant-round algorithm of [1, Theorem F.1] returns a total dominating set T with |T| ≤ 6 γ_{t,f}(G). With L = ⌈24/ε⌉ + 1 the connection step gives |S| < (12 + 24/(L − 1)) γ_{t,f}(G) ≤ (12 + ε) γ_{t,f}(G).

**Proof of Theorem 2.** The deterministic constant-round algorithm of [1, Theorem C] returns a dominating set D with |D| ≤ 7 γ_f(G). With L = ⌈28/ε⌉ + 1 the connection step gives |S| ≤ (21 + 28/(L − 1)) γ_f(G) ≤ (21 + ε) γ_f(G).

**Proof of Corollary 3.** The randomized scheme of [1, Theorem D (i)], applied to total domination, returns in a constant number of rounds a total dominating set T that is always feasible, with E|T| ≤ (1 + δ) γ_t(G). The connection step is deterministic given T, so S is always a connected dominating set, and E|S| ≤ (2 + 4/(L − 1))(1 + δ) γ_t(G), which is at most (2 + ε) γ_t(G) for δ = ε/6 and L = ⌈12/ε⌉ + 1.

**Rounds.** Let r₀ be the number of rounds of the algorithm that computes T. A cycle of H with at most L edges through an edge ab lies within H-distance L/2 of a, and adjacent vertices of H are at distance at most 3 in G, so its centres lie within G-distance 3L/2 of a. Whether a vertex lies in T depends on its ball of radius r₀, its cell on its ball of radius r₀ + 1, and the edges of H between two centres, with their costs and keys, on the balls of radius r₀ + 2 around these centres. A vertex x decides whether it realizes an edge of K from its ball of radius r₀ + 3L/2 + 6, which it collects in that many rounds. With L = O(1/ε) and r₀ independent of n, this is O(1/ε) rounds for Theorems 1 and 2, and a constant for Corollary 3.

## Numerical checks

The scripts build random planar graphs (Delaunay triangulations of random points, some with a fraction of the edges removed, largest component, up to 300 vertices) with random identifiers.

- [sim/total_cds.py](sim/total_cds.py) takes a greedy total dominating set T and runs the connection step for L = 3, 4, 6 and 8. It asserts that K is connected with girth larger than L, that K contains the minimum spanning tree of H, that the cost of that tree is at most 2(c − 1) ≤ |T| − 2, that S is a connected dominating set, and that |S| ≤ (2 + 4/(L − 1)) |T|. The largest ratio |S|/|T| seen is about 1.6.
- [sim/maxedge_cds.py](sim/maxedge_cds.py) does the same with a greedy dominating set D and identifiers as keys, and asserts |S| ≤ |D| + 2 |E(K)|. On these graphs |S|/|D| is about 2.

Both need `networkx`, `numpy` and `scipy` and run in a few seconds.

## Lean

[`lean/CdsCount.lean`](lean/CdsCount.lean), Lean 4 with Mathlib, standard axioms only ([`lean/axioms.txt`](lean/axioms.txt)). It checks the counting part of the proofs for total dominating sets, and the arithmetic of the constants of Theorems 1 and 2 and Corollary 3.

- `two_mul_card_components_le`. For a simple graph G and a finite vertex set T in which every member of T has a neighbour in T, twice the number of components of G[T] is at most |T| (`components_surj` shows that every component is counted). It rests on `two_mul_card_image_le`: if every element of a finite set has another element with the same image under f, the image has at most half as many elements.
- `card_union_biUnion_le`. Adding to T the ends of a family of edges adds at most the number of ends outside T: |T ∪ ⋃ ends(e)| ≤ |T| + Σ |ends(e) \ T|.
- `size_bound`. For natural numbers t, c, x, L, S, m, r with L ≥ 3, S ≤ t + m + r, m + 2 ≤ 2c, 2c ≤ t, r ≤ 2x, and either x = 0 or (L − 1)(t − 1 + x) ≤ (L + 1)(t − 2), it gives S ≤ (2 + 4/(L − 1)) t. Here t = |T|, m is the cost of M, x is the number of edges of K outside a spanning tree and r is their cost; the last hypothesis is the edge bound for planar graphs of girth larger than L.
- `ratio_total`, `ratio_dom` and `ratio_rand` give 6 (2 + 4/(L − 1)) ≤ 12 + ε for L − 1 ≥ 24/ε, 7 (3 + 4/(L − 1)) ≤ 21 + ε for L − 1 ≥ 28/ε, and (2 + 4/(L − 1))(1 + ε/6) ≤ 2 + ε for L − 1 ≥ 12/ε and 0 < ε ≤ 1. `choice_L` shows that L = ⌈k/ε⌉ + 1 meets L − 1 ≥ k/ε.
- Non-vacuity. `size_bound_nonvacuous` meets all hypotheses of `size_bound` with x = 1 (t = 4, c = 2, L = 3, S = 8). `components_nonvacuous` applies the component bound to the path on two vertices. `label_bound_content` shows that the bound of `two_mul_card_image_le` fails for a single element without a partner. `ratio_total_attained` and `ratio_dom_attained` show that the bounds of `ratio_total` and `ratio_dom` are met with equality at ε = 1 with L = 25 and L = 29. `ratio_rand_instance` applies `ratio_rand` at ε = 1, L = 13, where the left side is 49/18.

## Scope

- The factors 6 and 7 come from [1]. The connection step works on every total dominating set, with |S| < (2 + 4/(L − 1)) |T|, and on every dominating set, with |S| ≤ (3 + 4/(L − 1)) |D|.
- The rounds are counted in LOCAL; the cycles of step 3 are collected with messages of unbounded size.
- The guarantee of Corollary 3 holds in expectation, as the one of [1, Theorem D (i)].
- Not formalized: that H is planar and connected, that K is connected, contains M and has girth larger than L, the edge bound for planar graphs of large girth (a hypothesis of `size_bound`), that M has at most c − 1 edges of positive cost (the hypothesis m + 2 ≤ 2c), that every edge of K adds at most its cost and every edge outside M costs at most 2 (the link from `card_union_biUnion_le` to the hypotheses S ≤ t + m + r and r ≤ 2x), the bound |S| ≤ (3 + 4/(L − 1)) |D| for Theorem 2, the comparisons between the optima γ_{t,f}, γ_t, γ_f and γ_c, the expectation step of Corollary 3, that S is a connected dominating set, the round count, and the results of [1].

## References

1. S. Amiri, S. Siebertz, W. Wawrzyniak. Paying for Fractional Error: Tight Constant-Round Approximation of Covering Problems with Short Broadcasts. arXiv:2611.02057.
2. S. Akhoondian Amiri, P. Ossona de Mendez, R. Rabinovich, S. Siebertz. Distributed Domination on Graph Classes of Bounded Expansion. arXiv:1702.02848.
3. D. Dubhashi, A. Mei, A. Panconesi, J. Radhakrishnan, A. Srinivasan. Fast distributed algorithms for (weakly) connected dominating sets and linear-size skeletons. Journal of Computer and System Sciences 71(4), 2005.
