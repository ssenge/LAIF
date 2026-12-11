# Connected dominating sets of planar networks in a constant number of rounds

Posted 11 Dec 2026. Status: Claim, with the proof below and a numerical check of the connection step in [sim](sim/).

## Result

The model is LOCAL: synchronous rounds, messages of unbounded size, unique identifiers and unbounded local computation. The input is a connected planar graph G, which is also the communication network. A set S of vertices is a connected dominating set if every vertex is in S or has a neighbour in S, and S induces a connected subgraph. We write γ(G) for the size of a minimum dominating set, γ_f(G) for the optimum of its linear relaxation and γ_c(G) for the size of a minimum connected dominating set, so γ_f(G) ≤ γ(G) ≤ γ_c(G).

**Theorem.** For every ε ∈ (0, 1] there is a deterministic algorithm that, on every connected planar network, computes a connected dominating set S with

|S| ≤ (21 + ε) · γ_f(G) ≤ (21 + ε) · γ_c(G)

in O(1/ε) rounds.

The previous best bound for a constant number of rounds is a ratio of about 42, implied by the connection step of [2] applied to the dominating set of [1]. The algorithm below uses the same dominating set and a different connection step, which uses planarity.

## Algorithm

Let L = ⌈28/ε⌉ + 1.

1. Compute a dominating set D with |D| ≤ 7 · γ_f(G) by the deterministic constant-round algorithm of [1].
2. Every vertex v joins the cell of a dominator: v itself if v ∈ D, otherwise the neighbour in D with the smallest identifier. Each cell is a star around its dominator.
3. Let H be the graph on D in which a and b are adjacent if some edge of G joins the cells of a and b. For every edge ab of H fix the realizing edge xy of G with x in the cell of a and y in the cell of b whose pair of identifiers is smallest. The edge ab of H gets the identifier (max(id a, id b), min(id a, id b)), ordered lexicographically, so distinct edges of H have distinct identifiers.
4. For every cycle of H with at most L edges, delete its edge of largest identifier. Let K be the graph on D of the remaining edges.
5. Output S = D ∪ {x, y : xy realizes an edge of K}.

## Proof

**H is a connected planar graph.** Every cell is connected, so H arises from G by contracting the cells and dropping loops and parallel edges. It is a minor of G, hence planar, and connected because G is.

**K is connected.** This holds for any family of cycles from which the edge of largest identifier is deleted. Suppose K is not connected, and let X be the vertex set of one of its components. The set δ(X) of edges of H with exactly one end in X is not empty, since H is connected, and all of its edges were deleted. Let e be the edge of δ(X) with the smallest identifier. It was deleted as the largest edge of some cycle C. A cycle crosses δ(X) an even number of times, so C contains a second edge e' of δ(X), whose identifier is smaller than that of e, the largest edge of C. This contradicts the choice of e. Overlapping cycles need no special care: the argument uses only that each deleted edge is the largest edge of one cycle of the family.

**K has girth larger than L.** A cycle of K with at most L edges is also a cycle of H, so its largest edge was deleted, which is impossible.

**Counting.** K is a connected planar graph on |D| vertices. If it is a tree it has |D| − 1 edges. Otherwise its girth g is at least L + 1, and by Euler's formula a connected planar graph with girth g has at most g (|V| − 2)/(g − 2) edges, so |E(K)| ≤ (L + 1)(|D| − 2)/(L − 1) < (1 + 2/(L − 1)) |D|. Every edge of K adds at most two vertices to S, so

|S| ≤ |D| + 2 |E(K)| ≤ (3 + 4/(L − 1)) |D| ≤ (21 + 28/(L − 1)) γ_f(G) ≤ (21 + ε) γ_f(G).

**S is a connected dominating set.** It contains D, so it dominates G. For an edge ab of K realized by xy, the vertex x is a or a neighbour of a, and y is b or a neighbour of b, so a, x, y, b is a walk inside S. Since K is connected and contains all of D, S is connected.

**Rounds.** Step 1 takes r₀ = O(1) rounds. A cycle of H with at most L edges through an edge ab lies within H-distance L/2 of a, and adjacent vertices of H are at distance at most 3 in G, so it lies within G-distance 3L/2 + 3 of a. Whether a vertex lies in D depends on its ball of radius r₀, and its cell on its ball of radius r₀ + 1. A vertex x decides whether it realizes a kept edge of K from its ball of radius r₀ + 3L/2 + 6, which it collects in that many rounds of LOCAL. This is O(L) = O(1/ε) rounds.

## Numerical check

[sim/maxedge_cds.py](sim/maxedge_cds.py) builds random planar graphs (Delaunay triangulations of random points with a fraction of the edges removed, largest component, up to 300 vertices), takes a greedy dominating set D, and runs steps 2 to 5 for L = 4, 6 and 8. It asserts that K is connected with girth larger than L, that S is a connected dominating set, and that |S| ≤ |D| + 2 |E(K)|. On these graphs |S|/|D| is about 2. It needs `networkx`, `numpy` and `scipy` and runs in a few seconds.

## Scope

- The ratio is against γ_f(G), and so also against γ(G) and γ_c(G).
- The connection step works on every dominating set D and gives |S| ≤ (3 + 4/(L − 1)) |D|; the factor 7 comes from [1].
- The rounds are counted in LOCAL; the cycles of step 4 are collected with messages of unbounded size.
- Not formalized: the proof above is on paper only.

## References

1. S. Amiri, S. Siebertz, W. Wawrzyniak. Paying for Fractional Error: Tight Constant-Round Approximation of Covering Problems with Short Broadcasts. arXiv:2611.02057.
2. S. Akhoondian Amiri, P. Ossona de Mendez, R. Rabinovich, S. Siebertz. Distributed Domination on Graph Classes of Bounded Expansion. arXiv:1702.02848.
