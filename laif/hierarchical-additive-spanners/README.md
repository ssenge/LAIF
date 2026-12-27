# Additive spanners of hierarchical graphs

**Date:** 27 December 2026. **Status:** Theorem 1: Proof.paper. Theorems 2 to 4: Claim, with written proofs below. The constructions are tested by scripts on small cases.

A *hierarchical graph* of depth L is a vertex set V with n vertices and pairwise disjoint edge sets E_1, …, E_L. The graph at level ℓ is G_ℓ = (V, E_1 ∪ … ∪ E_ℓ). Graphs are undirected and unweighted. For a set H ⊆ E_1 ∪ … ∪ E_L let H_ℓ = H ∩ G_ℓ. H is an (all-pairs) *hierarchical β-additive spanner* if d(u,v,H_ℓ) ≤ d(u,v,G_ℓ) + β for all u, v and every ℓ. Its size is the number of edges |H|. The *error* of a pair at level ℓ is d(u,v,H_ℓ) − d(u,v,G_ℓ). Distances between unconnected vertices are infinite, and such pairs impose no condition. Õ hides factors polylogarithmic in n.

In [1] the graph G_L is connected. This is no restriction here: a further level with edges that join the components changes no earlier level.

Finding a lower bound Ω(n^{3/2+ε}) for some constant ε > 0 and β = 2 is stated as an open problem in [1]. Theorem 1 gives Ω(n²).

## 1. Results

**Theorem 1.** For every n ≥ 6 there is a hierarchical graph with n vertices in which every hierarchical β-additive spanner with β < 4 has at least ⌊(n+2)/8⌋² = n²/64 − O(n) edges.

**Theorem 2 (depth).** Let 1 ≤ L ≤ n. Every hierarchical graph with n vertices and depth L has a hierarchical 2-additive spanner with O(n^{3/2}√L) edges. There are hierarchical graphs with Θ(n) vertices and depth L in which every hierarchical β-additive spanner with β < 4 has Ω(n^{3/2}√L) edges.

**Theorem 3.** There are n-vertex hierarchical graphs in which every hierarchical β-additive spanner with β < 6 has Ω(n^{11/7}) edges.

**Theorem 4.** Let k ≥ 2 be a constant. Every n-vertex hierarchical graph has a hierarchical 4k-additive spanner with O(n^{1+(k+1)/(2k+1)} log n) edges.

| Error β | Previous best lower bound | Previous best upper bound | Here |
|---|---|---|---|
| 2 ≤ β < 4 | Ω(n^{3/2}) [1] | O(n²), trivial; at depth L also O(L·n^{3/2}), one spanner per level, and O(n^{5/3}L^{1/3}), implied by [1] | Θ(n²); Θ(n^{3/2}√L) for depth L ≤ n |
| 4 ≤ β < 6 | Ω(n^{3/2}) [1] | O(n^{5/3} log^{1/3} n) [1] | Ω(n^{11/7}) |
| β = 8 | Ω(n^{3/2}) [1] | O(n^{5/3} log^{1/3} n) [1] | O(n^{8/5} log n) |
| β = 12 | Ω(n^{3/2}) [1] | O(n^{5/3} log^{1/3} n) [1] | O(n^{11/7} log n) |
| β = 4k, constant k | Ω(n^{3/2}) [1] | O(n^{5/3} log^{1/3} n) [1] | exponent 1 + (k+1)/(2k+1), which tends to 3/2 |

So the size drops from Θ(n²) to Õ(n^{5/3}) when the allowed error reaches 4, and for large constant error the exponent comes arbitrarily close to the lower bound 3/2. Without a hierarchy, error 2 is possible with O(n^{3/2}) edges [2, 3].

## 2. Quadratic lower bound (Theorem 1)

**Construction.** Let M, L ≥ 1 and N = 4(L−1)+1. The vertices are A = {a_1..a_M}, B = {b_1..b_L}, C = {c_1..c_L}, D = {d_1..d_M} and a path p_0, …, p_N. Put x_ℓ = 2(ℓ−1) and y_ℓ = N − 2(ℓ−1), so x_ℓ < y_ℓ. Level 1 has all edges A×B and C×D, the path, and the edges b_1p_{x_1}, c_1p_{y_1}. Level ℓ ≥ 2 has the two edges b_ℓp_{x_ℓ} and c_ℓp_{y_ℓ}. The graph has 2M + 6L − 2 vertices.

**Lemma 1.** If H is hierarchical β-additive with β < 4, then for every ℓ it contains all M edges A×{b_ℓ} or all M edges {c_ℓ}×D.

*Proof.* In G_ℓ the attached path vertices are p_{x_j}, p_{y_j} with j ≤ ℓ. The path vertices strictly between p_{x_ℓ} and p_{y_ℓ} have degree 2, and there is no other connection between the two sides. So for every subgraph F of G_ℓ, a ∈ A and d ∈ D,

d(a,d,F) ≥ d(a,p_{x_ℓ},F) + (y_ℓ − x_ℓ) + d(p_{y_ℓ},d,F),

with equality for F = G_ℓ. In G_ℓ both outer terms are 2. Suppose ab_ℓ ∉ H. A path of length 2 from a to p_{x_ℓ} would have b_ℓ as its middle vertex, since b_ℓ is the only vertex of B adjacent to p_{x_ℓ}. The subgraph of G_ℓ induced on A ∪ B ∪ {p_0..p_{x_ℓ}} is bipartite, with a and p_{x_ℓ} on the same side: colour A with 0, B with 1 and p_i with i mod 2. So d(a,p_{x_ℓ},H_ℓ) is even and at least 4. By symmetry d(p_{y_ℓ},d,H_ℓ) ≥ 4 if c_ℓd ∉ H. If both edges were missing for some a and d, the error of (a,d) at level ℓ would be at least 4. So one of the two edges is in H for all a and d, which gives the claim. ∎

The M edges of different levels are disjoint, so |H| ≥ ML. For n ≥ 6 take M = L = ⌊(n+2)/8⌋ and attach the remaining n − 8M + 2 vertices as leaves at p_0 in level 1. This proves Theorem 1. ∎

The value 4 is sharp for this graph: the path, its attachments and two spanning double stars of A×B and C×D, with O(M+L) edges, have error at most 4.

## 3. Dependence on the depth (Theorem 2)

**Upper bound.** By [1, Theorem 11] a hierarchical preserver for the pairs S × V, with |S| ≤ n/Δ and size f, gives a hierarchical 2-additive spanner of size O(f + nΔ + n²/Δ). For every s ∈ S and every ℓ take a breadth-first search tree of G_ℓ from s, so f ≤ (n/Δ)·n·L. With Δ = ⌈√(nL)⌉ the size is O(n^{3/2}√L).

**Lower bound.** Arrange copies of a longer link in a square. Let p, M ≥ 1. For every row r ∈ [p] there is a set A_r and for every column c ∈ [p] a set D_c, each of size M. Every pair (r,c) has vertices b_{rc}^ℓ and c_{rc}^ℓ for ℓ ≤ L and a path P_{rc} with 4(2L−1) edges. Its points p_{rc}^ℓ and q_{rc}^ℓ have distance 4(ℓ−1) from its first and last vertex. Level 1 has the paths, all edges A_r × {b_{rc}^ℓ : c, ℓ} and all edges {c_{rc}^ℓ : r, ℓ} × D_c. Level ℓ also gets the edges b_{rc}^ℓp_{rc}^ℓ and q_{rc}^ℓc_{rc}^ℓ, for every (r,c) and including ℓ = 1.

The set A_r with its vertices b is called row component r, and D_c with its vertices c is column component c. They are joined only by P_{rc}. Fix ℓ, r, c, a ∈ A_r and d ∈ D_c, and let λ = 4(2(L−ℓ)+1) be the distance of p_{rc}^ℓ and q_{rc}^ℓ on the path. Then d(a,d,G_ℓ) ≤ λ + 4. Suppose that ab_{rc}^ℓ and c_{rc}^ℓd are both missing in H. Consider a walk from a to d in H_ℓ and its crossings from one component to another.

- *One crossing.* It uses P_{rc} between b_{rc}^i and c_{rc}^j with i, j ≤ ℓ and has length 2 + λ + 4(ℓ−i) + 4(ℓ−j). At least one edge comes before it and one after it. If (i,j) ≠ (ℓ,ℓ), the walk has length at least λ + 8. If i = j = ℓ, then the walk needs at least 3 edges from a to b_{rc}^ℓ: all neighbours of a are vertices b of row r, and none of them is adjacent to b_{rc}^ℓ. The same holds at d, so the length is at least λ + 8.
- *More crossings.* The components and paths form a bipartite graph, so their number is odd and at least 3. Each has length at least λ + 2, and the first and last edge are extra. The length is at least 3λ + 8 ≥ λ + 8.

So the error is at least 4. Hence for every (r,c,ℓ) the spanner contains M edges at b_{rc}^ℓ or M edges at c_{rc}^ℓ, and |H| ≥ p²LM. The graph has 2pM + p²(2L + 4(2L−1) + 1) vertices. With p = ⌊√(n/L)⌋ and M = ⌊n/p⌋ this is Θ(n), and |H| = Ω(n^{3/2}√L). ∎

## 4. Error below 6 (Theorem 3)

**Construction.** Let g, m, h, M ≥ 1 and F = m². A *phase* is a pair r = (B,ρ) with B, ρ ∈ {0..m−1}. The phases are ordered by B, then by ρ, and numbered 1..F.

*Middle part.* It has layers 0..h, each a copy of {0..5hgm}. For r = (B,ρ) put z = 3hgρ and v_0 = g + 2gB. For i, j ∈ {0..g−1} let x_i^r = (0, z + hi) and y_j^r = (h, z + hv_0 + hj), and let Q_{ij}^r be the path from x_i^r to y_j^r that goes up one layer per edge and adds the constant *slope* v_0 + j − i to the position. The slopes of base B lie strictly between 2gB and 2gB + 2g, so different bases have different slopes and they increase with B.

*Gadgets.* Source gadget i has a set A_i of M vertices, centres b_i^1..b_i^F with all edges A_i × {b_i^r}, and a path with 6(2F−1) edges. In phase r the centre b_i^r is attached to the path vertex at distance 6(r−1) from the first end, and x_i^r to the one at distance 6(r−1) from the last end. Target gadget j is built in the same way with a set D_j, centres c_j^r and the vertices y_j^r. A vertex of the middle part can be attached in several phases, but always to the same gadget.

*Levels.* Level 1 has the gadgets without attachments. Then the phases follow in order. Phase r first adds its attachments in one level and then its paths Q_{ij}^r, by increasing slope, with one level per slope.

**(a) The paths Q are edge-disjoint.** In one phase, paths of equal slope have different i and hence different positions. For one base and different ρ, the positions in layer t, minus tv_0, lie in [z, z + hg), and these intervals are disjoint. Different bases have different slopes.

**(b) At the level of Q_{ij}^r it is the only path of h edges from x_i^r to y_j^r in the middle part.** Such a path goes up one layer per edge. Let v = v_0 + j − i. Measure the position in layer t relative to z + tv_0. The path starts in [0,hg), ends at hj ≥ 0, and each edge raises the relative position by at most g − 1, since all slopes present are at most v_0 + g − 1. An edge of slope larger than v belongs to base B, since earlier bases have smaller slopes, and to an earlier phase (B,ρ′) with ρ′ < ρ, since phase r has only slopes up to v so far. It starts at a relative position below −3hg + hg = −2hg, so the end would be below −2hg + hg < 0, a contradiction. So all slopes are at most v. They add up to hv, so all are equal to v.

**(c) If H misses ab_i^r, c_j^rd and an edge of Q_{ij}^r, for some a ∈ A_i and d ∈ D_j, the error of (a,d) at the level of Q_{ij}^r is at least 6.** Let s = 6(2(F−r)+1). Then d(a,d,G_ℓ) ≤ 2(3+s) + h. Take a shortest a-d path in H_ℓ. Let it leave gadget i for the first time through the attachment of phase r′, with b_i^{r″} as the last centre before, where r′, r″ ≤ r. The part in the gadget has length at least 3 + s + 6(r−r″) + 6(r−r′). If r″ = r it has length at least 5 + s, since a has distance at least 3 from b_i^r without the edge ab_i^r. The same holds for the last entry into gadget j. The rest leads from layer 0 to layer h and has at least h edges, since a gadget is attached to one layer only. If one of the four phases is not r, the error is at least 6. Otherwise the ends cost 2 + 2, and the rest leads from x_i^r to y_j^r and is not Q_{ij}^r. By (b) it has more than h edges. If it enters no gadget, it has at least h + 2 edges, since every edge of the middle part changes the layer by one. If it enters a gadget, it leaves it through another attachment, because the path is simple, and this costs at least 6 further edges, since two attachments of middle vertices to one gadget are at least 6 apart on its path. So the error is at least 6.

**(d) Counting.** Let H have error less than 6 for all pairs. By (c), for every (r,i,j) all M edges A_i × {b_i^r} are in H, or all M edges {c_j^r} × D_j, or all h edges of Q_{ij}^r. If H has fewer than gFM/4 edges in the gadgets, then fewer than gF/4 centres b and fewer than gF/4 centres c have all their edges. Each centre occurs in g triples, so more than g²F/2 triples have Q_{ij}^r in H. By (a), |H| ≥ min(gFM/4, g²Fh/2).

The graph has (h+1)(5hgm+1) + 2g(6(2F−1) + 1 + F + M) vertices. For an integer q ≥ 1 take h = q, m = q², g = q³ and M = q⁴, so F = q⁴. This gives Θ(q⁷) vertices and |H| ≥ q^{11}/4. For other n ≥ 30 take the largest q that fits and add leaves. ∎

## 5. Larger error (Theorem 4)

**Tools from [1].** For a parameter Δ, the clustering of [1, Section 5] gives a set H_C of O(nΔ) edges and at most n/Δ disjoint clusters [1, Lemma 7]. A cluster has a centre, a star that joins the centre to its other vertices, and a first level from which the star is present in H_C. If an edge of G_ℓ is not in H_C, one of its ends lies in a cluster whose star is present at level ℓ [1, Lemma 8]. Let S be the set of centres. A hierarchical β′-additive spanner for the pairs S × S, together with H_C and O(n²/Δ) further edges, is a hierarchical (β′+4)-additive spanner for all pairs [1, Theorem 9].

**Lemma 2 (path buying over levels).** Let U, U′ ⊆ V and X ≥ 1. There is a set H ⊇ H_C with at most 6(|U|+|U′|)(n/Δ)(X+1) edges outside H_C such that d(u,v,H_ℓ) ≤ d(u,v,G_ℓ) + 2 for all ℓ, u ∈ U, v ∈ U′ with d(u,v,G_ℓ) ≤ X.

*Proof.* Start with H_C. For ℓ = 1, …, L, and for each such pair (u,v) in turn, check whether the current error at level ℓ is larger than 2. If so, add a shortest path π of G_ℓ from u to v. Let y be the number of clusters that meet π and have their star in G_ℓ. Every edge of π outside H_C has an end in one of them. A cluster with its star in G_ℓ has at most 3 vertices on π, since π is a shortest path, and a vertex lies on at most 2 edges of π. So at most 6y edges are added.

Let K be one of these clusters and w a vertex of K on π. If, before the step, the distance from u to K in H_ℓ was at most d(u,w,π) and the distance from K to v at most d(w,v,π), then the star of K would give d(u,v,H_ℓ) ≤ d(u,v,G_ℓ) + 2. So at least one of these two distances drops in the step, to a value of at most X. Such a distance, from a vertex of U or U′ to a cluster in the current graph H_ℓ, never increases, because H grows and so does ℓ. So it can drop to a value in {0..X} at most X+1 times. There are at most (|U|+|U′|)(n/Δ) of them. ∎

**Construction.** Let k ≥ 2 be constant, Δ = ⌈n^{(k+1)/(2k+1)}⌉ and X_i = n^{(k+1+i)/(2k+1)} for 1 ≤ i ≤ k−1. For n large enough X_{i+1} ≥ 2X_i and X_1 ≥ 4; smaller n are covered by the constant. Empty levels can be dropped, so L ≤ n². For all c, c′ ∈ S and all ℓ fix a shortest path σ of G_ℓ from c to c′, if there is one. Let R_0 = S. For 1 ≤ i < k let R_i be a set of O(n log n / X_i) vertices that hits, on every σ of length more than X_i, the vertices at positions [X_i/4, X_i/2) counted from either end [1, Lemma 4]. H consists of

- H_C and the O(n²/Δ) edges of [1, Theorem 9],
- the sets of Lemma 2 for U = R_{i−1}, U′ = R_{i−1} ∪ R_i and X = X_i, for 1 ≤ i < k,
- the hierarchical preserver of [1, Theorem 5] for the pairs R_{k−1} × R_{k−1}.

**Size.** H_C and the edges of Theorem 9 have O(nΔ + n²/Δ) = O(nΔ) edges. Lemma 2 adds O((|R_{i−1}|+|R_i|)(n/Δ)X_i) edges. For i = 1 the set S gives (n/Δ)²X_1 ≤ n^{(3k+2)/(2k+1)} ≤ nΔ. For i ≥ 2 the set R_{i−1} gives O(n² log n · X_i/(X_{i−1}Δ)) = O(nΔ log n), as X_i/X_{i−1} = n^{1/(2k+1)}. The set R_i gives O(n² log n / Δ), which is smaller. The preserver has O(n√(|R_{k−1}| n log n)) = O(n² log n / √X_{k−1}) edges, and X_{k−1} = n^{2k/(2k+1)}, so this is O(n^{(3k+2)/(2k+1)} log n). The total is O(n^{1+(k+1)/(2k+1)} log n).

**Error.** Let c, c′ ∈ S be connected in G_ℓ, σ their fixed path and |σ| its length. Let t be the least i < k with |σ| ≤ X_i, or t = k if there is none. Put r_0 = c, and for 1 ≤ i < t let r_i ∈ R_i be on σ at a position in [X_i/4, X_i/2) from c. Define r′_i in the same way from c′. Since X_i ≥ 2X_{i−1} and |σ| > X_i for i < t, the vertices r_0, …, r_{t−1}, r′_{t−1}, …, r′_0 appear on σ in this order. The segments from r_{i−1} to r_i and from r′_i to r′_{i−1} are shortest paths of length at most X_i, so Lemma 2 gives error at most 2 for each. For t < k the middle segment has length at most X_t and both ends in R_{t−1}, so its error is at most 2 as well, and the sum is at most 4(t−1) + 2 ≤ 4(k−1). For t = k the middle segment is exact, and the sum is at most 4(k−1). By [1, Theorem 9] the error for all pairs is at most 4(k−1) + 4 = 4k. ∎

## 6. Checks

- `sim/check_quadratic.py`: the graphs of Section 2, and variants with spacing 1 and 3 between the attachments. For spacing 2 it checks, for all patterns of the edges at one a and one d and L ≤ 5, that two missing edges at a level give error at least 4. It also checks that the double stars have error 4 over all pairs and levels, and that greedy minimal spanners of small graphs for random edge orders have at least ML edges in A×B and C×D.
- `sim/check_depth.py`: six graphs of Section 3 with p, L ≤ 3 and M ≤ 2. For every row, column, level, a and d, removing only the two edges ab and cd gives error at least 4.
- `sim/check_error4.py`: five graphs of Section 4 with g, m, h ≤ 3 and M = 2. It checks that the paths Q are edge-disjoint, that the shortest path from a to d is unique at the level of Q, and that the error is at least 6 when the edges ab and cd and any one edge of Q are missing, for one a and one d per gadget.
- `sim/check_upper.py`: the construction of Section 5 with small artificial parameters, and with a simpler preserver, on random and structured graphs. It checks the size bound of Lemma 2, the error of the segments, and the error for all pairs at all levels, which stays far below 4k on these graphs. The total size is not checked.

The scripts do not test the asymptotic exponents.

## 7. Limits

- For 4 ≤ β < 6 the bounds Ω(n^{11/7}) and Õ(n^{5/3}) do not meet. For constant β ≥ 6 the lower bound is Ω(n^{3/2}) from [1], and for 6 ≤ β < 8 the upper bound is that of [1] as well.
- For β = 4k with constant k ≥ 2 the upper exponent 1 + (k+1)/(2k+1) stays above the lower exponent 3/2.
- In Theorem 2 the upper bound needs β ≥ 2. The lower bound holds for smaller β as well.
- The upper bound of Theorem 2 uses the clustering of [1]. Theorem 4 also uses its hitting sets and its subset preserver.

## References

1. D. Bilò, L. Gualà, S. Leucci, G. Proietti, A. Straziota. Hierarchical Spanners. ESA 2026, LIPIcs, article 145. doi:10.4230/LIPIcs.ESA.2026.145.
2. D. Aingworth, C. Chekuri, P. Indyk, R. Motwani. Fast Estimation of Diameter and Shortest Paths (Without Matrix Multiplication). SIAM Journal on Computing 28(4), 1999.
3. M. B. T. Knudsen. Additive Spanners and Distance Oracles in Quadratic Time. ICALP 2017, LIPIcs, article 64. doi:10.4230/LIPIcs.ICALP.2017.64.
