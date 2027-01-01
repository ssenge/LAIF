# Additive spanners of hierarchical graphs

**Date:** 27 December 2026. **Status:** Proof.paper, with written proofs of all four theorems below. The constructions are tested by scripts on small cases.

A *hierarchical graph* of depth L is a vertex set V with n vertices and pairwise disjoint edge sets E_1, …, E_L. The graph at level ℓ is G_ℓ = (V, E_1 ∪ … ∪ E_ℓ). Graphs are undirected and unweighted. For a set H ⊆ E_1 ∪ … ∪ E_L let H_ℓ = H ∩ G_ℓ. H is an (all-pairs) *hierarchical β-additive spanner* if d(u,v,H_ℓ) ≤ d(u,v,G_ℓ) + β for all u, v and every ℓ. Its size is the number of edges |H|. The *error* of a pair at level ℓ is d(u,v,H_ℓ) − d(u,v,G_ℓ). Distances between unconnected vertices are infinite, and such pairs impose no condition. Õ hides factors polylogarithmic in n.

In [1] the graph G_L is connected. This is no restriction here: a further level with edges that join the components changes no earlier level.

Finding a lower bound Ω(n^{3/2+ε}) for some constant ε > 0 and β = 2 is stated as an open problem in [1]. Theorem 1 gives Ω(n²).

## 1. Results

**Theorem 1.** For every n ≥ 6 there is a hierarchical graph with n vertices in which every hierarchical β-additive spanner with β < 4 has at least ⌊(n+2)/8⌋² = n²/64 − O(n) edges.

**Theorem 2 (depth).** Let 1 ≤ L ≤ n. Every hierarchical graph with n vertices and depth L has a hierarchical 2-additive spanner with O(n^{3/2}√L) edges. There are hierarchical graphs with Θ(n) vertices and depth L in which every hierarchical β-additive spanner with β < 4 has Ω(n^{3/2}√L) edges.

**Theorem 3.** There are n-vertex hierarchical graphs in which every hierarchical β-additive spanner with β < 6 has Ω(n^{8/5}) edges.

**Theorem 4.** Let k ≥ 2 be a constant. Every n-vertex hierarchical graph has a hierarchical 4k-additive spanner with O(n^{1+(k+1)/(2k+1)} log n) edges.

| Error β | Previous best lower bound | Previous best upper bound | Here |
|---|---|---|---|
| 2 ≤ β < 4 | Ω(n^{3/2}) [1] | O(n²), trivial; at depth L also O(L·n^{3/2}), one spanner per level, and O(n^{5/3}L^{1/3}), implied by [1] | Θ(n²); Θ(n^{3/2}√L) for depth L ≤ n |
| 4 ≤ β < 6 | Ω(n^{3/2}) [1] | O(n^{5/3} log^{1/3} n) [1] | Ω(n^{8/5}) |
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

**Upper bound.** By [1, Theorem 11] a hierarchical preserver for the pairs S × V, where S is the set of at most n/Δ cluster centres of [1, Section 5] and f is its size, gives a hierarchical 2-additive spanner of size O(f + nΔ + n²/Δ). For every s ∈ S and every ℓ take a breadth-first search tree of G_ℓ from s, so f ≤ (n/Δ)·n·L. With Δ = ⌈√(nL)⌉ the size is O(n^{3/2}√L).

**Lower bound.** Arrange copies of a longer link in a square. Let p, M ≥ 1. For every row r ∈ [p] there is a set A_r and for every column c ∈ [p] a set D_c, each of size M. Every pair (r,c) has vertices b_{rc}^ℓ and c_{rc}^ℓ for ℓ ≤ L and a path P_{rc} with 4(2L−1) edges. Its points p_{rc}^ℓ and q_{rc}^ℓ have distance 4(ℓ−1) from its first and last vertex. Level 1 has the paths, all edges A_r × {b_{rc}^ℓ : c, ℓ} and all edges {c_{rc}^ℓ : r, ℓ} × D_c. Level ℓ also gets the edges b_{rc}^ℓp_{rc}^ℓ and q_{rc}^ℓc_{rc}^ℓ, for every (r,c) and including ℓ = 1.

The set A_r with its vertices b is called row component r, and D_c with its vertices c is column component c. They are joined only by P_{rc}. Fix ℓ, r, c, a ∈ A_r and d ∈ D_c, and let λ = 4(2(L−ℓ)+1) be the distance of p_{rc}^ℓ and q_{rc}^ℓ on the path. Then d(a,d,G_ℓ) ≤ λ + 4. Suppose that ab_{rc}^ℓ and c_{rc}^ℓd are both missing in H. Consider a walk from a to d in H_ℓ and its crossings from one component to another.

- *One crossing.* It uses P_{rc} between b_{rc}^i and c_{rc}^j with i, j ≤ ℓ and has length 2 + λ + 4(ℓ−i) + 4(ℓ−j). At least one edge comes before it and one after it. If (i,j) ≠ (ℓ,ℓ), the walk has length at least λ + 8. If i = j = ℓ, then the walk needs at least 3 edges from a to b_{rc}^ℓ: all neighbours of a are vertices b of row r, and none of them is adjacent to b_{rc}^ℓ. The same holds at d, so the length is at least λ + 8.
- *More crossings.* The components and paths form a bipartite graph, so their number is odd and at least 3. Each has length at least λ + 2, and the first and last edge are extra. The length is at least 3λ + 8 ≥ λ + 8.

So the error is at least 4. Hence for every (r,c,ℓ) the spanner contains M edges at b_{rc}^ℓ or M edges at c_{rc}^ℓ, and |H| ≥ p²LM. The graph has 2pM + p²(2L + 4(2L−1) + 1) vertices. With p = ⌊√(n/L)⌋ and M = ⌊n/p⌋ this is Θ(n), and |H| = Ω(n^{3/2}√L). ∎

## 4. Error below 6 (Theorem 3)

**Construction.** Let g, h, T, F ≥ 1.

*Middle part.* It has layers 0..h, each a copy of {0..W−1} with W = g² + hT. Write (k,a) for the vertex a of layer k.

*Gadgets.* Source gadget i ∈ {0..g−1} has a set A_i of F vertices, centres c_i^1..c_i^T and a path with the positions 2, 3, …, 4T−1. Put P_t = 2t and Q_t = 4T+1−2t, so P_t ≤ 2T < Q_t. Target gadget j ∈ {0..g−1} is a disjoint copy with a set D_j and centres e_j^1..e_j^T.

*Levels.* Level 1 has the paths of all gadgets. Then come the phases t = 1, …, T. Phase t starts with one level that joins each centre c_i^t to position P_t of its path and to all of A_i, and each e_j^t to position P_t of its path and to all of D_j. Then it has g² levels (t,i,j), in lexicographic order of (i,j). With b(i,j) = g(g−1−i) + j, level (t,i,j) has

- the *line* Λ(t,i,j) with the vertices (k, b(i,j) + kt), k = 0..h, that is h edges of *slope* t,
- the edges from position Q_t of source gadget i to (0, b(i,j)) and from position Q_t of target gadget j to (h, b(i,j) + ht).

The map b is a bijection onto {0..g²−1}, so the lines fit into the layers. Lines of one phase are parallel, and lines of different phases have different slopes. So all lines are edge-disjoint. The attachment edges are distinct as well.

**(a) Parity.** The graph is bipartite: colour A_i with 0, centres with 1, position p with p mod 2, and layer k with k mod 2. For target gadgets add h to the colours. So all walks between two fixed vertices have lengths of the same parity.

**(b) The middle.** Give every source gadget the height 0, every target gadget the height h and layer k the height k. Heights of adjacent vertices differ by at most 1. So a walk from layer 0 to layer h has at least h edges. If it has exactly h, it goes up one layer in each step and uses only edges of lines.

**(c) The line is the only short route.** Look at the graph up to level (t,i,j). Let s be a vertex of layer 0 attached to position Q_t of source gadget i, and e a vertex of layer h attached to position Q_t of target gadget j. Every walk with h edges from s to e is the line Λ(t,i,j). By the order of the levels, s = (0, b(i,j′)) with j′ ≤ j, and e = (h, b(i′,j) + ht) with i′ ≤ i. The positions differ by

ht + b(i′,j) − b(i,j′) = ht + g(i−i′) + (j−j′) ≥ ht,

with equality only for i′ = i and j′ = j. By (b) the walk consists of h edges of lines, and all slopes present are at most t. So equality holds, every edge has slope t, and the walk is Λ(t,i,j).

**(d) The ends.** Let x ∈ A_i, y ∈ D_j and δ = Q_t − P_t. Take a walk from x to y in the graph up to level (t,i,j). Its first edge that leaves source gadget i starts at some position Q_u, and c_i^v is the last centre before it. Here u, v ≤ t, since later attachments and centre edges are not present yet. After it the walk stays on the path of the gadget, since a vertex of A_i is left only through a centre. If the walk needs r edges from x to this last visit of c_i^v, the part up to and including the attachment edge has length at least

r + 1 + (Q_u − P_v) + 1 = r + 2 + δ + 2(t−u) + 2(t−v).

Here r ≥ 1, and r is odd by (a). So the length is at least δ + 3. It is at least δ + 5 if the walk does not use the edge xc_i^t: then v < t or r ≥ 3. It is larger by a further 2 if u < t. The same holds for the part from the last edge that enters target gadget j. Between the two parts the walk leads from layer 0 to layer h. Therefore d(x,y) = 2(δ+3) + h at level (t,i,j), attained through c_i^t, Λ(t,i,j) and e_j^t.

**Lemma 2.** Let H be hierarchical β-additive with β < 6. For all t, i, j, H contains all F edges between c_i^t and A_i, or all F edges between e_j^t and D_j, or the line Λ(t,i,j).

*Proof.* Otherwise there are x ∈ A_i and y ∈ D_j such that H misses xc_i^t, ye_j^t and an edge of the line. Take a walk from x to y in H at level (t,i,j), if there is one. By (d) its two ends cost at least 2 + 2 more than in the graph. If one of them uses an attachment of an earlier phase, it costs another 2, and the middle has at least h edges. Otherwise the middle, from the first exit from source gadget i to the last entry into target gadget j, is a walk as in (c) that is not the line, so it has more than h edges, and by (a) at least h + 2. In both cases the error is at least 6. ∎

**Counting.** Fix t. If at most g/2 of the centres c_i^t, or at most g/2 of the centres e_j^t, miss an edge to their set, H has at least gF/2 edges at centres of phase t. Otherwise it contains more than g²/4 lines of phase t, which are edge-disjoint. Hence

|H| ≥ T·min(gF/2, g²h/4).

The graph has 2g(F + 5T − 2) + (h+1)(g² + hT) vertices. For an integer q ≥ 1 take h = q, g = q² and T = F = q³. This gives 14q⁵ + 2q⁴ − 4q² ≤ 16q⁵ vertices and |H| ≥ q⁸/4. For other n ≥ 16 take the largest q with 16q⁵ ≤ n and add isolated vertices. ∎

## 5. Larger error (Theorem 4)

**Tools from [1].** For a parameter Δ, the clustering of [1, Section 5] gives a set H_C of O(nΔ) edges and at most n/Δ disjoint clusters [1, Lemma 7]. A cluster has a centre, a star that joins the centre to its other vertices, and a first level from which the star is present in H_C. If an edge of G_ℓ is not in H_C, one of its ends lies in a cluster whose star is present at level ℓ [1, Lemma 8]. Let S be the set of centres. A hierarchical β′-additive spanner for the pairs S × S, together with H_C and O(n²/Δ) further edges, is a hierarchical (β′+4)-additive spanner for all pairs [1, Theorem 9].

**Lemma 3 (path buying over levels).** Let U, U′ ⊆ V and X ≥ 1. There is a set H ⊇ H_C with at most 6(|U|+|U′|)(n/Δ)(X+1) edges outside H_C such that d(u,v,H_ℓ) ≤ d(u,v,G_ℓ) + 2 for all ℓ, u ∈ U, v ∈ U′ with d(u,v,G_ℓ) ≤ X.

*Proof.* Start with H_C. For ℓ = 1, …, L, and for each such pair (u,v) in turn, check whether the current error at level ℓ is larger than 2. If so, add a shortest path π of G_ℓ from u to v. Let y be the number of clusters that meet π and have their star in G_ℓ. Every edge of π outside H_C has an end in one of them. A cluster with its star in G_ℓ has at most 3 vertices on π, since π is a shortest path, and a vertex lies on at most 2 edges of π. So at most 6y edges are added.

Let K be one of these clusters and w a vertex of K on π. If, before the step, the distance from u to K in H_ℓ was at most d(u,w,π) and the distance from K to v at most d(w,v,π), then the star of K would give d(u,v,H_ℓ) ≤ d(u,v,G_ℓ) + 2. So at least one of these two distances drops in the step, to a value of at most X. Such a distance, from a vertex of U or U′ to a cluster in the current graph H_ℓ, never increases, because H grows and so does ℓ. So it can drop to a value in {0..X} at most X+1 times. There are at most (|U|+|U′|)(n/Δ) of them. ∎

**Construction.** Let k ≥ 2 be constant, Δ = ⌈n^{(k+1)/(2k+1)}⌉ and X_i = n^{(k+1+i)/(2k+1)} for 1 ≤ i ≤ k−1. For n large enough X_{i+1} ≥ 2X_i and X_1 ≥ 4; smaller n are covered by the constant. Empty levels can be dropped, so L ≤ n². For all c, c′ ∈ S and all ℓ fix a shortest path σ of G_ℓ from c to c′, if there is one. Let R_0 = S. For 1 ≤ i < k let R_i be a set of O(n log n / X_i) vertices that hits, on every σ of length more than X_i, the vertices at positions [X_i/4, X_i/2) counted from either end [1, Lemma 4]. H consists of

- H_C and the O(n²/Δ) edges of [1, Theorem 9],
- the sets of Lemma 3 for U = R_{i−1}, U′ = R_{i−1} ∪ R_i and X = X_i, for 1 ≤ i < k,
- the hierarchical preserver of [1, Theorem 5] for the pairs R_{k−1} × R_{k−1}.

**Size.** H_C and the edges of Theorem 9 have O(nΔ + n²/Δ) = O(nΔ) edges. Lemma 3 adds O((|R_{i−1}|+|R_i|)(n/Δ)X_i) edges. For i = 1 the set S gives (n/Δ)²X_1 ≤ n^{(3k+2)/(2k+1)} ≤ nΔ. For i ≥ 2 the set R_{i−1} gives O(n² log n · X_i/(X_{i−1}Δ)) = O(nΔ log n), as X_i/X_{i−1} = n^{1/(2k+1)}. The set R_i gives O(n² log n / Δ), which is smaller. The preserver has O(n√(|R_{k−1}| n log n)) = O(n² log n / √X_{k−1}) edges, and X_{k−1} = n^{2k/(2k+1)}, so this is O(n^{(3k+2)/(2k+1)} log n). The total is O(n^{1+(k+1)/(2k+1)} log n).

**Error.** Let c, c′ ∈ S be connected in G_ℓ, σ their fixed path and |σ| its length. Let t be the least i < k with |σ| ≤ X_i, or t = k if there is none. Put r_0 = c, and for 1 ≤ i < t let r_i ∈ R_i be on σ at a position in [X_i/4, X_i/2) from c. Define r′_i in the same way from c′. Since X_i ≥ 2X_{i−1} and |σ| > X_i for i < t, the vertices r_0, …, r_{t−1}, r′_{t−1}, …, r′_0 appear on σ in this order. The segments from r_{i−1} to r_i and from r′_i to r′_{i−1} are shortest paths of length at most X_i, so Lemma 3 gives error at most 2 for each. For t < k the middle segment has length at most X_t and both ends in R_{t−1}, so its error is at most 2 as well, and the sum is at most 4(t−1) + 2 ≤ 4(k−1). For t = k the middle segment is exact, and the sum is at most 4(k−1). By [1, Theorem 9] the error for all pairs is at most 4(k−1) + 4 = 4k. ∎

## 6. Checks

- `sim/check_quadratic.py`: the graphs of Section 2, and variants with spacing 1 and 3 between the attachments. For spacing 2 it checks, for all patterns of the edges at one a and one d and L ≤ 5, that two missing edges at a level give error at least 4. It also checks that the double stars have error 4 over all pairs and levels, and that greedy minimal spanners of small graphs for random edge orders have at least ML edges in A×B and C×D.
- `sim/check_depth.py`: six graphs of Section 3 with p, L ≤ 3 and M ≤ 2. For every row, column, level, a and d, removing only the two edges ab and cd gives error at least 4.
- `sim/check_error4.py`: the graphs of Section 4 for several parameters with h ≤ 4, g ≤ 9 and T ≤ 27. It checks the number of vertices, that the levels are disjoint, the distance d(x,y) of (d), and that the error is at least 6 when the edges xc_i^t and ye_j^t and any one edge of the line are missing, for one random pair x, y per tested level. The small graphs are tested at all levels, the larger ones at random levels.
- `sim/check_upper.py`: the construction of Section 5 with small artificial parameters, and with a simpler preserver, on random and structured graphs. It checks the size bound of Lemma 3, the error of the segments, and the error for all pairs at all levels, which stays far below 4k on these graphs. The total size is not checked.

The scripts do not test the asymptotic exponents.

## 7. Limits

- For 4 ≤ β < 6 the bounds Ω(n^{8/5}) and Õ(n^{5/3}) do not meet. The graphs of Theorem 3 have depth Θ(n^{7/5}). For constant β ≥ 6 the lower bound is Ω(n^{3/2}) from [1], and for 6 ≤ β < 8 the upper bound is that of [1] as well.
- For β = 4k with constant k ≥ 2 the upper exponent 1 + (k+1)/(2k+1) stays above the lower exponent 3/2.
- In Theorem 2 the upper bound needs β ≥ 2. The lower bound holds for smaller β as well.
- The upper bound of Theorem 2 uses the clustering of [1]. Theorem 4 also uses its hitting sets and its subset preserver.

## References

1. D. Bilò, L. Gualà, S. Leucci, G. Proietti, A. Straziota. Hierarchical Spanners. ESA 2026, LIPIcs, article 145. doi:10.4230/LIPIcs.ESA.2026.145.
2. D. Aingworth, C. Chekuri, P. Indyk, R. Motwani. Fast Estimation of Diameter and Shortest Paths (Without Matrix Multiplication). SIAM Journal on Computing 28(4), 1999.
3. M. B. T. Knudsen. Additive Spanners and Distance Oracles in Quadratic Time. ICALP 2017, LIPIcs, article 64. doi:10.4230/LIPIcs.ICALP.2017.64.
