# Exact shortest paths on bounded-genus networks

Posted 8 Dec 2026. Status: Proof.paper, with the proof below, the checks in [`sim/`](sim/) and the counting and iteration in [Lean](#lean).

## Result

**Genus SSSP Theorem.** Let G be a directed network in the CONGEST model with n vertices, hop diameter D, nonnegative integer arc weights in {0, …, n^{O(1)}}, a source s, and a cellular embedding in an orientable surface of genus g ≥ 1, given to every vertex as the cyclic order of its edges. Then every vertex learns its exact distance from s in Õ(g²D²) rounds, with high probability. For g = 0 the same algorithm is the planar one and takes Õ(D) rounds.

It assumes the three cited results of the Label Theorem in [exact-shortest-paths-and-flows-on-planar-graphs](../exact-shortest-paths-and-flows-on-planar-graphs/), through Theorem A and Lemma V there, and the part-wise aggregation of [1] for genus-g graphs. Õ hides factors polylogarithmic in n.

| Problem | Previous best bound | Here |
|---|---|---|
| Exact directed SSSP, genus-g networks with an embedding, CONGEST | Õ(√n·D^{1/4} + D) [2] and Õ(√n + D + n^{2/5+o(1)}D^{2/5}) [3], for all networks | Õ(g²D²) |

To our knowledge no bound that depends only on g and D was known for exact shortest paths beyond planar networks. The new bound is smaller than those of [2, 3] when g²D² is below √n.

## 1. Tools

- **(O) Exact distances with offsets on planar networks.** On a planar network H with a known embedding, hop diameter D_H and nonnegative integer weights of polynomial size, given offsets φ on a vertex set S, every vertex v learns min_{u∈S} φ(u) + d_H(u, v) in Õ(D_H) rounds. This is Theorem A with Lemma V of the planar folder, from the three cited results of the Label Theorem.
- **(P) Part-wise aggregation on genus-g graphs** [1, 5]. Graphs of genus at most g and hop diameter D′ have low-congestion shortcuts of quality Õ(gD′) [5], and [1] constructs them in Õ(gD′) rounds with high probability, with no embedding. Then, for vertex-disjoint connected parts, every part learns a minimum or sum of values of its vertices in Õ(gD′) rounds. With O(log n) such steps, the vertices also learn an identifier of their part when a part is only given by the edges inside it, as connected components are found in the minor-aggregation model.

## 2. The cut graph

**Corner graph.** Every vertex v replaces itself by a small plane gadget: one node per corner of v (the angle between two consecutive edges), a cycle through these nodes in rotation order, and a balanced binary tree inside the cycle with the corners as leaves. For every edge (u, v) and each of its two sides, a *face edge* joins the corner of u and the corner of v on that side. The corner graph Ĝ is embedded in the same surface without crossings, so its genus is at most g, and its hop diameter is O(D log n). Each vertex simulates its gadget, and every edge of G carries the messages of its two face edges, so a round of Ĝ takes O(1) rounds of G.

**Faces and the tree.** Let T be a BFS tree of G with root r, of depth at most D. The corners of one face, joined by its face edges, form a connected part of Ĝ, and different faces give disjoint parts. By (P), every corner learns the least identifier of its face in Õ(gD) rounds; the face edges and the corners are known locally, so the parts are given by the edges inside them.

**Cotree.** The dual graph G* restricted to the edges not in T is connected. A spanning tree C of it is found by the Borůvka method in O(log n) phases. A part is a set of faces already joined; it is connected in Ĝ through the face edges of its faces and, for each dual edge e* already chosen, one cycle edge of the gadget at an end of e that joins the two corners on both sides of e. In each phase every part finds, by (P), the least dual edge to another part, with identifiers breaking ties, and the merged parts learn new identifiers by (P). This takes Õ(gD) rounds.

**Lemma 1.** The set L of edges in neither T nor C has exactly 2g edges.

*Proof.* T has n − 1 edges and C has f − 1, where f is the number of faces. By Euler's formula for a cellular embedding, m − (n − 1) − (f − 1) = 2 − (n − m + f) = 2g. ∎

**The cut graph Z.** Let Z be the union of L and of the edges of the smallest subtree of T that contains all ends of the edges of L. An edge (v, p) of T with parent p lies in Z exactly when the subtree of v contains some but not all ends of L, which one convergecast on T decides. So

    |Z| ≤ 2g + 4g·D,

since the subtree lies in the union of the tree paths from the at most 4g ends of L to the root, each of at most D edges. For g = 0, Z is empty.

**Lemma 2 (planar cut).** Cutting the surface along Z gives an open disc. Let G_Z be the graph obtained from G by cutting along Z: every vertex z of Z is split into one *copy* per wedge, where a wedge is the set of edges of G at z strictly between two consecutive edges of Z in rotation order. Every edge of G not in Z joins the copies that hold it, and every edge of Z becomes two edges, one on each of its sides. Then G_Z is a connected plane graph whose copies all lie on one face, and its embedding is known locally.

*Proof.* T ∪ L is the cut graph of the tree-cotree decomposition [4]: its complement in the surface is the interior of the dual tree C, an open disc. Removing the leaf branches of T that carry no edge of L does not change this, since cutting along a tree that hangs off a cut graph only opens a slit that closes again in the disc. So the surface cut along Z is a closed disc whose boundary walk runs once along each side of each edge of Z, and G_Z is drawn on it. Each vertex of Z knows its wedges and the side of each edge of Z, so it knows the rotation of each of its copies. ∎

**Lemma 3 (hop diameter).** G_Z has hop diameter at most 4D + |Z|.

*Proof.* Every node x of G_Z reaches a copy within 2D hops: the tree path from its vertex to r, followed if needed by the tree path from r to the subtree of Z, uses no edge of Z before its first vertex of Z. All copies lie on the boundary walk, of length 2|Z|, so two of them are at most |Z| apart along it. ∎

Each node of G_Z is simulated by its vertex of G. An edge of G carries at most two edges of G_Z, so a round of G_Z takes O(1) rounds of G.

## 3. Distances

Let R = |V(Z)| + 1. Start with offsets φ = 0 on every copy of s (on s itself if s ∉ Z). Repeat R times:
1. run (O) on G_Z with the offsets φ, so every node x of G_Z learns δ(x);
2. every vertex v of G sets d(v) = min δ(x) over its copies x, and gives all its copies the offset d(v).

The output of v is d(v) after the last run.

**Lemma 4.** After R runs, d(v) = d_G(s, v) for every v.

*Proof.* Every value is the length of a walk in G from s to v, since a path in G_Z maps to a walk in G of the same weight and moving between copies of one vertex costs nothing. So d(v) ≥ d_G(s, v). Let P be a shortest path from s to v. Cut P at every vertex of Z on it. Each piece starts and ends at a vertex of Z or at an end of P and has no vertex of Z inside. So its edges are edges of G not in Z, or it is a single edge of Z, and in both cases it is a path in G_Z between copies of its ends. P has at most |V(Z)| + 1 pieces. Every node keeps its own offset as a candidate in (O), so values never increase from one run to the next. By induction on j, after run j every copy of the end of the j-th piece has offset at most the length of the first j pieces. ∎

## 4. Rounds

- BFS tree, faces, cotree and Z: Õ(gD), by (P) and convergecasts.
- R = |V(Z)| + 1 = |Z| − 2g + 2 ≤ 4gD + 2 runs of (O), since Z is connected with cycle rank 2g, on a network of hop diameter at most 4D + |Z| = O(gD), each Õ(gD).

The total is Õ(g²D²) for g ≥ 1. For g = 0, Z is empty, R = 1, G_Z = G and the bound is Õ(D). Since g and |V(Z)| are found by aggregation, every vertex knows R. Aggregation (P) holds with high probability, and the bound holds with the same probability.

## 5. Checks

[`sim/gsssp.py`](sim/gsssp.py) builds Delaunay graphs on 25 to 110 random points and inserts one to six extra edges at random places in the rotations, which gives embeddings of genus 0 to 6. The arcs are directed, with weights up to 1, 10 or 1000, and some are missing. On each instance it computes the faces, a BFS tree, a cotree and Z as above. It asserts:
- that |L| = 2g;
- that |Z| ≤ 4gD + 2g;
- that every edge of G_Z pairs two half-edges;
- that G_Z is connected and planar (Euler's formula on its rotation system), with all copies on one face;
- the hop diameter bound of Lemma 3;
- that the iteration of Section 3 gives the exact distances of G within |V(Z)| + 1 runs, and within one run for g = 0.

A run of 5 minutes passed 40030 instances, with genus up to 6, up to 64 vertices of Z and at most 9 runs of the iteration.

```
python3 -I gsssp.py SEED SECS
```

## 6. Scope

- Theorem A and Lemma V are used as stated in the planar folder, with their three cited results. Part-wise aggregation on genus-g graphs is taken from [1, 5].
- The embedding is part of the input. Computing an embedding of a bounded-genus network in this model is not covered.
- The simulation checks the cut graph and the iteration sequentially. It does not run the distributed algorithm or measure rounds.
- Lean covers the arithmetic of Lemma 1, the bound |Z| ≤ 2g + 4gD from the ends of L, the arithmetic of R ≤ 4gD + 2 from the edge count of Z, and the iteration of Lemma 4 with the oracle as one minimum over copies (with finite start values above every distance in place of missing offsets), in the form of the [Lean](#lean) section. Not formalized: the tools (O) and (P), the corner graph and cotree, Lemmas 2 and 3, that Z is connected with |V(Z)| − 1 + 2g edges, that the convergecast of Section 2 marks exactly the edges of the smallest subtree, that the distances of G_Z map to walks of G, that each piece of P is a path of G_Z between copies of its ends, and the round counts.

## Lean

[`lean/GenusCount.lean`](lean/GenusCount.lean), Lean 4 with Mathlib, standard axioms only ([`lean/axioms.txt`](lean/axioms.txt)).

- `card_leftover_eq` (Lemma 1, arithmetic). For integers with n − m + f = 2 − 2g, t = n − 1 and c = f − 1, m − t − c = 2g.
- `card_steiner_le`, `card_cut_le` (size of Z). A tree edge is named by its lower end u. If every edge of the tree part of Z has some end e of L in the subtree of u, that is, u = par^k(e) for some k below the depth of e, and the ends have depth at most D, then the tree part has at most |ends|·D edges; with |L| = 2g and at most 4g ends, Z has at most 2g + 4gD edges. `card_steiner_le_nonvacuous` gives a path where the bound of `card_steiner_le` holds with equality and shows that a vertex above no end is not in the tree part. `card_union_paths_le` is the general bound: a union of k edge sets of at most D edges each has at most kD edges.
- `runs_le` (Rounds). If Z has v vertices and v − 1 + 2g edges (connected, cycle rank 2g) and at most 2g + 4gD edges, then R = v + 1 ≤ 4gD + 2. `runs_le_nonvacuous` shows that the bound is attained and that it fails without the edge bound.
- `iterate_exact` (Lemma 4, iteration). Values `runs k v` after k runs never fall below the true distances d and never increase from one run to the next; the start has value at most 0; a shortest path to a vertex is cut into m pieces whose inner cut points are distinct vertices of a set Z, and every run relaxes every piece (`runs (k+1) (end of piece i) ≤ runs k (start of piece i) + length of piece i`). Then after |Z| + 1 runs the value of the vertex is its exact distance; here the Lean `Z` is the vertex set V(Z), so this is R = |V(Z)| + 1. `pieces_le_card` gives m ≤ |Z| + 1 and `iterate_le` the induction over runs. `iterate_exact_nonvacuous` gives a path with two pieces where all hypotheses hold and one run is not enough.
- `oracle_iterate_exact` (Lemma 4 with the oracle). `oracleNext` is one run: every copy c learns the least φ(π u) + d_Z(u, c) over all nodes u of G_Z, with π the vertex of a copy and d_Z the distances of G_Z, and every vertex takes the least value over its copies. Assume that every path of G_Z maps to a walk of G (d(π c) ≤ d(π u) + d_Z(u, c)), that d_Z(c, c) = 0, that the start values are at least d and at most 0 at s (nodes without an offset in the first run are modelled by a finite value above every distance), and that each piece of a shortest path to z_m joins a copy of z_i to a copy of z_{i+1} within its length, with distinct inner cut points in Z. Then after |V(Z)| + 1 runs of `oracleNext` the value of z_m is d(z_m) (the Lean `Z` is V(Z)); soundness and monotonicity of the values are proved here, not assumed (`oracleNext_le`, `oracleNext_attained`). `oracle_iterate_exact_nonvacuous` gives a path 0 → 1 → 2 cut at vertex 1, which has two copies, where all hypotheses hold and one run leaves the end above its distance.

## References

1. B. Haeupler, T. Izumi, G. Zuzic. Low-Congestion Shortcuts without Embedding. PODC 2016; Distributed Computing 34 (2021), arXiv:1607.07553.
2. S. Chechik, D. Mukhtar. Single-Source Shortest Paths in the CONGEST Model with Improved Bound. PODC 2020.
3. N. Cao, J. T. Fineman, K. Russell. Parallel Exact Shortest Paths in Almost Linear Work and Square Root Depth. SODA 2023; and V. Rozhoň, B. Haeupler, A. Martinsson, C. Grunau, G. Zuzic. Parallel Breadth-First Search and Exact Shortest Paths and Stronger Notions for Approximate Distances. STOC 2023.
4. D. Eppstein. Dynamic Generators of Topologically Embedded Graphs. SODA 2003.
5. M. Ghaffari, B. Haeupler. Distributed Algorithms for Planar Networks II: Low-Congestion Shortcuts, MST, and Min-Cut. SODA 2016.
