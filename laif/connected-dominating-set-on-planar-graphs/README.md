# Connected dominating sets of planar networks in a constant number of rounds

Posted 11 Dec 2026. Status: Claim, with the proofs below, numerical checks of the connection step in [sim](sim/), and a Lean proof of the connection step and its rounds in the message model, assuming Euler's edge bound for the cluster graph and, for the ratio of Corollary 4, the algorithm of [1], in [lean](lean/).

## Result

Theorems 1 and 2 and Corollaries 3 and 4 use the LOCAL model: synchronous rounds, messages of unbounded size, unique identifiers and unbounded local computation. The input is a connected planar graph G with at least two vertices, which is also the communication network. A set S of vertices is a connected dominating set if every vertex is in S or has a neighbour in S, and S induces a connected subgraph. It is a total dominating set if every vertex, including those in S, has a neighbour in S. We write γ(G), γ_t(G) and γ_c(G) for the minimum sizes of a dominating set, a total dominating set and a connected dominating set, with γ_f(G) and γ_{t,f}(G) for the optima of the linear relaxations of the first two. A connected dominating set with at least two vertices is total dominating, so γ_{t,f}(G) ≤ γ_t(G) ≤ γ_c(G) whenever γ_c(G) ≥ 2, that is, whenever no vertex is adjacent to all others.

**Theorem 1.** For every ε ∈ (0, 1] there is a deterministic algorithm that, on every connected planar network with at least two vertices, computes a connected dominating set S with

|S| ≤ (12 + ε) · γ_{t,f}(G) ≤ (12 + ε) · γ_t(G)

in O(1/ε) rounds. In particular |S| ≤ (12 + ε) · γ_c(G) whenever γ_c(G) ≥ 2.

**Theorem 2.** For every ε ∈ (0, 1] there is a deterministic algorithm that computes, in O(1/ε) rounds, a connected dominating set S with |S| ≤ (21 + ε) · γ_f(G).

Theorem 2 is stated against the fractional dominating set optimum, against which Theorem 1 gives only 24 + 2ε, since γ_{t,f}(G) ≤ 2 γ_f(G).

**Corollary 3.** For every ε ∈ (0, 1] there is a randomized algorithm with a constant number of rounds, depending on ε, that always outputs a connected dominating set S, with expected size E|S| ≤ (2 + ε) · γ_t(G), so E|S| ≤ (2 + ε) · γ_c(G) whenever γ_c(G) ≥ 2.

**Corollary 4.** For every ε ∈ (0, 1] there is a deterministic algorithm that, if all vertices know a common polynomial bound on the identifiers, computes in O(log* n) rounds, with a constant depending on ε, a connected dominating set S with |S| ≤ (2 + ε) · γ_t(G), so |S| ≤ (2 + ε) · γ_c(G) whenever γ_c(G) ≥ 2.

Theorem 5 uses the broadcast CONGEST model: in every round each vertex sends one message of O(log n) bits, the same to all its neighbours. Every vertex knows a number N with n ≤ N ≤ n^{O(1)} that also bounds the identifiers.

**Theorem 5.** For every ε ∈ (0, 1] there are deterministic broadcast CONGEST algorithms with O(f(ε) · log n) rounds, for some function f, that compute connected dominating sets S with |S| ≤ (12 + ε) · γ_{t,f}(G) and with |S| ≤ (2 + ε) · γ_t(G).

For deterministic algorithms with a constant number of rounds, the previous best bound is a ratio of 36 against γ_c(G), implied by the connection step of [2, Lemma 16], which enlarges a dominating set by a factor of 6, applied to the total dominating set of [1]. For randomized algorithms the same connection step applied to the scheme of [1, Theorem D] implies a ratio of about 6 in expectation. In broadcast CONGEST, [2, Theorem 10] gives on every class of bounded expansion a constant ratio in O(log n) rounds; on planar graphs this constant is 3c₀², where c₀ bounds the weak 3-reachability sets of the order computed there. The algorithms below use the dominating sets of [1] and a different connection step, which uses planarity. Sparse connected spanning subgraphs of large girth also give the linear-size skeletons of [3].

## Connection step

The input is a total dominating set T, or for Theorem 2 a dominating set D, which takes its place below. Let L ≥ 3 be an integer.

1. Every vertex v joins the cell of a member of T: v itself if v ∈ T, otherwise its neighbour in T with the smallest identifier. Each cell is a star around its centre.
2. Let H be the graph on T in which a and b are adjacent if some edge of G joins the cells of a and b. The cost of such an edge xy, with x in the cell of a and y in the cell of b, is the number of its ends outside T, which is 0, 1 or 2. For every edge ab of H fix the realizing edge xy of smallest cost, and among those the one with the lexicographically smallest pair (min(id x, id y), max(id x, id y)), and give ab the key (cost, max(id a, id b), min(id a, id b)), ordered lexicographically. Distinct edges of H have distinct keys.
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

**Rounds.** Let r₀ be the number of rounds of the algorithm that computes T. A cycle of H with at most L edges through an edge ab has all its centres within H-distance L of a, and adjacent vertices of H are at distance at most 3 in G, so these centres lie within G-distance 3L of a. Whether a vertex lies in T depends on its ball of radius r₀, its cell on its ball of radius r₀ + 1, and an edge of H at a centre, with its cost, key and realizing edge, on the ball of radius r₀ + 3 around that centre. So whether ab is deleted depends on the ball of radius r₀ + 3L + 3 around a. A vertex x lies in S when it lies in T or realizes an edge ab of K, with a within distance 2 of x, so it decides this from its ball of radius r₀ + 3L + 5, which it collects in r₀ + 3L + 6 rounds. With L = O(1/ε) and r₀ independent of n, this is O(1/ε) rounds for Theorems 1 and 2, and a constant for Corollary 3. For Corollary 4, r₀ = O(log* n) with a constant depending on ε, which gives O(log* n) rounds in total.

**Proof of Corollary 4.** If the vertices know a common polynomial bound on the identifiers, the deterministic algorithm of [1, Theorem D (ii)], applied to total domination, returns in O(log* n) rounds, with a constant depending on δ, a total dominating set T with |T| ≤ (1 + δ) γ_t(G). With δ = ε/6 and L = ⌈12/ε⌉ + 1 the connection step gives |S| < (2 + 4/(L − 1))(1 + δ) γ_t(G) ≤ (2 + ε) γ_t(G), as in the proof of Corollary 3, now without expectation. The rounds are counted above.

## Broadcast CONGEST

The output is the set S of the connection step; only the deletions of step 3 are computed differently.

**Crossing edges.** An edge xy of G with x in the cell of a and y in the cell of b ≠ a is a crossing edge. It gets the key (cost(xy), max(id a, id b), min(id a, id b), min(id x, id y), max(id x, id y)), ordered lexicographically. Let H′ be the multigraph on T with one edge ab for every crossing edge. For each pair a, b the crossing edge of smallest key is the realizing edge of step 2, and these edges are ordered as the edges of H. The edges of H′ that are not the largest edge of a cycle of H′ with at most L edges are exactly the realizing edges of the edges of K. A crossing edge that is not the realizing edge of its pair is the largest edge of a cycle of length 2. Let e be a realizing edge that is the largest edge of a cycle C of H′ with at most L edges. No other edge of C is parallel to e, since such an edge would be larger than e. Replacing every other edge of C by the realizing edge of its pair gives a closed walk of H that passes once through the edge of e and has all other edges smaller; it contains a cycle of H through that edge with at most L edges, of which it is the largest. Cycles of H are cycles of H′.

**Special walks.** Every visit of a walk in G carries a state: C at a centre, X at another vertex reached from its centre, Y at another vertex reached along a crossing edge. The allowed steps are: from C to X along the edge from a centre to a vertex of its cell; from C or X along a crossing edge, to state C if its other end is a centre and to Y otherwise; from Y to C along the edge to its own centre. A special walk is a walk of allowed steps. A walk of H′ realized by crossing edges x₁y₁, x₂y₂, … gives the special walk through the centres a, x₁, y₁, b, x₂, y₂, … with repetitions dropped where x_i or y_i is a centre, and every special walk from a centre to a centre arises in this way. A special walk from a centre with h crossing edges has at most 3h + 1 steps, since every step from C to X is followed by a crossing unless it ends the walk, and every step from Y to C follows a crossing; from any start the bound is 3h + 2. The reverse of a special walk is special, with X and Y exchanged.

**Tables.** Fix a linear order ≺ of V(G). For a vertex v in state s, a vertex m in state t and 0 ≤ h ≤ L − 1, let F(v, s; m, t, h) be the smallest possible largest key of a crossing edge of a special walk from v in state s to m in state t with exactly h crossing edges and no vertex smaller than m under ≺, with −∞ for the walk of length 0 and ∞ if there is no such walk. These values satisfy a recursion over the first step of the walk, F(v, s; m, t, h) = min max(key of the step, F(w, s′; m, t, h′)) over the allowed steps from (v, s) to (w, s′) when m ⪯ v, together with −∞ when v = m, s = t and h = 0, where the key of a step is that of its crossing edge or −∞, and h′ = h − 1 after a crossing and h′ = h otherwise. A finite value needs a path from v to m of length at most 3L − 1 on which m is the smallest vertex, so m lies in the weak (3L − 1)-reachability set of v. After k iterations of the recursion the values are exact for walks of at most k steps, so 3L − 2 iterations give the exact values F(a, C; m, t, h) used below.

**Deletion rule.** A crossing edge xy, with x in the cell of a and y in the cell of b, is deleted if there are a vertex m, a pair of states (t₁, t₂) ∈ {(C, C), (X, Y), (Y, X)} and h₁ + h₂ ≤ L − 1 with max(F(a, C; m, t₁, h₁), F(b, C; m, t₂, h₂)) < key(xy). This deletes exactly the edges of H′ that are the largest edge of a cycle of H′ with at most L edges. If xy is such an edge, the other edges of the cycle form a path of H′ between a and b with at most L − 1 edges, all with smaller keys. Its special walk splits at its smallest vertex m under ≺ into a special walk from a to m and the reverse of a special walk from b to m, with compatible states, no vertex smaller than m, and h₁ + h₂ crossing edges, all smaller than xy. Conversely, two such walks with compatible states join to a special walk from a to b whose crossing edges are smaller than xy. It realizes a walk of H′ between a and b with at most L − 1 edges, which contains a path, and this path with the edge ab is a cycle of H′ with at most L edges whose largest edge is ab.

**Rounds.** The total dominating set takes a constant number of broadcast CONGEST rounds with [1, Theorem F.1], and O(log* n) rounds with [1, Theorem D (ii)], with constants depending on ε. One more round gives every vertex its cell, and one more the centres of its neighbours and whether they lie in T. By [2, Theorem 3 and Lemma 7] and the remark before [2, Lemma 7], an order ≺ in which every weak (3L)-reachability set has at most d vertices, for a constant d depending on L, is computed in O(L² log n) rounds with messages of O(d² L log n) bits, so in O(d² L³ log n) rounds with messages of O(log n) bits; the order is given by a class number and the identifier, which every table entry carries. A table of a vertex for one state has at most 3dL finite entries, each with O(log n) bits. The tables are computed in 3L − 2 iterations of the recursion, in each of which every vertex broadcasts its at most two tables, in O(dL) rounds. Then every centre broadcasts its table for state C, every other vertex broadcasts the table of its centre, and both ends of a crossing edge apply the deletion rule. The total is O(d² L³ log n) rounds.

**Proof of Theorem 5.** With T from [1, Theorem F.1] and L = ⌈24/ε⌉ + 1, as in the proof of Theorem 1, |S| ≤ (12 + ε) γ_{t,f}(G). With T from [1, Theorem D (ii)], which uses the bound N on the identifiers, δ = ε/6 and L = ⌈12/ε⌉ + 1, as in the proof of Corollary 4, |S| ≤ (2 + ε) γ_t(G). The rounds are O(f(ε) log n) with f(ε) = d² L³ for d = d(3L).

## Numerical checks

The scripts build random planar graphs (Delaunay triangulations of random points, some with a fraction of the edges removed, largest component, up to 300 vertices) with random identifiers.

- [sim/total_cds.py](sim/total_cds.py) takes a greedy total dominating set T and runs the connection step for L = 3, 4, 6 and 8. It asserts that K is connected with girth larger than L, that K contains the minimum spanning tree of H, that the cost of that tree is at most 2(c − 1) ≤ |T| − 2, that S is a connected dominating set, and that |S| ≤ (2 + 4/(L − 1)) |T|. The largest ratio |S|/|T| seen is about 1.6.
- [sim/maxedge_cds.py](sim/maxedge_cds.py) does the same with a greedy dominating set D and identifiers as keys, and asserts |S| ≤ |D| + 2 |E(K)|. On these graphs |S|/|D| is about 2.

- [sim/congest_tables.py](sim/congest_tables.py) takes a greedy total dominating set, builds the multigraph H′ and the tables of the broadcast CONGEST version for an order by decreasing degree and for a random order, with L = 3, 4 and 6 and up to 160 vertices. It asserts that the deletion rule deletes exactly the edges of H′ whose ends are joined by a path of at most L − 1 edges with smaller keys, found by search, that the kept graph is connected, has no parallel edges and has girth larger than L, that S is a connected dominating set, and that |S| < (2 + 4/(L − 1)) |T|. The largest number of vertices m in one table is 29 for the degree order and 63 for the random order.

All three need `networkx`, `numpy` and `scipy` and run within a minute.

## Lean

[`lean/CdsCount.lean`](lean/CdsCount.lean), Lean 4 with Mathlib, standard axioms only ([`lean/axioms.txt`](lean/axioms.txt)). It checks the counting lemmas and the final size inequality for total dominating sets, with the graph facts as hypotheses of `size_bound`, and the arithmetic of the constants of Theorems 1, 2 and 5 and Corollaries 3 and 4.

- `two_mul_card_components_le`. For a simple graph G and a finite vertex set T in which every member of T has a neighbour in T, twice the number of components of G[T] is at most |T| (`components_surj` shows that every component is counted). It rests on `two_mul_card_image_le`: if every element of a finite set has another element with the same image under f, the image has at most half as many elements.
- `card_union_biUnion_le`. Adding to T the ends of a family of edges adds at most the number of ends outside T: |T ∪ ⋃ ends(e)| ≤ |T| + Σ |ends(e) \ T|.
- `size_bound`. For natural numbers t, c, x, L, S, m, r with L ≥ 3, S ≤ t + m + r, m + 2 ≤ 2c, 2c ≤ t, r ≤ 2x, and either x = 0 or (L − 1)(t − 1 + x) ≤ (L + 1)(t − 2), it gives S ≤ (2 + 4/(L − 1)) t. Here t = |T|, m is the cost of M, x is the number of edges of K outside a spanning tree and r is their cost; the last hypothesis, an inequality over the reals, is the edge bound for planar graphs of girth larger than L.
- `ratio_total`, `ratio_dom` and `ratio_rand` give 6 (2 + 4/(L − 1)) ≤ 12 + ε for L − 1 ≥ 24/ε, 7 (3 + 4/(L − 1)) ≤ 21 + ε for L − 1 ≥ 28/ε, and (2 + 4/(L − 1))(1 + ε/6) ≤ 2 + ε for L − 1 ≥ 12/ε and 0 < ε ≤ 1; the last is used for Corollaries 3 and 4 and the second bound of Theorem 5. `choice_L` shows that L = ⌈k/ε⌉ + 1 meets L − 1 ≥ k/ε.
- Non-vacuity. `size_bound_nonvacuous` meets all hypotheses of `size_bound` with x = 1 (t = 4, c = 2, L = 3, S = 8). `components_nonvacuous` applies the component bound to the path on two vertices. `label_bound_content` shows that the bound of `two_mul_card_image_le` fails for a single element without a partner. `ratio_total_attained` and `ratio_dom_attained` show that the bounds of `ratio_total` and `ratio_dom` are met with equality at ε = 1 with L = 25 and L = 29. `ratio_rand_instance` applies `ratio_rand` at ε = 1, L = 13, where the left side is 49/18.

[`lean/CdsConnect.lean`](lean/CdsConnect.lean) proves the connection step itself. Its first part works in any finite graph H with keys that are distinct on the edges of H, where an edge is deleted when it is the edge of largest key of a cycle of H with at most L edges, and K (`kept`) is the graph of the other edges.

- `kept_reach`: the ends of every edge e of H are joined in K by edges of key at most the key of e. This is the property of the minimum spanning tree used in the text, and the count below uses it directly. `kept_connected`: if H is connected, so is K. `kept_girth`: every cycle of K has more than L edges.
- `GirthEdgeBound H g` is Euler's edge bound: every connected spanning subgraph of H that contains a cycle and whose cycles all have at least g edges has at most g (n − 2)/(g − 2) edges, n being the number of vertices of H (stated in natural numbers as |E| (g − 2) ≤ g (n − 2), so it says nothing for g ≤ 2). By Euler's formula it holds for every planar H, and it is a hypothesis wherever it is used. `kept_edges`: under `GirthEdgeBound H (L + 1)`, a connected H and L ≥ 3, K has at most n − 1 + 2n/(L − 1) edges. `girthEdgeBound_top_three` shows that it holds for the triangle with g = 3, which has a cycle and meets the bound with equality, `girthEdgeBound_bot` and `girthEdgeBound_of_card_lt` give graphs without cycles, and `not_girthEdgeBound_top` that it fails for the complete graph on five vertices with g = 3.

The second part builds the step from a graph G, a set T, a centre map `ctr` (every vertex v lies in the cell of ctr v ∈ T, which is v itself for v ∈ T and a neighbour of v otherwise) and injective identifiers: the cluster graph H on T (`clusterGraph`), the cost of an edge as its number of ends outside T, the keys (cost, max id, min id) in lexicographic order (`key_injOn`: distinct on the edges of H), a rule `rp` that picks for every edge of H a realizing edge of smallest cost with any tie-breaking (`IsRealizing`; `realE_isRealizing` shows that such a rule exists), and the output S (`connSet`).

- `connection_total`: if G is connected, T is a total dominating set, L ≥ 3 and `GirthEdgeBound H (L + 1)` holds for the cluster graph, then S is a connected dominating set (`IsCDS`: every vertex is in S or has a neighbour in S, and any two vertices of S are joined by a walk of G inside S) and |S| < (2 + 4/(L − 1)) |T|. The count uses a spanning forest of the kept edges of cost 0 (`card_zero_edges`) and at most |T|/2 components of G[T] (`two_mul_card_components_le`) in place of the minimum spanning tree.
- `connection_dom`: under the same hypotheses without totality, for a dominating set T, S is a connected dominating set with |S| ≤ (3 + 4/(L − 1)) |T|.
- `cluster_connected`: H is connected when G is. `connSet_isCDS`: S is a connected dominating set for every dominating set T.
- Non-vacuity. `connection_total_nonvacuous` meets all hypotheses of `connection_total` on the edge between two vertices with T = both vertices and L = 3, and `realE_isRealizing` meets the hypothesis on `rp` in every instance. `not_isCDS_empty` shows that the empty set is not a connected dominating set.

[`lean/LocalGather.lean`](lean/LocalGather.lean), [`lean/CdsLocal.lean`](lean/CdsLocal.lean) and [`lean/CdsCompose.lean`](lean/CdsCompose.lean) count the rounds in the message model of Cslib, vendored unchanged in [`lean/Cslib`](lean/Cslib) with its licence and `PORTING.md`: synchronous rounds, a fixed vertex set V with injective identifiers, one algorithm fixed before the edges of the graph and messages of `bits V I` bits, enough for anything a vertex can know on the vertex set V with inputs I, so that the model contains LOCAL. In this model the algorithm may depend on V, so every vertex knows the vertex set, its size n and all identifiers, which is more than the LOCAL model of Theorems 1 and 2 provides; the Lean statements below hold in this model. Within it, the decision of every vertex in the connection step depends only on its ball (`memV_agree`).

- `local_of_ball`: every decision that depends only on the inputs and neighbour sets of the vertices within distance R is computed by one algorithm in R + 1 rounds; `gather_run` shows that the algorithm `gather` collects this ball.
- `memV_agree`: whether a vertex lies in S depends only on its ball of radius 3L + 5. Here T is given as one input bit per vertex, a vertex outside T takes as centre some neighbour in T, chosen from its own neighbourhood (`ctrL`), and the realizing edges are `realE`. `mem_connSet_iff` shows that this local test is membership in `connSet` whenever T is a dominating set.
- `cds_local_total` and `cds_local_dom`: one algorithm outputs S after 3L + 6 rounds, with the guarantees of `connection_total` and `connection_dom`.
- `run_local`: after t rounds the state of a vertex depends only on the inputs and neighbour sets within distance t. `cds_compose_total`: applying the connection step to the output T of any algorithm with r₀ rounds gives one algorithm with r₀ + 3L + 6 rounds and the guarantee of `connection_total`.
- `cds_ratio`: let P be a class of graphs on which an algorithm computes in r₀ rounds a total dominating set with |T| ≤ (1 + ε/6) γ_t(G), as [1, Theorem D (ii)] does on planar graphs, and whose cluster graphs satisfy `GirthEdgeBound (L + 1)`, as for planar graphs. For 0 < ε ≤ 1 and L ≥ 12/ε + 1, one algorithm with r₀ + 3L + 6 rounds outputs on every connected G in P a connected dominating set with |S| ≤ (2 + ε) γ_t(G), where `gammaT` is the smallest size of a total dominating set (0 if there is none, which the hypothesis on the algorithm excludes on P). This is the first bound of Corollary 4, with the algorithm of [1] and Euler's bound as hypotheses.
- Non-vacuity. `cds_local_total_nonvacuous` meets the hypotheses of `cds_local_total` on the edge between two vertices with T = both vertices and L = 3. `memV_content` shows that an end vertex of the path on three vertices is not in S when only the middle vertex is in T. `cds_ratio_nonvacuous` meets the hypotheses of `cds_ratio` for the class consisting of the edge on two vertices, with the algorithm in which every vertex outputs true (γ_t = 2 by `gammaT_top`), ε = 1 and L = 13.

## Scope

- The factors 6 and 7 come from [1]. The connection step works on every total dominating set, with |S| < (2 + 4/(L − 1)) |T|, and on every dominating set, with |S| ≤ (3 + 4/(L − 1)) |D|.
- For Theorems 1 and 2 and Corollaries 3 and 4 the rounds are counted in LOCAL, where the cycles of step 3 are collected with messages of unbounded size. Theorem 5 is stated in broadcast CONGEST with a known bound N as above; its function f comes from the bound d(3L) of [2, Theorem 3], which is not explicit.
- Corollary 4 and the second bound of Theorem 5 assume a common polynomial bound on the identifiers, as [1, Theorem D (ii)].
- The guarantee of Corollary 3 holds in expectation, as the one of [1, Theorem D (i)].
- Not formalized: that H is planar, as a minor of G, and Euler's edge bound for planar graphs of girth g, which together enter `connection_total` and `connection_dom` as the hypothesis `GirthEdgeBound`; that the cells of step 1 and the realizing edges of step 2 with the identifier tie-breaks meet the hypotheses on `ctr` and `rp` (immediate from their definitions; the algorithm in Lean breaks these ties by a fixed choice function and meets them by `ctrL_spec` and `realE_isRealizing`); the comparisons between the optima γ_{t,f}, γ_t, γ_f and γ_c, the expectation step of Corollary 3, the multigraph H′ of crossing edges, the deletion rule of Theorem 5, the special walks and their step bounds, the table recursion and its equality with step 3, the round counts of Theorem 5, the round counts in LOCAL without knowledge of the vertex set, and the results of [1] and [2].

## References

1. S. Amiri, S. Siebertz, W. Wawrzyniak. Paying for Fractional Error: Tight Constant-Round Approximation of Covering Problems with Short Broadcasts. arXiv:2611.02057.
2. S. Akhoondian Amiri, P. Ossona de Mendez, R. Rabinovich, S. Siebertz. Distributed Domination on Graph Classes of Bounded Expansion. arXiv:1702.02848.
3. D. Dubhashi, A. Mei, A. Panconesi, J. Radhakrishnan, A. Srinivasan. Fast distributed algorithms for (weakly) connected dominating sets and linear-size skeletons. Journal of Computer and System Sciences 71(4), 2005.
