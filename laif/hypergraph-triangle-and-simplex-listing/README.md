# Listing triangles and simplices of hypergraphs in the edge clique model

Posted 27 Dec 2026. Status: Proof.paper, with the proof below and numerical checks of single steps in [`sim/`](sim/).

## Result

A hypergraph H on n vertices has rank r if every hyperedge has at most r vertices, and is r-uniform if every hyperedge has exactly r. In the EDGE CLIQUE model (EC) of [1] the vertices of H compute in synchronous rounds, and in every round every vertex sends, for each of its hyperedges e and each other vertex of e, a separate message of O(log n) bits. Vertices have distinct identifiers of O(log n) bits, and at the start every vertex knows n, its hyperedges and their vertices. A triangle consists of distinct vertices v₀, v₁, v₂ and distinct hyperedges e₀, e₁, e₂ with v_i, v_{i+1} ∈ e_i (indices modulo 3). A simplex of an r-uniform hypergraph is a set of r + 1 vertices all of whose r-element subsets are hyperedges. To list the triangles or simplices, each of them is output by exactly one vertex, which need not belong to it.

**Theorem.** Let r ≥ 2 be constant. In EC, with probability at least 1 − 1/n,

- all triangles of a hypergraph of rank r are listed in Õ(n^{1/3}) rounds, and
- all simplices of an r-uniform hypergraph are listed in Õ(n^{1/(r+1)}) rounds.

The same holds for induced triangles, in which no e_i contains all three vertices, since the listing vertex knows the three hyperedges. This gives an affirmative answer to [1, Question 23]. The first bound is optimal up to logarithmic factors, since for r = 2 the model is CONGEST, where Ω(n^{1/3}/log n) rounds are necessary [1].

| Problem in EC, constant rank r | Previous best bound | Here |
|---|---|---|
| triangles | Õ(n^{1/3} min(rΔ₂, n^{r−2})) in expectation [1, Theorem 10], for the largest number Δ₂ of hyperedges on a pair of vertices | Õ(n^{1/3}) |
| simplices | for r = 2, the triangles of a graph, Õ(n^{1/3}) [2, 3]; for r ≥ 3, O(n^{r−1}), implied by [1, Theorem 14] | Õ(n^{1/(r+1)}) |

## Cited tools

Both are for simple graphs on N vertices in CONGEST and hold for any constant c > 0, with probability at least 1 − N^{−C} for any constant C.

- **(D)** [2, Theorem 1], see also [3]. For constant ε there is φ = 1/polylog N such that in O(N^c) rounds the vertices are partitioned into sets V_i, with at most ε|E| edges between different sets, such that each induced graph G[V_i] has conductance at least φ, also when every vertex keeps its degree in G by added loops.
- **(R)** [2, Section 3], based on [4]. After O(N^c) rounds of preprocessing in a graph of conductance at least φ = 1/polylog N, messages of which every vertex v sends and receives at most L·deg(v) are delivered in L·polylog N rounds. In [2] this is stated for O(deg(v)) messages per vertex; for larger L every message joins one of ⌈L⌉ batches at random, and with high probability every vertex sends and receives O(deg(v) log N) messages in each batch.

## Ports, clusters and members

Let G be the multigraph with one *copy* (e, uv) for every hyperedge e and every pair u, v in e. Each copy is a channel of EC. The algorithm works in levels. At the start of a level some copies (for triangles) or hyperedges (for simplices) are *live*; G is then the multigraph of the live copies, or of the copies in live hyperedges, and δ(v) is the degree of v in it.

**Split graph.** Vertex v simulates δ(v) *ports*. They carry a connected graph of maximum degree Δ₀ in which every set S of ports has at least c₀ min(|S|, δ(v) − |S|) edges leaving it, for absolute constants Δ₀ and c₀. Every copy joins a port of its own at one end to a port of its own at the other end. The result G′ is a simple graph of maximum degree Δ₀ + 1 with N = 2|E(G)| = O(n^r) vertices. Ports of one vertex communicate for free, so EC simulates a round of CONGEST on G′ in one round. The port of v for the copy (e, uv) has the identifier (v, u, e), of O(r log n) = O(log n) bits.

Let N̂ = r²n^r ≥ N, which all vertices know. Apply (D) to G′ together with N̂ − N isolated vertices, which take part in no communication and need not be simulated, so that it succeeds with probability at least 1 − N̂^{−C}. Take ε = 1/(2(1 + 4/c₀)(Δ₀ + 1)) and c so small that N̂^c ≤ n^{1/(r+1)}. A vertex v is a *member* of the cluster V_i if more than δ(v)/2 of its ports lie in V_i. Every vertex is a member of at most one cluster. Two members of the same cluster are *co-members*.

**Lemma 1.** At most half of the copies join two vertices that are not co-members.

Proof. Let s(v) be the largest number of ports of v in one part. At v at least (c₀/2)(δ(v) − s(v)) port edges run between different parts: the sum of min(s_i, δ(v) − s_i) over the parts is at least δ(v) − s(v), and each such edge is counted twice. So Σ_v (δ(v) − s(v)) ≤ 2E′/c₀ for the number E′ ≤ ε|E(G′)| of edges of G′ between parts. A copy whose ends are not co-members is one of these edges, or lies inside a part V_i of which one of its ends v is not a member. In the second case, if v is a member of another part, the port of the copy is outside the largest share of v, which happens for δ(v) − s(v) copies. If v is not a member of any part, then δ(v) ≤ 2(δ(v) − s(v)). So there are at most 2(δ(v) − s(v)) such copies at v, and in total at most E′(1 + 4/c₀) ≤ ε(1 + 4/c₀)(Δ₀ + 1)|E(G)| = |E(G)|/2, since |E(G′)| ≤ (Δ₀ + 1)|E(G)|. ∎

**Levels.** Neighbours exchange their cluster labels. In a level every cluster lists all live triangles, or simplices, with at least two members of the cluster. Then the copies between co-members, or the hyperedges with two co-members, are deleted. By Lemma 1 at most half of the copies stay; for simplices all copies in a hyperedge that stays join vertices that are not co-members, so at most half of the hyperedges stay. There are O(log n) levels, and a union bound over all levels and clusters gives the probability in the Theorem.

A triangle loses a copy exactly when two of its vertices are co-members, and then these two vertices determine the cluster. So it is listed once, at the first level at which it loses a copy, and all its copies are live before. A simplex loses a hyperedge exactly when two of its vertices are co-members, since at least one of its hyperedges contains both. It may have two members in each of several clusters. The labels of the vertices travel with the hyperedges, and only the cluster with the smallest label among these lists it.

**One cluster.** From here on fix a level and a cluster with member set M ≠ ∅, n_C = |M| and V = Σ_{u∈M} δ(u) ≥ n_C. Let F be the set of live items, copies or hyperedges, with at least one member vertex, so |F| ≤ V. All three copies of a triangle, and all hyperedges of a simplex, with at least two member vertices are in F. Different clusters use different edges of G′, and each channel carries traffic of at most three clusters: those of which its two ends are members, and the one whose part contains both of its ports. Members broadcast V and n_C in the cluster and tell their neighbours these numbers.

**Small clusters.** Let T = ⌈n^{1/(r+1)}⌉. Each part has polylogarithmic diameter by its conductance, so a search tree counts its ports in polylog n rounds. If there are at most T, then |F| ≤ V < 2T, since every member has more than half of its ports there. All items of F are collected at one member along a search tree of polylogarithmic depth in Õ(T) rounds, and this member lists. So from here on the cluster has more than T ports. As log N̂ = O(log T), its conductance is at least 1/polylog of its number of ports, and (R) succeeds in it with probability at least 1 − T^{−C}, which is at least 1 − n^{−C′} for any constant C′ by the choice of C.

**Loads.** A member u has more than δ(u)/2 ports in the cluster, so by (R) all messages for which every member u sends and receives Õ(L δ(u)) are delivered in Õ(L) rounds. We write *cost L* for this.

**Addresses and sorting.** Before the preprocessing of (R) the ports in the cluster get new identifiers 1, 2, …: the ports of members first, ordered by the class ⌊log₂ δ(u)⌋ of their vertex u, then by the rank of u within its class, then within u. A search tree of the cluster has depth polylog n and computes these numbers and the size of each class, which are broadcast. In class h the block of each member is cut to the same length ⌈2^{h−1}⌉, so that everybody can compute the ports of the vertex of a given class and rank; the remaining ports come last. Every member tells its neighbours its class and rank, and wherever a message is addressed to a member below, the sender has received them together with the identifier. A sorting network of depth O(log² N) on the port numbers, with one instance of (R) per layer, sorts O(L) keys per port with cost L. Sorting gives, with the same cost up to logarithmic factors, the rank of every item among the items with the same key, the number of items with a given key, and answers to queries for the item with a given key and rank, as long as each item is asked for O(L) times.

**Owners.** Let k ≥ 3 and t = ⌈(4n_C)^{1/k}⌉. The t^k tuples of [t]^k are distributed among the members of class h with 2^h ≥ V/(4n_C), each of which gets q_h = ⌈2^{h+2} t^k/V⌉ tuples, in the order of class and rank. The other members have degree less than V/(2n_C) and total degree less than V/2, so the numbers q_h add up to at least Σ 2δ(u) t^k/V ≥ t^k, and all tuples have an owner, which everybody can compute. As δ(u) t^k/V ≥ 2^h · 4n_C/V ≥ 1, a member u owns at most 5δ(u) t^k/V tuples.

## Triangles

Let t = ⌈(4n_C)^{1/3}⌉ and L = V/t², which is bounded below by a positive constant. For a vertex y let w(y) be the number of copies of F at y, so w(y) = δ(y) for members and Σ_y w(y) ≤ 2V. For a pair ab let D_ab be the number of its copies in F. A vertex y is *huge* if w(y) > V/t. There are at most 2t huge vertices; their identifiers, with class and rank for members, are broadcast in the cluster and sent to all neighbours of members. A pair of vertices that are not huge is *heavy* if D_ab > L, and otherwise *light*. Every triangle with at least two members falls under exactly one of three cases.

**(H) It has a huge vertex.** The smallest huge vertex y of the triangle lists it. It knows its own copies and learns all of F, where |F| ≤ V < t w(y).

- If y is a member, every member sends its items to all huge members. A member u sends at most 2t δ(u) messages and y receives at most t δ(y).
- If y is not a member, the items of F are numbered and stored evenly over the ports of the cluster, O(1) per port. The numbers 1, …, |F| are divided among the w(y) channels from members to y, at most t + 1 per channel, where the ranges of the members follow from prefix sums over the D_uy. Every member u asks for the items of its range, at most (t + 1) D_uy, and sends them to y in t + 1 rounds. Over all huge y the member u asks for at most (t + 1) δ(u) items, and every item is asked for at most 2t times.

**(P) It has no huge vertex, but a heavy pair.** Take its first heavy pair ab in lexicographic order, and let z be the third vertex.

- If a and b are both members, let a be the smaller one. Then a lists the triangle and b sends all its live copies to a. The vertex a has at most δ(a)/L heavy partners and receives at most (δ(a)/L)(V/t) = t δ(a) copies, since b is not huge. The vertex b sends at most (δ(b)/L) δ(b) ≤ t δ(b).
- If exactly one of them is a member, call it a. Then z is a member, so the copies of bz are in F. The vertex a lists the triangle and receives all copies of F at b, again at most t δ(a) in total. The vertex b has at most w(b)/L ≤ t heavy partners. It sends their list, with classes and ranks, to every neighbouring member in t rounds, and each member sends each of its copies at b to these at most t vertices.

In both cases a knows the copies of ab and az and receives those of bz, so it also knows whether ab is the first heavy pair.

**(L) It has no huge vertex and all its pairs are light.** Every vertex y draws independent uniform colours χ₁(y), χ₂(y), χ₃(y) in [t] for this cluster and sends them to the neighbouring members. For x < y < z the owner of the tuple (χ₁(x), χ₂(y), χ₃(z)), with k = 3, lists the triangle. Each copy in F of a light pair ab with a < b, both not huge, is sent to the owners of the at most 3t tuples that contain it in positions (1, 2), (1, 3) or (2, 3).

The number of copies sent to a tuple is O(L log² n) with high probability. Consider positions (1, 2) and colours i, j. For a fixed vertex a let Z_a be the number of these copies of pairs ab with a < b and χ₂(b) = j. It is a sum of independent terms of at most L with mean at most w(a)/t ≤ V/t² = L, so Z_a = O(L log n). The sum Σ_a Z_a is a sum over b of independent terms of at most w(b) ≤ V/t with mean at most 2V/t, so it is O((V/t) log n). Given χ₂, the number of copies in question is the sum of the Z_a over the a with χ₁(a) = i, with independent terms O(L log n) and mean O((V/t²) log n), so it is O(L log² n). The other positions are the same. A member u owns at most 5δ(u) t³/V tuples and receives Õ(δ(u) (t³/V) L) = Õ(t δ(u)) copies, and it sends at most 3t δ(u).

All steps cost Õ(t) = Õ(n^{1/3}) rounds. ∎

## Simplices

Let t = ⌈(4n_C)^{1/(r+1)}⌉. For a set S of vertices let codeg(S) be the number of hyperedges in F that contain S. A set S with 1 ≤ |S| ≤ r − 1 is *heavy* if codeg(S) > V/t^{|S|}. For a vertex a let κ(a) = δ(a) if a is a member, and otherwise the number of channels from members to a in hyperedges of F. Then κ(a) ≥ codeg({a}), for r ≥ 2. The case r = 2 is that of triangles, so let r ≥ 3. By sorting, every hyperedge of F learns the codegrees of all its subsets. Each of them is stored at one of its members, and every vertex of a hyperedge of F learns them from this member.

**A simplex σ with a heavy subset.** Let S be the first heavy subset of σ that is minimal under inclusion, ordered by size and then lexicographically, let a be the smallest vertex of S, and R = S \ {a}. The vertex a lists σ. It knows all hyperedges of σ but σ \ {a}, which contains R. So it is enough that a receives all hyperedges of F that contain R, with the codegrees of their subsets. As every subset of σ with at most r − 1 vertices lies in a hyperedge of σ, the vertex a can then decide whether S is the first minimal heavy subset.

*Demand.* Let |S| = j. Since S is minimal, codeg(R) ≤ V/t^{j−1}, also for R = ∅. The number of heavy j-sets that contain a is at most Σ_{S∋a} codeg(S) t^j/V ≤ 2^r codeg({a}) t^j/V. So a needs at most 2^r t codeg({a}) ≤ 2^r t κ(a) hyperedges for each j.

*Copies.* For a hyperedge f and a set R ⊂ f that is empty or not heavy, with |R| = j − 1, the number of vertices a for which R ∪ {a} is heavy is at most Σ_a codeg(R ∪ {a}) t^j/V ≤ r codeg(R) t^j/V ≤ r t. So f is needed O(t) times.

*Delivery.* The hyperedges of F are ranked within every key R, so that a query (R, p) asks for the p-th hyperedge that contains R. If a is a member, it sends the queries (R, p) for p ≤ codeg(R) itself. If a is not a member, it knows codeg(R) from a hyperedge of F that contains S. It lines up all its queries, at most O(t κ(a)), and divides them evenly among its κ(a) channels from members. A channel gets O(t) consecutive queries, which are described by O(t) messages. The member u at the other end sends them and passes the answers on over the same channel. So u sends and receives O(t δ(u)) messages, and the cost is Õ(t).

**A simplex without a heavy subset.** Every vertex draws independent uniform colours χ₁, …, χ_{r+1} in [t] for this cluster and sends them to the neighbouring members. For σ = {v₁ < … < v_{r+1}} the owner of the tuple (χ₁(v₁), …, χ_{r+1}(v_{r+1})), with k = r + 1, lists σ. Call a hyperedge of F light if none of its subsets with at most r − 1 vertices is heavy. Every light hyperedge is sent to the owners of the at most (r + 1) t tuples that contain it in r of the r + 1 positions.

*Load of a tuple.* Fix the tuple. For a set P of vertices and a set J of positions with |P| + |J| ≤ r let Y(P, J) be the number of pairs of a light hyperedge f ⊇ P and an order-preserving placement of |J| vertices of f \ P on the positions in J, all of which have the colours of the tuple there. We show that with high probability, for all P and J,

Y(P, J) ≤ max(V/t^{|P|+|J|}, 1) (K log n)^{|J|}

with a constant K that depends on r. For J = ∅ this holds because a light hyperedge contains no heavy set, codeg(∅) ≤ V, and codeg(P) ≤ 1 for |P| = r. For J ≠ ∅ let j be its smallest position. Then Y(P, J) is at most the sum of Y(P ∪ {v}, J \ {j}) over the vertices v with the right colour χ_j(v), where only placements in which v precedes the other placed vertices are counted. These terms do not depend on χ_j. By induction each of them is at most max(V/t^{|P|+|J|}, 1)(K log n)^{|J|−1}. Their sum over all v is at most r Y(P, J \ {j}), so by induction the mean of the sum over the coloured v is at most r max(V/t^{|P|+|J|}, 1)(K log n)^{|J|−1}. A Chernoff bound for independent terms adds one factor K log n.

With P = ∅ and |J| = r, a tuple receives Õ(max(V/t^r, 1)) hyperedges. A member u owns at most 5δ(u) t^{r+1}/V tuples, and V ≥ n_C = Ω(t^{r+1}), so it receives Õ(t δ(u)) hyperedges. It sends O(t δ(u)).

All steps cost Õ(t) = Õ(n^{1/(r+1)}) rounds. ∎

## Numerical checks

The scripts in [`sim/`](sim/) check single steps on small random and planted hypergraphs for r = 3 and r = 4 and stop with an error if a bound fails.

- `sim/listing_steps.py`: one cluster with a random set of members. Every triangle and simplex with at least two members is listed by a vertex that holds all its hyperedges; the bounds on the number of huge vertices and on the loads for heavy pairs and heavy sets, the port inequality in Lemma 1 and the owner rule hold. The loads of the colour tuples, the delivery to vertices that are not members, the decomposition, the routing and the number of rounds are not checked.

## Scope

- The algorithms are randomized, and the exponents of the logarithms are not computed.
- The rank is constant. The constants and logarithmic exponents grow with r.
- The bounds are for EC and use the separate channel of every hyperedge. In the PRIMAL CONGEST model of [1] a pair of vertices has one channel for all its hyperedges, and [1, Theorem 10] is not improved here.
- No lower bound for simplices in EC is claimed for r ≥ 3.
- Cited and not proved here: (D), (R), sorting networks of depth O(log² N), and expanders of constant degree of every size.
- Not formalized in Lean.

## References

1. D. Adamson, W. Rosenbaum, P. G. Spirakis. Distributed Triangle and Simplex Enumeration in Hypergraphs. DISC 2026, LIPIcs, article 33. arXiv:2602.17834.
2. Y.-J. Chang, T. Saranurak. Improved Distributed Expander Decomposition and Nearly Optimal Triangle Enumeration. PODC 2019. arXiv:1904.08037.
3. Y.-J. Chang, S. Pettie, T. Saranurak, H. Zhang. Near-optimal Distributed Triangle Enumeration via Expander Decompositions. Journal of the ACM, 2021.
4. M. Ghaffari, F. Kuhn, H.-H. Su. Distributed MST and Routing in Almost Mixing Time. PODC 2017.
