# Approximate eccentricities of weighted planar networks

Posted 8 Dec 2026. Status: Proof.paper, with the proof below and the checks in [`sim/`](sim/); the value bounds of Lemmas C and F, the count of Lemma 3, the error budgets of Lemmas E and 5 and the height of the decomposition in Lean, in abstract form, see [Lean](#lean).

## Result

**Weighted Eccentricity Theorem.** Let G be a connected undirected planar network in the CONGEST model, with n vertices, hop diameter D, a known embedding and integer edge lengths in [1, W], W ≤ n^{O(1)}. For every ε ∈ (0, 1] with 1/ε ≤ n^{O(1)} there is an algorithm that, in Õ(D/ε⁵) rounds and deterministically, lets every vertex u learn a value Ẽ(u) with

    ecc(u) ≤ Ẽ(u) ≤ (1 + ε)·ecc(u).

So the diameter and the radius are found within a factor 1 + ε in the same bound, by one more convergecast. Õ hides factors polylogarithmic in n.

The recursive decomposition of [1, Section 6] on a spanning tree of unbounded depth is stated there in Õ(D²) rounds, with a remark [1, Appendix B.2] that computing the shortcuts for all faces of the bags of one level together gives Õ(D). Lemma G below proves that remark with the separator algorithm of [6] for many vertex-disjoint subgraphs at once.

| Problem | Previous best bound | Here |
|---|---|---|
| (1 + ε)-approximate diameter, weighted planar, CONGEST | Õ(D³) + poly(log(nW)/ε)·D² [1, Theorem 1.5], for the diameter | Õ(D/ε⁵), and every eccentricity |

**Where the improvement comes from.** The algorithm of [1] computes exact distance labels of Õ(D) words, in Õ(D³) rounds, to obtain an exact shortest path tree and exact distances on both sides of each separator, and its shortcuts carry these labels. Here every distance is approximate, from the (1 + δ)-approximate shortest paths of [2] in Õ(D/δ²) rounds. Two facts make approximate values enough.
- The separators are paths of an approximate shortest path tree T, so their total length is O(Δ log² n), where Δ is the eccentricity of the root. Portals spaced ρ apart along them are Õ(1/ε) many. No shortest path property of the separators is used, only this length bound and the fact that the values of a vertex change by at most the length walked along the separator.
- The rounded patterns of Lemma 4 of the unweighted note [`APPROX_DIAMETER.md`](../exact-shortest-paths-and-flows-on-planar-graphs/notes/APPROX_DIAMETER.md), which gives Õ(D + 1/ε⁴) rounds without lengths, are counted for exact values, but they are collected as nets in the maximum norm. Two vertices with the same exact rounded pattern have approximate patterns within a constant number of levels, so a net with a larger radius has at most as many centres as there are exact patterns.

## 1. Tools

Each tool runs in all bags of one depth of the decomposition at once, by the graph Ĝ of [1, Lemma 6.1]: it is planar, has hop diameter O(D), maps the bags of one depth to node-disjoint subgraphs, and is simulated on G with a factor 2.

- **(T1) Approximate shortest paths** [2], in the form of [3, Theorem 5 and Corollary 6]. For node-disjoint connected subgraphs of a planar network and at most ℓ source sets in each, a deterministic algorithm computes, in Õ(ℓ·δ⁻²·D) rounds, for each source set a forest inside its subgraph in which every vertex learns a value between its distance from the set and 1 + δ times it. The ℓ executions of [3, Corollary 6] are combined by minor aggregations, which reduce to part-wise aggregations, so the bound and determinism carry over through (T2). A source y with an offset a is modelled by a pendant vertex at y with an edge of length a, simulated by y. This keeps the network planar and raises the hop diameter by one.
- **(T2) Aggregation and tree operations** [6, Lemmas 6 to 8], from [4] and deterministic shortcut constructions. For disjoint connected parts, one aggregation (sum, minimum or maximum) per part takes Õ(D) rounds deterministically. On a forest with known roots, ancestor and subtree sums for an associative operation also take Õ(D) rounds. So k words are broadcast in every part in Õ(kD) rounds.
- **(T3) Decomposition** [1, Definition 4.1, Section 6 and Appendix B.2], computed deterministically on a given spanning tree T in Õ(D) rounds by Lemma G. It is a tree of bags of height O(log n), with root bag V, such that:
  - G[X] is connected, and the child bags of a non-leaf X cover G[X] (every edge of G[X] lies in some G[Y] for a child Y);
  - the separator S_X, the set of vertices of X in more than one child, is the disjoint union of O(log n) paths of T;
  - T[X] has O(log n) components;
  - every edge lies in at most two bags of one depth;
  - a leaf has O(ε⁻¹ log² n) vertices that lie on no separator of its ancestors;
  - every vertex knows the bags that hold it.

**Lemma G (decomposition in Õ(D)).** The decomposition (T3) on a given spanning tree T, of any depth, takes Õ(D) rounds deterministically.

*Proof.* [1, Section 4.2, Section 6 and Appendix B.2] builds the bags level by level, O(log n) levels. In a bag X, the vertices on the separator paths σ_A of ancestor bags A have weight 0 and the others weight 1, as in [1, Appendix B.2], and the forest T[X], which has O(log n) components, is completed to a spanning tree T′_X of G[X] by O(log n) edges of G[X]. The separator of X is a path σ_X of T′_X that, with one more edge e_X (possibly not in G, drawn in a face of G[X]), closes a fundamental cycle whose interior and exterior each carry at most a constant fraction of the weight. Without its edges outside T, σ_X is the union of O(log n) paths of T. Every child bag lies in the closed interior or the closed exterior of the cycle, and the vertices of σ_X have weight 0 in it, so a child carries at most 3/4 of the weight of X, and a bag with at most twelve vertices of weight 1 is a leaf. Then the child bags are formed from the components inside and outside the cycle and from a connectivity computation on an auxiliary graph in which some separator vertices are split. In [1] the separator algorithm of [5] and the connectivity algorithm run as black boxes in each bag, which costs Õ(D²); [1] remarks that a direct implementation gives Õ(D).

For one level, take the planar graph Ĝ of [1, Lemma 6.1]: a vertex in several bags of the level gets one copy per bag, joined to it by an edge. The bags then become vertex-disjoint connected subgraphs of Ĝ, the hop diameter of Ĝ is O(D), a round on Ĝ takes two rounds on G, and every vertex knows the rotation system of its copies. All steps of the level run on Ĝ:
- *Separators.* Let the parts be the bags of the level that are not leaves, so each has more than twelve vertices of weight 1 and the weights are 1/12-proper. Every other vertex of Ĝ joins a part as a vertex of weight 0, through a forest of shortest hop paths to the parts, with its forest edges added to the spanning tree of that part; such a vertex hangs off the bag at one bag vertex. [6, Theorem 3], applied to Ĝ and this partition with the spanning trees T′_X plus the hanging forests, runs Algorithm 1 of [6] in all parts at once, deterministically in Õ(D) rounds. For each part it finds a path of its spanning tree and one more edge that together form a fundamental cycle whose interior and exterior each carry at most 3/4 of the weight [6, Theorem 2 and Lemma 5]. Restricted to the bag, the path is a path σ_X of T′_X, since the hanging vertices meet the bag at one vertex each. If an end of the path is a hanging vertex, the closing curve is redrawn inside the face of G[X] that contains it; G[X] is connected, so this face is a disc and the split of the vertices of X into inside and outside does not change. The weights moved are 0, so the balance holds for X.
- *Other steps.* Completing T[X] to T′_X, finding the components inside and outside the cycle, and the connectivity on the auxiliary graph (where each split pair of copies keeps an edge that only carries messages) are each O(log n) Borůvka phases of part-wise aggregations over vertex-disjoint connected parts of Ĝ, or of Ĝ with split copies, which stays planar with hop diameter O(D). Each phase takes Õ(D) rounds by low-congestion shortcuts on planar graphs [4], [6, Lemma 7].

So each level takes Õ(D) rounds, and O(log n) levels take Õ(D). ∎

## 2. Setup

Fix a vertex r. By (T1) with accuracy 1, T is a spanning tree with root r in which the tree path from r to v has length ℓ(v) ≤ 2·d(r, v). Every vertex learns ℓ(v) by ancestor sums. Let Δ_r = ecc(r) and Δ̃ = max ℓ, found by one convergecast. Then Δ_r ≤ Δ̃ ≤ 2Δ_r, and

    ecc(u) ≥ diam/2 ≥ Δ_r/2 ≥ Δ̃/4   for every u.

Build the decomposition (T3) on T, of height H − 1 with H = O(log n).

**Chains.** The *chain* of v starts at the root and goes from X to the child that holds v, as long as v ∉ S_X and X is no leaf. X° is the set of vertices with X on their chain. For a bag X let Q_X be the union of S_A over the bags A on the path from the root to X, with A = X included. A vertex of X off S_X lies in exactly one child, by the definition of S_X, and every edge of G[X] at it lies in that child, since the children cover G[X]. So by induction X° = X ∖ Q_A for the parent A, and:

**Fact 0.** Let X be a non-leaf bag, u ∈ X° ∖ S_X, and π a path in G from u whose vertices before its last one avoid Q_X. Then π lies in G[Y] for the child Y that holds u.

The proof is the one of Fact 0 in [`DIAMETER.md`](../exact-shortest-paths-and-flows-on-planar-graphs/notes/DIAMETER.md).

**The tree P_X.** Every path of S_A lies in the union of the tree paths from r to its two ends. Let E_X be the set of ends of the paths of S_A for A from the root to X, so |E_X| ≤ κ = O(log² n). Let P_X be the union of the tree paths from r to the vertices of E_X. It is a subtree of T that contains r and Q_X, and its length is w(P_X) ≤ κΔ̃.

**Lemma A (P_X near X).** Let X have depth d and parent A, and let v ∈ X.
- (a) v ∈ P_X if and only if v lies on the tree path from r to an end of some bag of depth at most d.
- (b) For an end e ∈ E_X ∖ E_A, the tree path from e up to its first vertex on P_A lies in X, and so does that vertex.

*Proof.* (a) One direction is clear. Let v lie on the tree path from r to an end e of a bag B of depth at most d. If B lies on the path from the root to X, then v ∈ P_X. Otherwise e ∉ X°, since the vertices of X° lie in no other bag of depth up to d. If v ∉ X°, then v ∈ Q_A ⊆ P_X. If v ∈ X°, then the tree path from e to v enters X° from outside, so by Fact 0, read backwards along the chain of v, it meets Q_A at some vertex q before v. Then v is an ancestor of q in T, and P_X contains the tree path from r to every vertex of Q_X. So v ∈ P_X.
(b) The end e lies in X. If e ∉ X°, then e ∈ Q_A ⊆ P_A. Otherwise the tree path up from e stays in X° until its first vertex on Q_A, by Fact 0, and that vertex lies in X. ∎

**Walk and corners.** Since P_X is a tree, its complement in the plane is one open region, bounded by a closed walk around P_X of length L_X = 2w(P_X) ≤ 2κΔ̃. The walk passes one corner per step. A corner (an *occurrence* o, at the vertex x(o)) is the angle at a vertex x of P_X between two edges of P_X that are consecutive around x, or the full angle at a vertex of degree 1. An edge of G outside P_X at x lies in exactly one corner of x. walk(o, o′) is the distance along the closed walk, in either direction.

**Portals.** Let ρ > 0 be as in Section 6. The portal vertices Π_X are those of Π_A for the parent A (none at the root), together with:
- (i) r, and every x ∈ P_X with ⌊ℓ(x)/ρ⌋ > ⌊ℓ(p)/ρ⌋ for its parent p in T;
- (ii) every vertex of P_X whose degree in P_X is not 2;
- (iii) for every bag A on the path from the root to X, X included, every vertex of P_X ∩ A whose parent in T lies outside A;
- (iv) for a leaf X, all vertices of X°.

So Π_A ⊆ Π_X for the parent A. Every tree path from r has at most Δ̃/ρ + 1 vertices of type (i), P_X is the union of κ such paths, and P_X ⊇ P_A, so |Π_X ∖ X°| ≤ κ(Δ̃/ρ + 3) + O(Hκ + H log n). The *portal occurrences* are the corners of portal vertices on P_X. Their number is m_X ≤ 2|Π_X| + 2κ, since the degrees in P_X sum to less than twice its number of vertices plus twice its leaves.

**Lemma B (portal above).** Let o be a corner at x ∈ P_X ∩ X. Walking from o along the walk towards r, on the side of o, reaches a portal occurrence p(o) at a vertex p(x) ∈ X ∩ Π_X after length ℓ(x) − ℓ(p(x)) < ρ, through vertices of degree 2 only.

*Proof.* If x is a portal, p(o) = o. Otherwise let y be the first portal on the tree path up from x, which exists since r is one. The vertices strictly between have degree 2 in P_X, by (ii), so the walk from o on its side follows this path to a corner of y. The path stays in X: it can leave X only after a vertex whose parent lies outside X, which is a portal by (iii). Let z be the first vertex on the path up from x that is r or whose parent has a smaller value ⌊ℓ/ρ⌋. It is a portal by (i), and ⌊ℓ(z)/ρ⌋ = ⌊ℓ(x)/ρ⌋, so ℓ(x) − ℓ(z) < ρ. Since y lies between x and z, the claim follows. ∎

**Lemma D (description).** In Õ(D·(κ + |Π_X|)) rounds, every vertex of X learns the *skeleton* of P_X (r and the vertices of degree other than 2, their tree structure, their values ℓ and the cyclic order of their edges in P_X) and every portal vertex on P_X with its value ℓ and the skeleton edge it lies on. From this it computes walk(o, o′) for all portal occurrences o, o′. Every x ∈ P_X ∩ X learns p(x), and the corner of each of its edges.

*Proof.* The description of P_A is known in A ⊇ X from the parent. Membership in P_X is decided in X by subtree sums over T, once per depth, by Lemma A(a). The new part of P_X lies in X by Lemma A(b), so its skeleton vertices, its portals and the vertices where it meets P_A are found by subtree sums and ancestor sums on the forest T[X], by (T2). The new items, O(κ + |Π_X|) words, are broadcast in X. The position of a corner on the walk is the sum of the lengths of the parts of P_X passed before it, which the skeleton and the values ℓ determine. p(x) is the nearest portal ancestor, an ancestor sum on T[X] by Lemma B. A vertex x ∈ P_X knows its parent and which of its children lie on P_X, so it knows its corners. ∎

## 3. Values on one bag

Let X be a non-leaf bag and I_X = X ∖ P_X. Then I_X ⊆ X° ∖ S_X. As in Section 3 of the unweighted note, W′_X has the vertices of I_X, the edges of G between them, and for every edge from y ∈ I_X to x ∈ P_X an arc from y to the occurrence of its corner, so occurrences are sinks. The graph W″_X adds a cycle with one node ō per occurrence of the walk, in walk order, with edges in both directions between consecutive nodes of the length of the edge of P_X passed, and an arc from o to ō of length 0. Let f_v(o) be the distance from v to o in W′_X and

    τ_v(o) = min_{o′} f_v(o′) + walk(o′, o) = dist from v to ō in W″_X.

W″_X is a directed plane graph in a closed disc with the cycle as its boundary. Every edge maps to an edge of G, so:
- **(F1)** τ_v(o) ≥ d(v, x(o));
- **(F2)** |τ_v(o) − τ_v(o′)| ≤ walk(o, o′);
- **(F3)** min_o τ_v(o) ≤ d(v, r): a shortest path from v to r up to its first vertex on P_X is a path of W′_X, by Fact 0, since its earlier vertices avoid P_X ⊇ Q_X. So all values of τ_v are at most τ_max = Δ_r + L_X/2 ≤ 2κΔ̃.

**Lemma 1 (formula).** Let u, v ∈ X° ∖ P_X lie in different children of X. Then

    d(u, v) = min { d(u, x(o)) + τ_v(o) : o a corner with x(o) ∈ X }.

*Proof.* Each term is at least d(u, v) by (F1). A shortest path π from u to v meets S_X ⊆ P_X, and so P_X, since otherwise it lies in the child of u by Fact 0. Let b be its last vertex on P_X. The part from b to v has no vertex on P_X before b, so by Fact 0 it lies in G[X], and its vertices other than b lie in I_X. It is a path in W′_X from v to the occurrence o of the corner that holds its last edge. Since b ∈ X, the term at o is at most d(u, b) + d(b, v). ∎

**Lemma 2 (single crossing) and Lemma 3 (count)** are Lemmas 2 to 4 of [`APPROX_DIAMETER.md`](../exact-shortest-paths-and-flows-on-planar-graphs/notes/APPROX_DIAMETER.md), whose proofs do not use unit lengths: for u, v ∈ I_X the sequence of τ_u − τ_v over the portal occurrences ô₁, …, ô_m, in walk order from a fixed first one, minus its value at ô₁, changes sign at most once. Let g_v(i) = τ_v(ô_i) − τ_v(ô₁), so |g_v(i)| ≤ L_X/2 by (F2), and let r_v(i) = ⌊g_v(i)/ρ⌋, with Y ≤ L_X/ρ + 2 values. Then the vectors r_v, v ∈ I_X, take at most 1 + N + N(N − 1)/2 values, with N = mY.

**Lemma C (computed values).** In Õ(m_X·δ⁻²·D) rounds every v ∈ I_X learns values τ̂_v(i) with

    τ_v(ô_i) ≤ τ̂_v(i) ≤ τ_v(ô_i) + η,   η = 2ρ + δ(τ_max + ρ).

*Proof.* For each portal occurrence ô_j run (T1) in every component of G[I_X], with one source per edge from y ∈ I_X to x ∈ P_X whose corner o has p(o) = ô_j, at y, with offset w(y, x) + walk(o, ô_j). By Lemma D, x knows p(o) and the length ℓ(x) − ℓ(p(x)) = walk(o, p(o)) and tells y. This gives ĝ_v(j) between min{f_v(o) + walk(o, ô_j) : p(o) = ô_j} and 1 + δ times it. Let τ̂_v(i) = min_j ĝ_v(j) + walk(ô_j, ô_i). Each term is at least f_v(o) + walk(o, ô_i) ≥ τ_v(ô_i). Conversely let o attain τ_v(ô_i) and ô_j = p(o). Then walk(o, ô_j) < ρ by Lemma B, and τ̂_v(i) ≤ (1 + δ)(f_v(o) + walk(o, ô_j)) + walk(ô_j, ô_i) ≤ τ_v(ô_i) + 2ρ + δ(τ_max + ρ). ∎

## 4. Distances to portals

**Lemma E (invariant).** For every bag X, every v ∈ X knows, for every c ∈ Π_X, a value e_v(c) with

    d(v, c) ≤ e_v(c) ≤ d(v, c) + depth(X)·(2ρ + η + 4δΔ̃) + 4δΔ̃.

*Algorithm.* At the root, run (T1) from every portal, |Π_root| runs on G. Let X have parent A, and v ∈ X ⊆ A. For c ∈ Π_A keep e_v(c) from A. For a new portal c ∈ Π_X ∖ Π_A, which lies in X by Lemma A(b), run (T1) from c inside G[X], giving b_v(c), and let c broadcast its row (e_c(c″))_{c″ ∈ Π_A} in X. Then

    e_v(c) = min( b_v(c), min_{c″} h_v(c″) + e_c(c″) ),

where for v ∈ I_A the value h_v(c″) is the least τ̂^A_v over the portal occurrences of A at c″, and for v ∈ P_A it is ℓ(v) − ℓ(p(v)) at c″ = p(v), with p for the bag A (v ∈ A, so p(v) ∈ Π_A by Lemma B).

*Proof.* Every value is the length of a walk or a sum of upper bounds on distances, by (F1), so it is at least d(v, c). Let π be a shortest path from v to c.
- If π avoids P_A, then v ∈ X ∖ Q_A = X°, and π lies in G[X] by Fact 0 for A. So b_v(c) ≤ (1 + δ)d(v, c) ≤ d(v, c) + 4δΔ̃, since d(v, c) ≤ d(v, r) + d(r, c) ≤ 2Δ_r ≤ 2Δ̃. The same bound gives the root.
- If v ∈ P_A, then e_c(p(v)) ≤ d(c, v) + ρ + err_A by the invariant for A, and h_v(p(v)) < ρ.
- Otherwise v ∈ I_A, and let p be the first vertex of π on P_A. The part of π before p avoids P_A ⊇ Q_A, so by Fact 0 it is a path of W′_A to the occurrence o of its last corner, and f^A_v(o) ≤ d(v, p). By Lemma B and (F2), τ^A_v(p(o)) < d(v, p) + ρ, and by Lemma C the computed value is less than d(v, p) + ρ + η. With c″ = x(p(o)) we have d(c″, p) < ρ, so e_c(c″) < d(c, p) + ρ + err_A.

In case (i) the value is at most d(v, c) + 4δΔ̃ ≤ d(v, c) + err_A, and in the other cases the sum is at most d(v, c) + 2ρ + η + err_A. ∎

## 5. Eccentricities

**Nets.** Let X be a non-leaf bag. Every v ∈ I_X forms r̂_v(i) = ⌊(τ̂_v(i) − τ̂_v(1))/ρ⌋. By Lemma C, |r̂_v(i) − r_v(i)| ≤ k₀ = ⌈2η/ρ⌉ + 1. Choose centres greedily: as long as some vertex is not covered, the one with the least identifier becomes a centre, broadcasts r̂ in X, and covers every v with max_i |r̂_v(i) − r̂_centre(i)| ≤ 2k₀. Each vertex is assigned to the first centre that covers it.

**Lemma F (number of centres).** There are at most 1 + N + N(N − 1)/2 centres.

*Proof.* Two centres are more than 2k₀ apart in the maximum norm. Two vertices with equal r have r̂ within 2k₀. So the centres have distinct vectors r, and Lemma 3 bounds their number. ∎

**Tokens.** For each centre C with vector R_C, compute by aggregations over X (on the image of X in Ĝ, since I_X need not be connected) the largest offset τ̂_v(1) among the vertices assigned to C, the child of a vertex that attains it, and the largest offset among assigned vertices in another child. All of it, with the vectors R_C, is broadcast in X.

For u and a bag X on its chain, let E_X(u) be the maximum of:
- (a) e_u(c) for c ∈ Π_X;
- (b) if X is no leaf and u ∈ P_X: max_{v ∈ X°} e_v(p(u)), one aggregation per portal;
- (c) if X is no leaf and u ∈ I_X: for each centre C, val(u, C) = min_i e_u(x(ô_i)) + w + ρ·R_C(i), where w is the largest offset of the token in a child other than that of u; a centre with no assigned vertex outside the child of u is skipped.

Let E′(u) = max over the chain, and Ẽ(u) = E′(u) + η + (2k₀ + 1)ρ. All of this is local.

**Lemma 5.** With err the bound of Lemma E at depth H,

    ecc(u) − η − (2k₀ + 1)ρ ≤ E′(u) ≤ ecc(u) + (2k₀ + 2)ρ + η + err.

*Upper bound.* (a) gives at most d(u, c) + err. (b): the maximum is e_v(p(u)) ≤ d(v, u) + ρ + err. (c): let v′ attain w, so v′ lies in another child than u, w = τ̂_{v′}(1) and R_C ≤ r̂_{v′} + 2k₀. So w + ρR_C(i) ≤ τ̂_{v′}(i) + 2k₀ρ ≤ τ_{v′}(ô_i) + η + 2k₀ρ. A shortest path from u to v′ meets P_X, as in Lemma 1. Let b be its last vertex on P_X and o_b the corner of its last edge. Then τ_{v′}(o_b) ≤ d(v′, b), and the portal occurrence p(o_b) gives τ_{v′}(p(o_b)) < d(v′, b) + ρ and e_u(p(b)) ≤ d(u, b) + ρ + err. So val(u, C) ≤ d(u, v′) + (2k₀ + 2)ρ + η + err.

*Lower bound.* Let v be any vertex and X the last bag on both chains. Then u, v ∈ X°.
- If X is a leaf, then v ∈ Π_X by (iv), and (a) gives e_u(v) ≥ d(u, v).
- If u ∈ P_X, then (b) gives e_v(p(u)) ≥ d(v, p(u)) ≥ d(u, v) − ρ.
- If v ∈ P_X, then (a) with c = p(v) gives the same.
- Otherwise u, v ∈ I_X lie in different children. Let C be the centre of v. Then R_C ≥ r̂_v − 2k₀, so ρR_C(i) ≥ τ̂_v(i) − τ̂_v(1) − (2k₀ + 1)ρ. The token offset in a child other than that of u is at least τ̂_v(1). So for every i the term is at least e_u(x(ô_i)) + τ_v(ô_i) − (2k₀ + 1)ρ ≥ d(u, v) − (2k₀ + 1)ρ, by (F1) and the triangle inequality. ∎

## 6. Parameters and rounds

Here H and κ stand for the a-priori bounds O(log n) on the height and O(log² n) on the number of ends, known to every vertex. Let ρ = εΔ̃/(176H) and δ = ρ/(4κΔ̃) = ε/(704κH). Then τ_max + ρ ≤ 4κΔ̃, so η ≤ 3ρ, k₀ ≤ 7, 4δΔ̃ ≤ ρ/κ ≤ ρ, and err ≤ H(2ρ + 3ρ + ρ) + ρ ≤ 7Hρ. By Lemma 5,

    ecc(u) ≤ Ẽ(u) ≤ ecc(u) + (4k₀ + 3)ρ + 2η + err ≤ ecc(u) + 44Hρ = ecc(u) + εΔ̃/4 ≤ (1 + ε)·ecc(u).

Here m_X = Õ(1/ε) and Y = Õ(1/ε), so N = Õ(1/ε²) and there are Õ(1/ε⁴) centres. The rounds, with all bags of one depth in parallel and O(log n) depths:
- the tree T: Õ(D);
- the decomposition (T3): Õ(D), by Lemma G;
- Lemma D: Õ(D/ε);
- Lemma C: Õ(m_X·D/δ²) = Õ(D/ε³);
- Lemma E: Õ(D/ε³) for the runs and Õ(D/ε²) for the rows;
- the nets: each of the Õ(1/ε⁴) centres broadcasts m_X words, Õ(D/ε⁵);
- tokens and (b): Õ(D/ε⁴).

The total is Õ(D/ε⁵). Every step is deterministic: the approximate shortest paths of [2] are deterministic [3, Theorem 5], and they and all other steps consist of part-wise aggregations, tree operations and local computation, which are deterministic by (T2). In the decomposition, each randomized step of [1] has a deterministic replacement: the shortcuts by [6, Lemma 6]; the separator, its biconnectivity augmentation and orientation by [6, Theorem 3]; the random delays are not needed, since all bags of a level form one partition of Ĝ; connectivity and the components inside and outside the cycle by Borůvka phases with the deterministic star merging of [6, Section 5.1] in place of coin flips; tree orientation and subtree sums by [6, Lemma 8]; the hanging forests by a multi-source breadth-first search. Ancestor sums for an associative operation are computed by the fragment merging of [1, Appendix B.1], in O(log n) phases of part-wise aggregations, with the same deterministic star merging. The face and dual tree operations are the deterministic ones of [6, Lemmas 9 to 11], and the virtual nodes of [2] are simulated over a breadth-first search tree of G. The greedy nets are deterministic by construction.

## 7. Checks

[`sim/wdiam.py`](sim/wdiam.py) builds random Delaunay graphs with 30 to 140 vertices, some edges removed, and integer lengths up to 1, 5, 100 or 10000. It takes T from Dijkstra on lengths perturbed by up to a factor 1 + δ, δ ∈ {0, 0.01, 0.05}, so T is a (1 + δ)-approximate shortest path tree, and perturbs every computed distance by a relative error of up to 0, 0.2% or 1%. Its decomposition takes as separator of a bag the tree paths, inside the bag, from two of its vertices up to the top of their component of T[X], chosen among a few random pairs. It has the properties used here, but it is not the decomposition of [1]. On each instance it asserts:
- that P_X contains the separators, that the walk is the Euler tour of P_X, and that its length is at most twice the sum of the tree paths;
- Lemma B (a portal occurrence less than ρ up the walk from every corner), Lemma 1 on random pairs, the single crossing of Lemma 2 and the count of Lemma 3;
- Lemma C, Lemma F (at most as many centres as exact rounded patterns), and Lemma E for every pair of vertex and portal;
- both bounds of Lemma 5 for every vertex, against exact eccentricities.

A run of 10 minutes passed 3830 instances, with decompositions of height up to 12, at most 89 centres in a bag and at most 122 exact rounded patterns.

Negative controls (`ctl`), each of which must fail on some instance:
- without the skeleton portals (ii), Lemma B fails;
- Lemma 1 for two vertices in one child fails;
- nets of radius 0 can have more centres than there are exact patterns.

```
python3 -I wdiam.py SEED SECS
python3 -I wdiam.py ctl SEED SECS
```

## 8. Scope

- The decomposition (T3) and its steps other than the separators are taken from [1], the separators in all bags of one level from [6, Theorem 3], the approximate shortest paths from [2] and [3], and the aggregation and tree operations from [4] and [6], and the derandomized steps from [6], as stated there. [1] builds the decomposition on an exact shortest path tree; here it runs on the approximate tree, and [1] notes that the separator algorithm of [5] does not depend on the tree.
- The simulation checks the lemmas of Sections 2 to 5 on a simpler decomposition and with simulated errors. It does not run the distributed algorithm and does not measure rounds.
- Lean covers the value bounds of Lemmas C and F, the rounding step, the count of Lemma 3, given the single crossing and the bound |g_v(i)| ≤ L_X/2, the gap of Lemma B, the error budget of Lemma E given its case bounds, the arithmetic of Lemma 5, and the properness, weight decay and height of Lemma G given the balance of [6, Theorem 3 with Theorem 2 and Lemma 5], in the abstract form of the [Lean](#lean) section. Not formalized: the decomposition, the steps of Lemma G on Ĝ, that each child bag lies in a closed side of the separator cycle, the walk and its portals, Lemmas A, D and 1, Lemma B apart from the gap (that z is a portal, that the path stays in X and has degree 2 inside), the case analysis of Lemma E (which case applies, the bounds on its terms and that every value is at least d), the case analysis of Lemma 5 and the inequalities it combines, the single crossing of Lemma 2, the bound |g_v(i)| ≤ L_X/2 of (F2), the round counts, and the cited tools.

## Lean

[`lean/WDiamCore.lean`](lean/WDiamCore.lean), [`lean/WDiamCount.lean`](lean/WDiamCount.lean), [`lean/WDiamLevels.lean`](lean/WDiamLevels.lean) and [`lean/WDiamErr.lean`](lean/WDiamErr.lean), Lean 4 (v4.36.0-rc1) with Mathlib at revision d875a8d, standard axioms only ([`lean/axioms.txt`](lean/axioms.txt)).

- `tauHat_bounds` (Lemma C). For a nonempty finite set S of corners with values f ≥ 0, a symmetric `walk` with the triangle inequality, a portal p(o) with walk(o, p(o)) ≤ ρ for every o ∈ S, δ ≥ 0, and computed values gh with: for every portal j = p(o), some o′ ∈ S with p(o′) = j and f(o′) + walk(o′, j) ≤ gh(j), and gh(p(o)) ≤ (1 + δ)(f(o) + walk(o, p(o))) for every o ∈ S. Then for every i, with τ = min over o ∈ S of f(o) + walk(o, i) and τ̂ = min over portals j of gh(j) + walk(j, i): τ ≤ τ̂ ≤ τ + 2ρ + δ(τ + ρ). Since τ ≤ τ_max, this gives the bound of Lemma C. `tauHat_bounds_nonvacuous` gives an instance with one corner and its portal where all hypotheses hold (ρ = δ = 1) and τ < τ̂.
- `card_centres_le` (Lemma F). For a finite set C of centres, exact patterns r and computed patterns rh in ℤ^ι with |rh(v)(i) − r(v)(i)| ≤ k for all v ∈ C and i, and any two distinct centres more than 2k apart in some coordinate: |C| is at most the number of distinct exact patterns on C. `greedy_sep` is the pairwise step of the greedy rule: if b is not covered by a, some coordinate differs by more than 2k. `card_centres_le_nonvacuous` gives two centres where the hypotheses hold and the bound is attained, and two points with one exact pattern, so the conclusion is not automatic.
- `floor_div_sub_le`. For ρ > 0 and |x − y| ≤ e: |⌊x/ρ⌋ − ⌊y/ρ⌋| ≤ ⌈e/ρ⌉ + 1. With e = 2η this gives the bound k₀ of Section 5.
- `lemmaE_step`, `lemmaE_root`, `lemmaE_bound` (Lemma E, error budget). For ρ, η, err_A, t ≥ 0, if the new value e is at most a candidate of one of the three cases of the proof (an approximate distance b ≤ d + t; or h + e_c with h < ρ and e_c ≤ d + ρ + err_A; or h + e_c with h < d₁ + ρ + η, e_c < d₂ + ρ + err_A and d₁ + d₂ = d), then e ≤ d + err_A + (2ρ + η + t). With t = 4δΔ̃, `lemmaE_root` gives (1 + δ)d ≤ d + 4δΔ̃ for 0 ≤ d ≤ 4Δ̃, and `lemmaE_bound` sums the errors over the depth to k(2ρ + η + 4δΔ̃) + 4δΔ̃. `lemmaE_step_nonvacuous` gives a case (iii) instance with e above d + t, and `lemmaE_bound_nonvacuous` shows that the depth bound is attained.
- `lemmaB_gap` (Lemma B, gap). For ρ > 0, let s_i be the value ℓ of the i-th vertex on the tree path up from x (s_0 = ℓ(x)), with values that never increase. If the bucket ⌊s_i/ρ⌋ stays the same up to the index j of z, then every vertex up to z, in particular the first portal y, has ℓ(x) − ℓ(y) < ρ. `lemmaB_gap_nonvacuous` gives a path with a gap close to ρ and shows that the bound fails once the bucket drops.
- `lemma1_count` (net count, unit lengths). Used by the unit-length version in [`APPROX_DIAMETER.md`](../exact-shortest-paths-and-flows-on-planar-graphs/notes/APPROX_DIAMETER.md), Lemma 1: for natural numbers k, M and ρ with ρ ≥ 1, if k ≤ M + 1 when ρ = 1, and k⌊ρ/2⌋ ≤ M when ρ ≥ 2 and k ≥ 2, then k ≤ 1 + 3M/ρ. `lemma1_count_nonvacuous` shows an instance of the ball hypothesis and that it rules out a count above the bound.
- `lemma5_max`, `lemma5_upper_c`, `lemma5_lower_c` (Lemma 5). E′(u) is the maximum of finitely many values, those of (a), (b) and (c) over the chain. `lemma5_max`, applied with A = (2k₀ + 2)ρ + η + err and B = η + (2k₀ + 1)ρ: if every value is at most d(u, v) + A for some vertex v, and for every vertex v some value is at least d(u, v) − B, then ecc(u) − B ≤ E′(u) ≤ ecc(u) + A. `lemma5_upper_c` gives the bound of case (c) with A = (2k₀ + 2)ρ + η + err from the inequalities of the proof (val(u, C) ≤ its term at the index of p(o_b), the bound on w + ρR_C(i), τ_{v′}(p(o_b)) < d(v′, b) + ρ, Lemma E for e_u(p(b)), and d(u, b) + d(b, v′) = d(u, v′)); `lemma5_lower_c` gives, for each term of val(u, C), the lower bound d(u, v) − (2k₀ + 1)ρ from Lemma E, (F1) and the triangle inequality, so val(u, C), the minimum of its terms, is at least d(u, v) − (2k₀ + 1)ρ ≥ d(u, v) − B with B = η + (2k₀ + 1)ρ. `lemma5_max_nonvacuous` gives values and distances that meet both hypotheses with a maximum above every distance.
- `proper_of_card`, `depth_bound` (Lemma G, levels). If every vertex of a bag has weight at most 1 and the total weight is above 12, each vertex carries at most a twelfth of it, which is the properness that the separator step needs. If along a chain of bags from the root every child carries at most 3/4 of the weight of its parent and the root at most n, then a bag at depth k with weight above 12 has (4/3)^k · 12 < n, so for n > 12 the decomposition has height below log_{4/3}(n/12) + 1, and height 0 for n ≤ 12. `child_weight_le` proves the 3/4 decay: if the strict interior and exterior of the separator cycle of X each hold at most 3/4 of the unmarked vertices of X, and a child lies in the closed interior or the closed exterior with the vertices of σ_X marked, then the child holds at most 3/4 of them. `chain_depth_bound` combines this with `depth_bound` along a chain of bags from the root, with marks growing by the separator path at each level. The balance of the separator sides is the guarantee of [6, Theorem 3 with Theorem 2 and Lemma 5] and enters as a hypothesis, as does the fact that each child lies in a closed side. `child_weight_le_nonvacuous` gives an instance with a nonempty child and shows that a child outside the closed sides, the whole bag with the separator marked, breaks the bound. `chain_depth_bound_nonvacuous` gives a chain on 20 vertices where all hypotheses hold and the bag at depth 1 has 13 unmarked vertices. `depth_bound_nonvacuous` gives a chain where the hypotheses hold at depth 3 and shows that without the decay the bound fails.
- `card_levelSets_le` (Lemma 3, count). Patterns are real functions on m positions. Two patterns *cross at most once* if the signs of their difference, with zeros removed, never read + − + or − + −. The *level set* of a pattern f at scale ρ ≥ 0 is the set of grid points (i, y), with i among the m positions and y ∈ {0, …, Y − 1}, such that yρ ≤ f(i). For a finite family of patterns that pairwise cross at most once, there are at most 1 + N + N(N − 1)/2 distinct level sets, N = mY. `not_shatters_of_card` shows that the level sets shatter no three grid points, `vcDim_levelSets_le` that their VC dimension is at most 2, and the count follows from the Sauer-Shelah lemma of Mathlib. `card_rounded_le` gives Lemma 3 as stated: if ρ > 0, the patterns g_v pairwise cross at most once and every r_v(i) = ⌊g_v(i)/ρ⌋ lies in [a, a + Y) for an integer a, then the vectors r_v take at most 1 + N + N(N − 1)/2 values. Its proof shifts the patterns by aρ (`singleCrossing_shift`), which places every value in [0, Yρ), and shows that the level set then determines r_v (`floor_eq_of_levelSet_eq`). `floor_range` shows that for ρ > 0 and L ≥ 0, values in [−L/2, L/2] round into Y consecutive integers with Y ≤ L/ρ + 2, and `card_rounded_le_of_abs` combines it with `card_rounded_le`: for ρ > 0 and L_X ≥ 0, patterns that pairwise cross at most once with |g_v(i)| ≤ L_X/2, as (F2) gives, have at most 1 + N + N(N − 1)/2 rounded vectors for some Y ≤ L_X/ρ + 2. `card_rounded_le_nonvacuous` gives two patterns on three positions, where the crossing condition is not automatic, with distinct vectors that meet all hypotheses. `card_levelSets_le_nonvacuous` gives a family of two patterns on one position that have distinct level sets. `card_bound_needs_crossing` shows that without the crossing hypothesis the bound fails: on a grid with N = 3 points, patterns with values 0 and −1 have all 8 subsets as level sets, more than 1 + 3 + 3.

## References

1. J. Li, M. Parter. Planar Diameter via Metric Compression. STOC 2019, arXiv:1912.11491.
2. V. Rozhoň, C. Grunau, B. Haeupler, G. Zuzic, J. Li. Undirected (1+ε)-Shortest Paths via Minor-Aggregates: Near-Optimal Deterministic Parallel and Distributed Algorithms. STOC 2022, arXiv:2204.05874.
3. J. Dou, T. Götte, H. Hillebrandt, C. Scheideler, J. Werthmann. Distributed Construction of Near-Optimal Compact Routing Schemes for Planar Graphs. arXiv:2305.02854.
4. M. Ghaffari, B. Haeupler. Distributed Algorithms for Planar Networks II: Low-Congestion Shortcuts, MST, and Min-Cut. SODA 2016.
5. M. Ghaffari, M. Parter. Near-Optimal Distributed DFS in Planar Graphs. DISC 2017.
6. Y. Abd-Elhaleem, M. Dory, O. Weimann. A Simple Distributed Deterministic Planar Separator. SIROCCO 2026, arXiv:2602.22916.
