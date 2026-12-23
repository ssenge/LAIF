# Tight round bounds for approximate eccentricities of planar networks

**Date:** 23 December 2026. **Status:** Claim, with a written proof below. The counting lemma, the sampling step and the lower-bound network are tested by scripts.

CONGEST model, connected undirected unweighted planar network with n vertices and hop diameter D, words of O(log n) bits, private randomness, embedding known (a rotation system). Vertices know n, but not D. Õ, Ω̃ and Θ̃ hide factors polylogarithmic in n.

## 1. Results

**Theorem 1.** For every ε ∈ (0,1], with high probability, in Õ(D + min(n, D², 1/ε²)) rounds every vertex u learns a value Ẽ(u) with ecc(u) ≤ Ẽ(u) ≤ (1+ε)·ecc(u). The maximum and the minimum of Ẽ approximate the diameter and the radius within the same factor, and a convergecast and a broadcast of O(D) rounds tell them to every vertex.

A (1+ε)-approximation of a number x is a value in [x, (1+ε)x]. An algorithm *approximates the diameter* if, with probability at least 2/3, every vertex outputs a (1+ε)-approximation of it. It *approximates all eccentricities* if, with probability at least 2/3, all vertices together output (1+ε)-approximations of their eccentricities.

**Theorem 2.** There are constants c, C, ε₀ > 0 such that the following holds for 0 < ε ≤ ε₀. Every randomized algorithm with B-bit messages and the embedding as input that approximates the diameter, or all eccentricities, needs in the worst case over planar networks with n vertices and diameter Θ(D)
- Ω(min(n, D²)/B) rounds, if C ≤ D ≤ c/ε and n ≥ CD;
- Ω(min(1/ε², n/(εD))/B) rounds, if D ≥ C/ε and n ≥ CD;
- Ω(D) rounds, if C ≤ D < n.

**Corollary.** Let 0 < ε ≤ ε₀. In the worst case over planar networks with n vertices and diameter Θ(D), the round complexity of approximating the diameter, or all eccentricities, is, up to polylogarithmic factors,
- Θ̃(min(n, D²)) for C ≤ D ≤ c/ε and n ≥ CD,
- Θ̃(D + 1/ε²) for D ≥ C/ε and n ≥ CD/ε,
- Θ̃(D) for D ≥ 1/ε².

For C/ε ≤ D < 1/ε² and CD ≤ n < CD/ε the lower bound is Ω̃(D + n/(εD)) and the upper bound is Õ(D + min(n, 1/ε²)), and the two can differ. For the radius only the upper bound is stated.

| | Rounds | |
|---|---|---|
| Previous best bound that depends on ε | Õ(D + 1/ε⁴), deterministic | [1] |
| Exact | Õ(D²), deterministic | [2] |
| Theorem 1 | Õ(D + min(n, D², 1/ε²)), randomized | |
| Lower bound for the diameter, at diameter Θ(1/ε), for small ε and n ≥ 1/ε | Ω(min(n, 1/ε²)/B) | [3] |

The improvement from 1/ε⁴ to 1/ε² comes from counting distance vectors that are far apart instead of all rounded vectors (Lemma 1).

## 2. The packing lemma

Let osc(g) = max g − min g. A family F of functions f : ℤ_K → ℤ, K ≥ 2, has the *arc property* if every f is 1-Lipschitz along the cycle and for u, v ∈ F and every number c each of the sets {u − v > c} and {u − v < c} is an arc of the cycle, empty, or everything.

**Lemma 1.** Let F have the arc property and let osc(u − v) > s for all distinct u, v ∈ F, where s ≥ 1. Then |F| ≤ C(1 + (K/s)²) for an absolute constant C.

*Proof.* If |F| ≥ 2 then s < osc(u − v) ≤ K, since the difference has steps of size at most 2 and is closed. Assume this.

*Sets.* Write a step d = f(i+1) − f(i) ∈ {−1,0,1} as two half steps, 1 as (+,+), −1 as (−,−) and 0 as (+,−). Let U_f ⊆ [2K] be the set of positions of +. The walk is closed, so |U_f| = K. The three codes are nested, so a position lies in U_u∖U_v only at a step where w = u − v increases, and in U_v∖U_u only where w decreases. By the arc property the nonzero steps of w are, in cyclic order, first all positive and then all negative. So U_u∖U_v and U_v∖U_u are separated by a chord, that is, U_u and U_v are weakly separated in the sense of [4]. A step of w by j gives j positions, so |U_u∖U_v| = |U_v∖U_u| = osc(w). Write d(A,B) = |A∖B|, a metric on the K-subsets of [2K].

*Diagram.* Extend {U_f} to an inclusion-maximal weakly separated family M of K-subsets of [2K]. By [4], |M| = K² + 1, and M is the set of face labels of a reduced plabic graph in a disc whose strand i runs from the boundary point i to i + K (mod 2K). Take the graph bipartite, and contract the two edges at every internal vertex of degree 2 that has no boundary neighbour. This keeps faces, labels, strands and the bipartite colouring, and afterwards all internal vertices have degree at least 3, except at most 2K vertices of degree 2 next to the boundary. We use:
- (i) A face has i in its label if and only if it lies to the left of strand i. An edge carries exactly two strands, which cross on it, and the labels of its two faces have distance 1.
- (ii) Consecutive edges of a strand bound a common face.
- (iii) M contains every cyclic interval of length K, since such an interval is weakly separated from every K-subset.
- (iv) There are fewer than 3|M| edges. Count the edges at the boundary vertices, but not the arcs of the boundary circle. With v internal vertices, 2K boundary vertices, e edges and |M| faces, Euler's formula gives e = v + |M| − 1. The degrees add up to 2e ≥ (3v − 2K) + 2K = 3v, so e ≤ 3|M| − 3.

*Long strands.* A strand j ∉ {i, i+K} has its end points on different sides of strand i, so it crosses strand i on some edge. These 2K − 2 edges are distinct, since an edge carries only two strands. So from any edge of strand i, one of its two directions has at least K − 2 further distinct edges.

*Growth.* Let A ∈ M and 1 ≤ r ≤ K/2 be an integer. For an interval J of length K, d(A,J) + d(A,J^c) = K, so some label has distance at least r from A. Walk to it through adjacent faces and stop at the first face J′ with d(A,J′) = r. Each of the r elements of A∖J′ was removed at some step, on an edge with a face at distance less than r from A, and that edge lies on the strand of the element. So r distinct strands have such an edge. Follow each of them r − 1 further edges in its long direction. By (i) and (ii) the smaller distance of the two faces of the edge grows by at most 1 per edge, so all these edges have a face at distance less than 2r from A. They are r edges on each of r strands, and an edge lies on two strands. So the set E(A) of edges with a face at distance less than 2r from A has at least r²/2 elements.

*Count.* An edge in E(A) ∩ E(B) gives d(A,B) ≤ (2r−1) + 1 + (2r−1) = 4r − 1. So for sets with pairwise distance at least 4r + 1 the E(·) are disjoint, and there are at most 3(K²+1)/(r²/2) such sets. For s ≥ 4 take r = ⌊s/4⌋ ≥ s/8, which is at most K/2. For s < 4 use |F| ≤ K² + 1. ∎

**Corollary 2 (intervals).** Let τ_v be the boundary distances of Section 3 on a face walk, and let I be an interval of k ≥ 1 steps of the walk. If the restrictions to I of a family of the τ_v have pairwise osc over I larger than s ≥ 1, the family has at most C(1 + (k/s)²) members.

*Proof.* If I is the whole walk, use Lemma 1. Otherwise add to the plane graph W″ of [1, Section 3], outside its boundary cycle, a path of k edges between the ends of I, with arcs of length 1 in both directions, and take I with this path as the new boundary. The path is as long as I, so no distance to an old vertex changes. The new boundary cycle has 2k steps, and the exchange argument of [1, Lemma 2] applies to it, so the extended functions have the arc property. Their osc over the cycle is at least that over I. ∎

## 3. The algorithm

We use the tree of bags, the paths P_X, the sets L_X, the nets N_X, the estimates e and h, the functions f_v and τ_v and the portals exactly as in [1, Sections 2 to 4]. Recall: a non-leaf bag X has faces Φ with closed walks of K_Φ steps and ΣK_Φ ≤ 2M_X = Õ(D). A *participant* of Φ is a vertex v ∈ V(X) off P_X with face Φ. It knows τ_v on all occurrences of Φ, exactly and without further messages. Every occurrence of Φ with vertex in V(X) is at most ρ steps behind a portal, consecutive portals are more than ρ steps apart, and all vertices of X know the walks and the portals o₁, …, o_m of each face. H = O(log n) bounds the height of the tree of bags.

Let h = O(log n) bound the height of all segment trees below, let α = 3hρ, let Δ be the eccentricity of the root of the BFS tree, and let

    ρ = ⌊ ε·Δ / (2(4 + 2H + 6h)) ⌋.

**Small cases.** If ρ = 0, then D = Õ(1/ε), and the exact algorithm of [2] takes Õ(D²) = Õ(min(D², 1/ε²)) rounds up to polylogarithmic factors. A network with D² ≤ 1/ε² is also handled by it, and gathering the whole network takes O(D + n) rounds. The vertices know n and a factor-2 estimate of D, so they can choose the cheapest option. From now on ρ ≥ 1.

**Centres.** For a face with at least two portals fix a segment tree on its portals, by halving. For a node I with portals o_i, …, o_j let t_v(I) = (τ_v(o_l) − τ_v(o_i))_{i ≤ l ≤ j}, and let k_I be the number of steps of the walk from o_i to o_j. The nodes of one level have disjoint spans, so Σ_I k_I ≤ K_Φ per level.

*Invariant* for a node I of height g: all vertices of X know a list of centres of I, and for each centre c a vector E_c(I), and every participant v has a centre a_v(I) with ‖t_v(I) − E_{a_v(I)}(I)‖_∞ ≤ 3gρ.

A leaf has one centre with vector (0). Let I have the children I₁ and I₂, with first portals o_i and o_{i₂}. The *description* of a participant v is the triple of a_v(I₁), a_v(I₂) and δ_v, where δ_v is τ_v(o_{i₂}) − τ_v(o_i) rounded down to a multiple of ρ. It has O(1) words and evaluates to the vector with the parts E_{a_v(I₁)}(I₁) and δ_v + E_{a_v(I₂)}(I₂), which is within β = 3(g−1)ρ + ρ of t_v(I). Now run Θ(log n) phases. In each phase let U be the set of participants without a centre at I.
1. Draw q_I = ⌈C′(1 + (k_I/ρ)²)⌉ random elements of U, or all of U if it is smaller.
2. Broadcast their descriptions. They become centres of I, with the vectors their descriptions evaluate to.
3. Every v ∈ U that finds a centre c with ‖t_v(I) − E_c(I)‖_∞ ≤ β + 2ρ = 3gρ takes the first such c as a_v(I).

In step 3 a vertex compares its own exact vector. So the errors of the levels add up, and do not multiply.

**Lemma 3.** With high probability every participant has a centre at every node.

*Proof.* Let P ⊆ U be maximal such that osc(τ_u − τ_v) over the portals of I is larger than ρ for distinct u, v ∈ P. By Corollary 2, p = |P| ≤ C(1 + (k_I/ρ)²). Assign every v ∈ U to a member of P at osc at most ρ. If v and z are assigned to the same member, then ‖t_v(I) − t_z(I)‖_∞ ≤ osc(τ_v − τ_z) ≤ 2ρ, since both vectors are 0 at o_i. If z is drawn, its vector is within β + 2ρ of t_v(I), so the whole class gets a centre. The classes with at least |U|/(2p) members hold at least half of U, and each of them is missed with probability at most exp(−q_I/(2p)) ≤ 1/10 for C′ large. So E|U| falls by a constant factor per phase. Markov's inequality after Θ(log n) phases and a union bound over all nodes and bags, and over the event of equal ranks, give the claim. ∎

**Rounds of one phase of one level.** Fix an order of the nodes I, over all faces of X, and give I a block of q_I slots. Every participant in U draws a random rank of Θ(log n) bits. With high probability no two ranks of one phase and node are equal, and then the q_I smallest ranks belong to a uniformly random subset. Every vertex of T_X sends to its parent, for each I in order, the q_I smallest ranks of its subtree in increasing order, with descriptions, filled up with empty items. The j-th item of a block depends only on the first j items of the same block of each child, so a vertex can send its stream one slot after its children. This takes O(height(T_X) + Σ_I q_I) rounds, and a broadcast takes the same. Inner nodes have k_I > ρ, so

    Σ_Φ Σ_I q_I = O( Σ_Φ (K_Φ/ρ)² ) = O( (M_X/ρ)² ) = Õ(1/ε²)

for each level. With the O(log n) levels, phases and depths of the tree of bags this is Õ(D + 1/ε²) rounds, where the bags of one depth run in parallel as in [1].

**Tokens.** At the root of a segment tree, with all portals of Φ, every participant has a centre a_v. A face with one portal has one centre, with vector (0). For every face and every centre a in use, a convergecast over T_X finds the largest offset w = τ_v(o₁) among the participants with a_v = a, the child of X that holds a vertex attaining it, and the largest offset in another child. The results are broadcast over T_X, together with the values A_X(c) for c ∈ N_X, computed as in [1]. These are Õ(1/ε²) + O(M_X) keys.

**Evaluation.** This is [1, Section 5] with the centre vectors in place of the rounded patterns. For u off P_X, a face Φ′ and a centre a of it, let

    val(u, Φ′, a, w) = min_i ( e_u(c(o_i)) + w + E_a(i) ),

where the offset w is the largest one, and on the face of u the largest one in another child than that of u. Let E′(u) be the maximum of these values and of the values (a) and (b) of [1, Section 5] over the bags on the chain of u, and let

    Ẽ(u) = E′(u) + ρ + α.

**Lemma 4.** ecc(u) − ρ − α ≤ E′(u) ≤ ecc(u) + (3 + 2H)ρ + α.

*Proof.* The cases (a) and (b) are as in [1, Lemma 5], with smaller errors.

*Upper bound for a token.* Let v′ attain the offset w. Then w + E_a(i) ≤ τ_{v′}(o_i) + α for every i. By the rule on children a shortest path from u to v′ meets P_X. As in [1, Lemma 5], the portal o_i before its last vertex on P_X satisfies e_u(c(o_i)) + τ_{v′}(o_i) ≤ d(u,v′) + (3 + 2H)ρ.

*Lower bound.* Let v be any vertex, and let X be the last bag on the chains of both u and v. If X is a leaf or one of u, v lies in L_X, the cases (a) and (b) lose at most ρ. Otherwise u and v are off P_X in different children. The offset admitted for the centre a_v is at least τ_v(o₁), so for every i

    e_u(c(o_i)) + w + E_{a_v}(i) ≥ d(u, c(o_i)) + τ_v(o_i) − α ≥ d(u, x(o_i)) − ρ + d(v, x(o_i)) − α ≥ d(u,v) − ρ − α. ∎

*Proof of Theorem 1.* By Lemma 4, ecc(u) ≤ Ẽ(u) ≤ ecc(u) + (4 + 2H + 6h)ρ, and (4 + 2H + 6h)ρ ≤ εΔ/2 ≤ ε·ecc(u), since Δ ≤ D ≤ 2·ecc(u). The estimates e take Õ(D + 1/ε²) rounds by [1]. ∎

## 4. The lower bounds

Let H(S,T) be the planar network of [3], with parameters m ≥ 1 and L ≥ m: two triangular lattices of side 3m, joined at their corners by three paths of L edges, with two pendant vertices at each of N = Θ(m²) places on each side. The pendant vertices at a place form a path of length 2 if the element is in Alice's set S (on the other side: in Bob's set T), and are two leaves otherwise. By [3] the diameter is θ = L + 4m + 4 if S and T intersect, and at most θ − 1 otherwise, it is at least θ − 2, and deciding this in R rounds gives a protocol for set disjointness on N elements with O(RB) bits, since only three edges join the two sides. So R = Ω(m²/B).

**The embedding as input.** Fix a plane drawing of the lattices and the three paths, and place the pendant vertices of each place in a fixed corner there. The cyclic order at a vertex on Alice's side depends on S only, on Bob's side on T only, and on the paths on neither. So the simulation also works for algorithms that get the rotation system.

**Small diameter.** Let C ≤ D ≤ c/ε and n ≥ CD. Take L = Θ(D) and m = Θ(min(D, √n)), with small constants, and fill up to n vertices with leaves at a corner of Alice's lattice, as in [3]. The diameter is Θ(D), and ε(θ − 1) < 1 for c small. So a (1+ε)-approximation separates θ from θ − 1, and Ω(min(n, D²)/B) rounds are needed.

**Large diameter.** Let D ≥ C/ε and n ≥ CD. Replace every edge of the lattices and of the pendant parts by a path of w edges, and each joining path by one of Lw edges, with

    L = Θ(1/ε),  w = Θ(εD),  m = Θ(min(1/ε, √(n/(εD)))),  L ≥ m,  ε(θ − 1) < 1.

Both forms of a pendant part have two edges, so the number of vertices, Θ(m²w + Lw), does not depend on S and T, and it is at most n for small constants. Fill up with leaves at a corner of Alice's lattice as before. Such a leaf is at distance at most (L + 3m + 2)w + 1 ≤ (L + 3m + 3)w ≤ (θ − 1)w from the opposite lattice with its pendant parts.

Distances between lattice vertices, ends of joining paths and pendant vertices are multiplied by w. An inner vertex of a subdivided lattice edge is within w/2 of a lattice vertex, so its distance to every vertex of the other side is at most (L + 4m)w + w/2 + 2w < (θ − 1)w. An inner vertex of a subdivided pendant edge is never farther from another vertex than one of the ends of that pendant part is, up to pairs on one pendant part, which are at distance at most 4w. Two vertices of one subdivided lattice with its pendant parts and leaves are at distance at most (3m + 5)w ≤ (θ − 1)w, a vertex of a joining path and a vertex of a lattice with its pendant parts at most (L + 3m + 3)w, and two vertices of joining paths at most (L + 3m)w. So the diameter is θw if S and T intersect, and at most (θ − 1)w otherwise. Since ε(θ − 1)w < w, a (1+ε)-approximation separates the two cases. The two sides are still joined by three paths, so Ω(m²/B) = Ω(min(1/ε², n/(εD))/B) rounds are needed.

**All eccentricities.** Let x = θ or x = θw be the diameter of an intersecting instance. If all outputs are correct approximations of the eccentricities, some output is at least x if S and T intersect, and all outputs are below x otherwise, by the choice of ε. So Bob sends one bit that says whether an output on his side reaches x, and Alice combines it with her side. The protocol has O(RB) + 1 bits, and the bounds hold for eccentricities as well. For the diameter Alice reads the output of any of her vertices.

**The term D.** Let ℓ = ⌊D/3⌋ ≥ 3 and D < n. Take a path with 3ℓ edges, and a path with ℓ edges whose far end carries 2ℓ further leaves. Both have 3ℓ + 1 vertices. Pad both with n − 3ℓ − 1 leaves at the far end, and use the same identifiers, port orders and rotations on the first ℓ vertices from the near end. With the same private coins there, the vertex at the near end has the same output in both networks if the algorithm stops within ℓ − 2 rounds. Its eccentricity is at least 3ℓ in the first network and at most ℓ + 1 in the second, and the same holds for the diameter. For ε ≤ 1/2 the two sets of correct outputs are disjoint, since (1+ε)(ℓ+1) < 3ℓ, so the output cannot be correct with probability 2/3 in both. The first network has diameter 3ℓ or 3ℓ + 1 and the second ℓ + 1, which is Θ(D). ∎

## 5. Checks

- `sim/check_packing.py`: distance functions of all vertices to the boundary of random planar grids with up to 36 × 36 vertices. It checks the encoding by sets, the chord separation and the identity |U_u∖U_v| = osc(τ_u − τ_v), and prints the sizes of greedy packings. They stay below 0.27·(K/s)². Only vertices connected to the boundary are used, and the pairs are a random sample of 3000 per instance.
- `sim/check_centres.py`: the centres of Section 3 on the same families. It checks the invariant at every node and the two inequalities between w + E_a and τ that Lemma 4 uses, for the largest offset over all participants, without the rule on children.
- `sim/check_subdiv.py`: the diameter of subdivided networks H(S,T) by breadth-first search from every vertex, for selected instances with m ≤ 2 and without padding leaves.

Not covered by the scripts: messages and rounds, the tree of bags (tested in [1]), and values of 1/ε large enough to show the asymptotic bounds. In `check_centres.py` the tolerance 3gρ at the upper nodes is a large part of the range of the vectors, so few centres are in use there.

## 6. Limits

- The algorithm is randomized. The deterministic bound stays Õ(D + min(n, D², 1/ε⁴)).
- Theorem 1 uses the tree of bags and the estimates of [1] and the exact algorithm of [2], which are claims with written proofs.
- For C/ε ≤ D < 1/ε² and n < CD/ε, and for the radius, no matching lower bound is stated.

## References

1. (1+ε)-approximate eccentricities of unweighted planar networks in Õ(D + 1/ε⁴) rounds, in this repository: [`../exact-shortest-paths-and-flows-on-planar-graphs/notes/APPROX_DIAMETER.md`](../exact-shortest-paths-and-flows-on-planar-graphs/notes/APPROX_DIAMETER.md).
2. Exact eccentricities of unweighted planar networks, in this repository: [`../exact-shortest-paths-and-flows-on-planar-graphs/notes/DIAMETER.md`](../exact-shortest-paths-and-flows-on-planar-graphs/notes/DIAMETER.md).
3. Lower bound for the exact diameter of planar networks, in this repository: [`../exact-diameter-lower-bound-planar-networks`](../exact-diameter-lower-bound-planar-networks).
4. S. Oh, A. Postnikov, D. E. Speyer. Weak separation and plabic graphs. Proceedings of the London Mathematical Society, 2015.
5. V. Fredslund-Hansen, S. Mozes, O. Weimann. A Tight Bound for Facial Distance Patterns in Planar Graphs. arXiv:2608.07187. The case of exact patterns: O(K²) of them on a face with K edges.
6. J. Li, M. Parter. Planar Diameter via Metric Compression. STOC 2019.
7. D. W. Zheng, D. Prigan. Faster Planar Diameter using Pseudoline Envelopes. arXiv:2611.05019. A related view of the distances to the vertices of a face, used for exact sequential algorithms.
