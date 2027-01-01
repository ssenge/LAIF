# Exact uniform sampling of a maximal independent set on trees in the LOCAL model

Posted 1 January 2027. Status: Proof.paper, with the proofs below, an exact integer certificate for the decay lemma and script checks in [`sim/`](sim/).

## Result

The network is an n-vertex tree T of any degree in the LOCAL model. The vertices know n and have unique identifiers from [n^{O(1)}]. A uniform maximal independent set (MIS) is a uniformly random vertex set that is independent and dominating; σ_v ∈ {0,1} says whether v belongs to it.

**Theorem (unrooted trees).** For every c > 0 there is a randomized LOCAL algorithm that runs for O(log² n · log* n) rounds and lets every vertex v output σ_v ∈ {0,1} and a flag F_v ∈ {0,1} such that P(some F_v = 1) ≤ n^{−c} and, conditioned on all flags being 0, σ is exactly a uniformly random maximal independent set of T.

**Theorem (rooted trees).** If every vertex knows its parent, O(log n · log* n) rounds give the same guarantee.

**Corollary (zero error).** The flags can be removed with the perfect simulation of [3, Theorem 6], which has no degree assumption. Taking the success probability bound 1/2 there, the output is exactly a uniform MIS and, with probability at least 1 − ε, the algorithm terminates within the round bound above times Õ(log⁶ n · log⁶(1/ε)). This is polylog n rounds for ε = n^{−O(1)}.

This answers the question stated in [1, Section 1.2], whether a uniformly random MIS on trees can be sampled in a polylogarithmic number of rounds.

| Network, exact uniform MIS sampling, LOCAL | Previous best bound | Here |
|---|---|---|
| unrooted trees, any degree | no polylogarithmic bound, to our knowledge | O(log² n · log* n) with local failure flags; polylog n with zero error, implied by [3] |
| rooted trees, any degree | no polylogarithmic bound, to our knowledge | O(log n · log* n) with local failure flags |
| paths | Ω(log n) lower bound [2] | covered by the bounds above |

For general graphs of constant degree, sampling a uniformly random MIS needs Ω(diam) rounds [2]; that bound does not apply to trees. Already on paths Ω(log n) rounds are needed [2].

**Relation to [3, Corollary 2].** That corollary gives polylogarithmic exact samplers for a class of local Gibbs distributions with bounded maximum degree and local admissibility. The uniform MIS on trees is a different setting: it is not locally admissible. On a path x, v, w the pinning x = 0, w = 1 satisfies every constraint that involves only pinned vertices, but has no valid extension, since x needs v in the set and v is adjacent to w.

## 1. Decay lemma

Root T at v. For the subtree of a vertex u let A, B, C count the configurations in which u is in the set, u is out and dominated by a child, and u is out and not yet dominated. Over the children s of u,

A = ∏(B_s + C_s), B = ∏(A_s + B_s) − ∏B_s, C = ∏B_s.

A *pin* at a vertex is any nonnegative linear map applied to its vector (A, B, C); this covers fixing its state and marking it as dominated from outside, (A, B, C) → (0, B + C, 0). An unpinned vertex has C ≤ A.

Let v_0, v_1, … be a path, v_{i+1} a child of v_i, and let K1 = ∏(B_s + C_s), K2 = ∏(A_s + B_s), K3 = ∏B_s over the children s of v_i off the path. The vector m_i of v_i is then m_i = [[0, K1, K1], [K2, K2 − K3, 0], [0, K3, 0]] m_{i+1}, which for K2 > 0 is K2 · M(r_i, t_i) m_{i+1} with r_i = K1/K2, t_i = K3/K2 and

M(r, t) = [[0, r, r], [1, 1 − t, 0], [0, t, 0]].

Always t ≤ r and t ≤ 1. Call v_i *regular* if neither v_i nor a neighbour of v_i off the path is pinned. Then 0 ≤ t_i ≤ r_i ≤ 1.

On the cone of nonnegative vectors, d_H(x, y) = log max(x_i/y_i) − log min(x_i/y_i) is the Hilbert metric (infinite if the supports differ), and Δ(P) = max log(P_ik P_jl / (P_il P_jk)), over the nonzero rows and columns, is the projective diameter of a nonnegative matrix P.

**Lemma 1.** Let P = M(r_0, t_0) M(r_1, t_1) ⋯ M(r_4, t_4) with r_0 ≥ 0, t_0 ∈ [0,1] and 0 ≤ t_i ≤ r_i ≤ 1 for i = 1, …, 4. Then P_ik P_jl ≤ 2 P_il P_jk for all nonzero rows i, j and all k, l. Hence the block of P on its nonzero rows and columns is positive and Δ(P) ≤ log 2.

*Proof.* The factor r_0 multiplies the first row of P and no other. It cancels in every cross ratio, so take r_0 = 1 (if r_0 = 0 the first row vanishes, and the ratios between the other rows are unchanged). Substitute r_i = t_i + (1 − t_i) u_i with (t_0, …, t_4, u_1, …, u_4) ∈ [0,1]^9. Every entry of P is multilinear in these nine variables, so each of the 36 polynomials 2 P_il P_jk − P_ik P_jl (i ≠ j, k ≠ l) has degree at most 2 in each variable. [`sim/bern.py`](sim/bern.py) expands each of them in the tensor Bernstein basis of degree (2, …, 2) in exact integer arithmetic. All coefficients are nonnegative, so the polynomials are nonnegative on the cube. For positivity, suppose P_ik = 0 although row i and column k are nonzero. Pick l with P_il > 0 and j with P_jk > 0. Then P_jk P_il > 0 = 2 P_jl P_ik, against the inequality. ∎

The bound is sharp: for the bare path (r = t = 1), M^5 has Δ = log 2, while M^4 has infinite projective diameter.

**Corollary 1.1.** Let v_0, …, v_ℓ be a path in a tree with arbitrary pins that contains q ≥ 1 disjoint windows {s, …, s+4}, s + 4 < ℓ, such that v_{s+1}, …, v_{s+4} are regular. For any two feasible boundary conditions that differ only in the subtree of v_ℓ (away from v_0),

d_H(m_0, m'_0) ≤ log 2 · τ^{q−1}, where τ = tanh(log 2 / 4) = 3 − 2√2.

*Proof.* By the Birkhoff–Hopf theorem [4], [5], a nonnegative matrix P satisfies d_H(Px, Py) ≤ Δ(P) for all x, y ≥ 0 with Px, Py ≠ 0, and d_H(Px, Py) ≤ tanh(Δ(P)/4) d_H(x, y) when d_H(x, y) is finite. The window farthest from v_0 therefore brings the distance to at most log 2, and each further window multiplies it by at most τ, by Lemma 1. All other factors are nonnegative matrices or pins, which do not expand d_H. If K2 = 0 at the first vertex of a window, its map has rank one and the distance becomes 0. At a regular vertex K2 > 0 for feasible boundary conditions. ∎

## 2. Exact sampler from a separated decomposition

A *separated decomposition* with parameters (L, R) is a set W ⊆ V split into groups, such that (D1) every group has weak diameter at most R and every component K of T − W has radius at most R, and (D2) distinct groups are at distance at least L. A *port* is a vertex of a component K with a neighbour in W. If L ≥ 3, every port is adjacent to exactly one group.

The *port data* of a port p is z_p = (σ_p, [some neighbour of p in W is in the set]), one of (1,0), (0,1), (0,0). For a component K let f_K(z_K) be the number of assignments to its other vertices that satisfy independence and domination at all vertices of K. For a group G let x_G be the assignment on G and the ports adjacent to G, and let w_G(x_G) indicate that the constraints at the vertices of G and on the edges from G to its ports hold. Then the number of maximal independent sets is Σ_x ∏_G w_G(x_G) ∏_K f_K(z_K(x)).

**Lemma 2.1.** Let L ≥ 6. Every path in K between ports adjacent to different groups contains at least L − 5 consecutive vertices at distance at least 3 from W. These vertices are regular when the pins sit on ports, so the path has at least q* = ⌊(L − 5)/5⌋ disjoint windows as in Corollary 1.1, in either direction.

*Proof.* Call a path vertex bad if it is within distance 2 of W. A bad vertex is within distance 2 of exactly one group, and the two ends belong to different ones. Take consecutive bad vertices at positions a < b, with no bad vertex between them, that belong to different groups. Their witnesses in W are at least L and at most (b − a) + 4 apart, so b − a − 1 ≥ L − 5. ∎

**Lemma 2.2.** Let ports of K adjacent to different groups be at distance at least 4. Suppose that for every group G the partial port data z_{K,G} on some of the ports adjacent to G extends to a valid configuration of K. Then all these partial data extend simultaneously.

*Proof.* Fix a witness configuration for each G. Let I be the ports pinned to (1,0) and F the ports pinned to (0,1) or (0,0). For every port p pinned to (0,0) pick a neighbour y_p in K that is in the set in the witness, and let Y be the set of these. Within one group, I ∪ Y is independent and disjoint from F, because the witness shows it. Vertices of I ∪ Y from different groups are within distance 1 of ports at distance at least 4, so they are distinct and non-adjacent, and none lies in F. Let J be a maximal independent set of K − F that contains I ∪ Y. Every vertex of K − F is in J or has a neighbour in J, every (0,0) port p is dominated by y_p, and every (0,1) port is dominated from outside. ∎

**Theorem 2.** Let every vertex know a separated decomposition with parameters (L, R) and L ≥ 10. There is an O(R)-round LOCAL algorithm with outputs σ_v and flags F_v such that, conditioned on no flag, σ is exactly a uniform MIS, and P(some F_v = 1) ≤ n² log 2 · τ^{q*−1}.

In particular L = ⌈5(c+2) ln n / ln(1/τ)⌉ + 15 = O(log n) gives failure probability at most n^{−c}.

*Algorithm.* Let g_{K,G}(z_{K,G}) be the sum of f_K(z_K) over the data of the ports of K that are not adjacent to G. Let q_G(x_G) be proportional to w_G(x_G) ∏ g_{K,G} over the components K with a port adjacent to G. Let ρ_K = f_K / ∏_G g_{K,G}, and C_K the maximum of ρ_K over those z_K with all factors g_{K,G} positive.

1. Each group samples x_G from q_G, independently.
2. Each component K accepts with probability ρ_K(z_K)/C_K; otherwise its vertices raise their flags.
3. Each accepting component samples its other vertices uniformly among the completions of z_K.

All steps use information within distance O(R).

*Exactness.* For q(x) = ∏_G q_G(x_G) > 0 the product q(x) ∏_K ρ_K/C_K is proportional to ∏_G w_G ∏_K f_K, the law of x under the uniform MIS. Where this law is positive, w_G > 0 and g_{K,G} ≥ f_K > 0, so q(x) > 0. Hence x, conditioned on acceptance, has the right law, and step 3 samples the exact conditional law.

*Failure probability.* Let osc_K be the difference between the maximum and the minimum of log ρ_K over those z_K with all g_{K,G} > 0. By Lemma 2.2, f_K > 0 on this set, and P(no flag) ≥ ∏_K exp(−osc_K). Fix K, let μ be the law of the port data proportional to f_K, and order the ports p_1, …, p_M. Since g_{K,G} is proportional to the marginal of μ on the ports of G, the chain rule gives log ρ_K(z) = const + Σ_j T_j with

T_j = log μ(z_j | A_j) − log μ(z_j | A_j^own),

where A_j is the data of p_1, …, p_{j−1} and A_j^own its part on ports of the same group as p_j. Pass from A_j^own to A_j by adding the other ports p one at a time. In a step from B to B with z_p added, μ(z_j | B) is a mixture of μ(z_j | B, y) over the values y of p that are feasible with B. So the step changes the logarithm by at most the largest d_H between the laws μ(· | B, y) over such y. By Lemma 2.2 every conditioning set used here is feasible together with z_j. The law of z_j is the image (A, B + C, B) of the vector of p_j, with K rooted at p_j. Changing y changes only the messages along the path from p to p_j, which has q* windows by Lemma 2.1. By Corollary 1.1 one step costs at most δ = log 2 · τ^{q*−1}. Therefore osc_K ≤ 2δ times the number of pairs of ports of K in different groups. There are at most n²/2 such pairs over all K, so P(some flag) ≤ 1 − exp(−n² δ) ≤ n² δ. ∎

## 3. Computing a decomposition

A set of *levels* is grouped as follows. The key of a level vertex z is (a, b), where a is its nearest proper level ancestor and b the child of a towards z; level vertices without a level ancestor in the same rooted tree form one top group. If consecutive levels along root paths are at least L apart, distinct groups are at distance at least L: a path between them passes through the key vertex of one of them, or joins a vertex to a level ancestor.

**Proposition 3.2 (rooted trees).** If every vertex knows its parent, a level set W with gaps of at least L along every root path, such that every vertex has an ancestor or itself in W within distance 16L, can be computed in O(L log* n) rounds.

*Proof.* For a rooted forest F with a proper 3-colouring define S(F) as the roots; the vertices of colour 2 whose parent is not a root and has colour 3, and whose grandparent does not have colour 1; and the vertices of colour 1 whose parent is neither a root nor of the previous kind. No vertex of S(F) has its parent in S(F), and every vertex has an ancestor or itself in S(F) within 4 steps; this is a finite case check ([`sim/sf_check.py`](sim/sf_check.py)). Let W_0 = V. For i ≥ 0 let H_i be the forest on W_i that joins a vertex to its nearest proper ancestor in W_i if that is within distance 2^{i+1}, colour it with 3 colours in O(log* n) virtual rounds [6], and let W_{i+1} = S(H_i). By induction, consecutive vertices of W_i on a root path are at least 2^i apart, and every vertex has an ancestor or itself in W_i within distance 8 · 2^i. Stop at the first i with 2^i ≥ L. Round i costs O(2^i log* n), which sums to O(L log* n). ∎

With the grouping above this gives (D1) and (D2) with R = O(L). Together with Theorem 2 and L = Θ(log n) it proves the theorem for rooted trees.

**Proposition 3.4 (oriented partitions).** Suppose there is a set C of cut vertices, pairwise at least 3L apart, and parent pointers on T − C such that every component of T − C is a tree oriented towards one root. Then a separated decomposition with parameters (L, O(L)) is computable in O(L log* n) further rounds.

*Proof.* Call a vertex eligible if its distance to C is more than L. Give each eligible vertex its nearest eligible proper ancestor as virtual parent. Along a root path the vertices within distance L of one cut vertex form a subpath of at most 2L + 1 vertices, and the subpaths of different cut vertices are neither overlapping nor adjacent. So a virtual edge has real length at most 2L + 2. Run the construction of Proposition 3.2 on this virtual forest, with distances measured in T in the definition of H_i and H_0 built in the same way. Roots of H_i are always selected, so level gaps are still at least L and every eligible vertex has a level ancestor or itself within 16L. An ineligible vertex has an eligible ancestor, or the root of its component of T − C, within distance 2L + 2. Hence consecutive levels are at most 34L apart, and every vertex is within 34L of a level ancestor or of that root.

Let W be the levels together with C, with levels grouped as above (one top group per component of T − C) and each cut vertex as a group of its own. Two level groups are at distance at least L: within one component of T − C by the argument above, and across components because the path passes a cut vertex. A level vertex is more than L from every cut vertex, and cut vertices are at least 3L apart. Group diameters are at most 68L and components of T − W have radius at most 34L. ∎

**Proposition 3.5 (unrooted trees).** A set C and pointers as in Proposition 3.4 can be computed on every tree in O(L log n · log* n) rounds.

*Proof.* Keep a virtual forest whose vertices are vertices of T and whose edges stand for paths of T of length less than 6L; at the start it is T. One iteration does the following in every component.

1. An isolated vertex becomes a root and leaves.
2. Every leaf points along its virtual edge, orienting all of the corresponding path, and leaves. In a component with two vertices only the one with the larger identifier does this.
3. Call a remaining vertex small if its virtual degree is at most 2. Each maximal connected set of small vertices is a path; let P be the corresponding path in T, extended along the virtual edges to its big neighbours.
   - Two big ends: if |P| < 6L, replace P by one virtual edge between them; otherwise cut P.
   - One big end: if |P| < 6L, orient P towards it; otherwise cut P, and the free end is the root of its segment.
   - No big end: if |P| < 6L, orient P towards one end, which becomes a root; otherwise cut P, and both ends are roots of their segments.

To cut P, choose cut vertices on it, at least 3L from both ends, with consecutive ones 3L to 12L apart and end segments of length at most 12L; this is a ruling set on a path, computable in O(L log* n) rounds [6]. An end segment points towards its end of P, and a segment between two cuts points towards its midpoint, which becomes a root.

*Rounds.* After step 2, a tree has fewer vertices of degree at least 3 than leaves. Only the former survive step 3, and all the latter are removed, so each component loses at least half of its vertices. Cutting only splits components. So there are O(log n) iterations of O(L log* n) rounds each.

*Orientation.* Every vertex of T ends as a cut vertex, a root, or with exactly one pointer along a tree edge, and every edge of T − C receives a pointer. Pointers go towards vertices that leave later or towards the root of a segment, so they form no cycle. Hence every component of T − C has exactly one root.

*Separation.* Cut vertices on one path are at least 3L apart. Take two cut on different paths, and let c be the one cut first (or either, if both are cut in the same iteration), on the path P. The other one does not lie inside P or in a part removed earlier, so the route from c to it leaves P through an end of P, at distance at least 3L. ∎

Propositions 3.4 and 3.5 with L = Θ(log n) and Theorem 2 give the theorem for unrooted trees in O(log² n · log* n) rounds. ∎

## Numerical checks

| Script in [`sim/`](sim/) | What it checks |
|---|---|
| `bern.py` | the exact integer certificate of Lemma 1 |
| `checks.py` | sharpness of Lemma 1, decay on 300 random spines, exactness of the sampler of Theorem 2 on 40 random trees with exact rationals |
| `checks2.py`, `lemma22.py` | Lemma 2.2 by brute force |
| `checks3.py` | the oscillation bound of Theorem 2 with interleaved groups of ports |
| `window.py`, `window5.py` | numerical search over windows; the regularity condition cannot be dropped |
| `pinssm.py`, `ssm_tv.py` | with pinned vertices next to a path, influence along it decays only slowly on examples of degree 3 |
| `sf_check.py` | the case check of Proposition 3.2 |
| `decomp.py` | Propositions 3.5 and 3.4 on hard tree families: separation, the pointer forest, the iteration bound |

`window.py` and `window5.py` need numpy and scipy, `bern.py` and `checks.py` need numpy. Run each from `sim/` with `python <script>`.

## Scope

- The results are proved on paper and are not formalized in Lean.
- Lemma 1 rests on an exact integer certificate ([`sim/bern.py`](sim/bern.py)).
- The bookkeeping of Proposition 3.5 is also confirmed by a simulation of the decomposition on hard tree families ([`sim/decomp.py`](sim/decomp.py)), with randomized level choices in place of the colouring step.
- Classical tools used: the Birkhoff–Hopf theorem and Cole–Vishkin colouring.
- The model is LOCAL with unbounded messages; nothing is claimed for CONGEST. The network is a tree.
- The failure flags are local; the zero-error form relies on [3, Theorem 6].

## References

1. V. Dani, F. Schager, T. de Vos. Optimal Distributed Exact Sampling of Colorings of Trees. arXiv:2612.40918, 2026.
2. W. Feng, Y. Sun, Y. Yin. What can be sampled locally? PODC 2017; Distributed Computing, 2020. arXiv:1702.00142.
3. X. Fu, Y. Jiang, Y. Yin. Perfect Simulation of Las Vegas Algorithms via Local Computation. ITCS 2026, LIPIcs.ITCS.2026.63.
4. G. Birkhoff. Extensions of Jentzsch's theorem. Transactions of the American Mathematical Society, 1957.
5. E. Hopf. An inequality for positive linear integral operators. Journal of Mathematics and Mechanics, 1963.
6. R. Cole, U. Vishkin. Deterministic coin tossing with applications to optimal parallel list ranking. Information and Control, 1986.

## Use of AI

The results, proofs and scripts were developed with Claude Opus 5.5 (Anthropic).
