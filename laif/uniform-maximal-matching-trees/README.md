# Exact uniform sampling of a maximal matching on trees in the LOCAL model

Posted 1 January 2027. Status: Proof.paper, with the proofs below, an exact integer certificate for the decay lemma and script checks in [`sim/`](sim/).

## Result

The network is an n-vertex tree T of any degree in the LOCAL model. The vertices know n and have unique identifiers from [n^{O(1)}]. A uniform maximal matching is a uniformly random edge set in which no two edges share a vertex and every other edge touches one of them. Each vertex outputs its matched edge, or none.

**Theorem (unrooted trees).** For every c > 0 there is a randomized LOCAL algorithm that runs for O(log² n · log* n) rounds and lets every vertex v output its matched edge (or none) and a flag F_v ∈ {0,1} such that P(some F_v = 1) ≤ n^{−c} and, conditioned on all flags being 0, the output is exactly a uniformly random maximal matching of T.

**Theorem (rooted trees).** If every vertex knows its parent, O(log n · log* n) rounds give the same guarantee.

**Corollary (zero error).** The flags can be removed with the perfect simulation of [3, Theorem 6], which has no degree assumption. Taking the success probability bound 1/2 there, the output is exactly a uniform maximal matching and, with probability at least 1 − ε, the algorithm terminates within the round bound above times Õ(log⁶ n · log⁶(1/ε)). This is polylog n rounds for ε = n^{−O(1)}.

The minimal vertex covers of a tree are exactly the complements of its maximal independent sets, so the result of [laif/uniform-mis-sampling-trees](../uniform-mis-sampling-trees/) for maximal independent sets gives the same bounds for uniform minimal vertex covers.

| Network, exact uniform maximal matching sampling, LOCAL | Previous best bound | Here |
|---|---|---|
| unrooted trees, any degree | no polylogarithmic bound, to our knowledge | O(log² n · log* n) with local failure flags; polylog n with zero error, implied by [3] |
| rooted trees, any degree | no polylogarithmic bound, to our knowledge | O(log n · log* n) with local failure flags |

**Background.** The general question of sampling solutions of locally checkable problems goes back to [2]. The question for maximal independent sets on trees is stated in [1, Section 1.2] and treated in [laif/uniform-mis-sampling-trees](../uniform-mis-sampling-trees/). This page uses the same framework. The maximal matchings of T are the maximal independent sets of its line graph, which is in general not a tree, so the matching problem is handled directly on T, with variables on the edges.

## 1. Tree recursion

Root T. For a vertex v with parent edge e = vp let the *message* of v be u_v = (y_v, x_v, z_v), where T_v is the subtree of v without e and

- y_v counts the edge sets of T_v that are valid if e is in the matching,
- x_v counts those valid if e is not in the matching and p is matched by another edge,
- z_v counts those valid if e is not in the matching and p is unmatched.

*Valid* means the matching condition at every vertex of T_v and maximality on every edge of T_v and on e. For children c_1, …, c_k with messages (y_i, x_i, z_i), and A_v = Σ_i y_i ∏_{j≠i} x_j,

y_v = ∏ x_i, x_v = A_v + ∏ z_i, z_v = A_v.

A leaf has message (1, 1, 0), and the number of maximal matchings of T is x_r at the root r.

A *pin* at a vertex v is a virtual child with one of the messages m = (1,0,0) (v is matched by an external edge), f = (0,1,1) (external edges are unused and impose nothing) or r = (0,1,0) (v must be matched inside), or a nonnegative combination of these. All of them satisfy z ≤ x.

**Invariant.** Every message of a vertex, pinned or not, satisfies z ≤ x and y ≥ x − z. Indeed x_v − z_v = ∏ z_i ≥ 0 and y_v − (x_v − z_v) = ∏ x_i − ∏ z_i ≥ 0, by induction from z_i ≤ x_i.

## 2. Decay lemma

Let v_0, v_1, … be a path, v_{i+1} a child of v_i. Call the other children of v_i, including its pins, its *side children* s, and put X = ∏ x_s. If X > 0, let σ = Σ y_s/x_s ≥ 0 and ρ = ∏ z_s/x_s ∈ [0,1]. Then u_{v_i} = X · N(σ, ρ) u_{v_{i+1}} with

N(σ, ρ) = [[0, 1, 0], [1, σ, ρ], [1, σ, 0]]

(rows and columns ordered y, x, z). If some x_s = 0, then u_{v_i} is a nonnegative multiple of [[0,0,0], [0,1,0], [0,1,0]] u_{v_{i+1}}, a map of rank one.

Call v_i *regular* if it carries no pin itself (pins elsewhere in its side subtrees are allowed). By the invariant, every side child then has y_s/x_s ≥ 1 − a_s with a_s = z_s/x_s ∈ [0,1], so σ ≥ Σ(1 − a_s) ≥ 1 − ∏ a_s. Hence at a regular vertex

ρ ∈ [0,1] and σ ≥ 1 − ρ.

Positive factors do not matter for what follows. In the coordinate τ ∈ [0,1) the matrices become

- any vertex, σ = τ/(1−τ): (1−τ)N = [[0, 1−τ, 0], [1−τ, τ, ρ(1−τ)], [1−τ, τ, 0]];
- regular vertex, σ = (1−ρ) + τ/(1−τ): (1−τ)N = [[0, 1−τ, 0], [1−τ, (1−ρ)(1−τ)+τ, ρ(1−τ)], [1−τ, (1−ρ)(1−τ)+τ, 0]].

At τ = 1 both are the rank-one matrix above, so these forms with ρ, τ ∈ [0,1] cover every case.

On the cone of nonnegative vectors, d_H(x, y) = log max(x_i/y_i) − log min(x_i/y_i) is the Hilbert metric (infinite if the supports differ), and Δ(P) = max log(P_ik P_jl / (P_il P_jk)), over the nonzero rows and columns, is the projective diameter of a nonnegative matrix P.

**Lemma 1.** Let P = M_0 M_1 M_2 M_3 M_4, where M_0 is a matrix of the first form and M_1, …, M_4 are of the regular form, all with ρ_i, τ_i ∈ [0,1]. Then P_ik P_jl ≤ 2 P_il P_jk for all i, j, k, l. Hence the block of P on its nonzero rows and columns is positive and Δ(P) ≤ log 2.

*Proof.* Every entry of P is multilinear in the ten variables (ρ_0, τ_0, …, ρ_4, τ_4), so each of the 36 polynomials 2 P_il P_jk − P_ik P_jl (i ≠ j, k ≠ l) has degree at most 2 in each variable. [`sim/bern.py`](sim/bern.py) expands each of them in the tensor Bernstein basis of degree (2, …, 2) on [0,1]^10 in exact integer arithmetic. All coefficients are nonnegative, so the polynomials are nonnegative on the closed cube. The cases i = j or k = l are clear. For positivity, suppose P_ik = 0 although row i and column k are nonzero. Pick l with P_il > 0 and j with P_jk > 0. Then P_jk P_il > 0 = 2 P_jl P_ik, against the inequality. ∎

The bound is sharp: for the bare path (σ = 0, ρ = 1), N^5 = [[2,1,1], [2,2,1], [1,1,1]] has Δ = log 2, while N^4 has infinite projective diameter. The regularity condition is needed: a path pinned by r at every vertex (σ = ρ = 0) has no decay.

**Corollary 1.1.** Let v_0, …, v_ℓ be a path in a tree with arbitrary pins that contains q ≥ 1 disjoint windows {s, …, s+4}, s + 4 < ℓ, such that v_{s+1}, …, v_{s+4} are regular. For any two feasible boundary conditions that differ only in the subtree of v_ℓ (away from v_0),

d_H(u_{v_0}, u'_{v_0}) ≤ log 2 · τ^{q−1}, where τ = tanh(log 2 / 4) = 3 − 2√2.

*Proof.* By the Birkhoff–Hopf theorem [4], [5], a nonnegative matrix P satisfies d_H(Px, Py) ≤ Δ(P) for all x, y ≥ 0 with Px, Py ≠ 0, and d_H(Px, Py) ≤ tanh(Δ(P)/4) d_H(x, y) when d_H(x, y) is finite. The window farthest from v_0 therefore brings the distance to at most log 2, and each further window multiplies it by at most τ, by Lemma 1. All other factors are nonnegative matrices, which do not expand d_H. ∎

## 3. Exact sampler from a separated decomposition

A *separated decomposition* with parameters (L, R) is a set W ⊆ V split into groups, such that (D1) every group has weak diameter at most R and every component K of T − W has radius at most R, and (D2) distinct groups are at distance at least L. A *port* is a vertex of a component K with a neighbour in W. If L ≥ 3, adjacent vertices of W lie in one group and every port is adjacent to exactly one group.

*Edge variables.* For a group G let E_G be the edges with an endpoint in G, and for a component K let E_K be the edges inside K. These sets partition the edges. Let x_G say which edges of E_G are in the matching.

*Port data.* For a port p let z_p be m if some edge from p to W is in the matching; else r if some neighbour of p in W is unmatched; else f. It is a function of x_G for the group G next to p.

*Factors.* Let w_G(x_G) indicate the matching condition at every vertex of G, at most one matching edge from each port to G, and maximality of every edge inside G. Let f_K(z_K) be the number of edge sets of E_K that satisfy the matching condition at every vertex of K (an m-port counts as matched and gets no edge of E_K), maximality on every edge of E_K (an m-port counts as matched), and match every r-port. The port data encodes maximality of the edges between W and K exactly, so the number of maximal matchings is Σ_x ∏_G w_G(x_G) ∏_K f_K(z_K(x)). The value f_K is given by the recursion of Section 1 on K with the port data as pins.

**Lemma 2.1.** Let L ≥ 8. Every path in K between ports adjacent to different groups contains at least L − 3 consecutive vertices that are not ports. These are regular when the pins sit on ports, so the path has at least q* = ⌊(L − 3)/5⌋ disjoint windows as in Corollary 1.1, in either direction.

*Proof.* Among the ports on the path, take consecutive ones, at positions a < b, that are adjacent to different groups. Their neighbours in W are at least L and at most (b − a) + 2 apart, so b − a − 1 ≥ L − 3. ∎

**Lemma 2.2.** Let ports of K adjacent to different groups be at distance at least 3. Suppose that for every group G the partial port data z_{K,G} on some of the ports adjacent to G extends to a valid configuration of K. Then all these partial data extend simultaneously.

*Proof.* Fix a witness matching M^G of E_K for each G. Let Q be the set of ports pinned to m. For every port p pinned to r let e_p be its edge in M^G, and let I be the set of these edges. Within one group, I is part of M^G, so it is a matching with no edge at an m-port of that group. Across groups, two edges e_p, e_{p'} with a common vertex would give distance(p, p') ≤ 2, and an edge e_p at an m-port q of another group would give distance(p, q) ≤ 1. Hence I is a matching of K − Q. Extend it to a maximal matching J of K − Q, keep the pinned data and set every other port to f. The matching condition holds, the r-ports are matched by their edges e_p, every edge of K with an end in Q is covered by that m-port, and every other edge of K is covered by maximality of J. ∎

**Theorem 2.** Let every vertex know a separated decomposition with parameters (L, R) and L ≥ 8. There is an O(R)-round LOCAL algorithm in which every vertex outputs its matched edge (or none) and a flag F_v such that, conditioned on no flag, the output is exactly a uniform maximal matching, and P(some F_v = 1) ≤ n² log 2 · τ^{q*−1}.

In particular L = ⌈5(c+2) ln n / ln(1/τ)⌉ + 12 = O(log n) gives failure probability at most n^{−c}.

*Algorithm.* Let g_{K,G}(z_{K,G}) be the sum of f_K(z_K) over the data of the ports of K that are not adjacent to G. Let q_G(x_G) be proportional to w_G(x_G) ∏ g_{K,G} over the components K with a port adjacent to G. Let ρ_K = f_K / ∏_G g_{K,G}, and C_K the maximum of ρ_K over those z_K with all factors g_{K,G} positive.

1. Each group samples x_G from q_G, independently.
2. Each component K accepts with probability ρ_K(z_K)/C_K; otherwise its vertices raise their flags.
3. Each accepting component samples E_K uniformly among the completions of z_K.

All steps use information within distance O(R), and every edge is decided in exactly one place.

*Exactness.* For q(x) = ∏_G q_G(x_G) > 0 the product q(x) ∏_K ρ_K/C_K is proportional to ∏_G w_G ∏_K f_K, the law of x under the uniform maximal matching. Where this law is positive, w_G > 0 and g_{K,G} ≥ f_K > 0, so q(x) > 0. Hence x, conditioned on acceptance, has the right law, and step 3 samples the exact conditional law.

*Failure probability.* Let osc_K be the difference between the maximum and the minimum of log ρ_K over those z_K with all g_{K,G} > 0. By Lemma 2.2, f_K > 0 on this set, and P(no flag) ≥ ∏_K exp(−osc_K). Fix K, let μ be the law of the port data proportional to f_K, and order the ports p_1, …, p_M. Since g_{K,G} is proportional to the marginal of μ on the ports of G, the chain rule gives log ρ_K(z) = const + Σ_j T_j with

T_j = log μ(z_j | A_j) − log μ(z_j | A_j^own),

where A_j is the data of p_1, …, p_{j−1} and A_j^own its part on ports of the same group as p_j. Pass from A_j^own to A_j by adding the other ports p one at a time. In a step from B to B with z_p added, μ(z_j | B) is a mixture of μ(z_j | B, y) over the values y of p that are feasible with B. So the step changes the logarithm by at most the largest d_H between the laws μ(· | B, y) over such y. By Lemma 2.2 every conditioning set used here is feasible together with z_j. Root K at p_j. The law of z_j, with values m, f, r, is proportional to the message (y, x, z) of p_j, where ports with known data carry that pin and the other ports carry the pin m + f + r = (1,2,1). Changing y changes only the messages along the path from p to p_j, which has q* windows by Lemma 2.1. By Corollary 1.1 one step costs at most δ = log 2 · τ^{q*−1}. Therefore osc_K ≤ 2δ times the number of pairs of ports of K in different groups. There are at most n²/2 such pairs over all K, so P(some flag) ≤ 1 − exp(−n² δ) ≤ n² δ. ∎

## 4. Decompositions and proof of the theorems

The decompositions of [laif/uniform-mis-sampling-trees](../uniform-mis-sampling-trees/), Propositions 3.2, 3.4 and 3.5, do not depend on the problem and apply unchanged. They give a separated decomposition with parameters (L, O(L)) in O(L log* n) rounds on rooted trees and in O(L log n · log* n) rounds on unrooted trees. With L = Θ(log n) and Theorem 2 this proves both theorems. ∎

## Numerical checks

| Script in [`sim/`](sim/) | What it checks |
|---|---|
| `bern.py` | the exact integer certificate of Lemma 1 |
| `bern_bigint.py` | the same certificate with arbitrary precision integers, and the inequality at random rational points |
| `checks.py` | the recursion against enumeration, sharpness of Lemma 1, decay on random spines, exactness of the sampler of Theorem 2 with exact rationals |
| `checks2.py` | pins as gadgets, the spine matrix, the product form over random decompositions, Lemma 2.2 |
| `lemma22.py` | Lemma 2.2 by brute force; separation 2 is not enough |
| `checks3.py` | the oscillation bound of Theorem 2 with interleaved groups of ports |
| `window.py` | numerical search over windows of length 3 to 6 |

The scripts need numpy. Run each from `sim/` with `python <script>`.

## Scope

- The results are proved on paper and are not formalized in Lean.
- Lemma 1 rests on an exact integer certificate ([`sim/bern.py`](sim/bern.py)).
- The decompositions, including the one for unrooted trees, are taken from [laif/uniform-mis-sampling-trees](../uniform-mis-sampling-trees/).
- Classical tools used: the Birkhoff–Hopf theorem and Cole–Vishkin colouring [6].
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
