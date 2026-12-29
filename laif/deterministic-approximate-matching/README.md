# Deterministic approximate maximum matching in O(log n) rounds for fixed ε

Posted 29 Dec 2026. Status: Proof.paper, with the proof below and a script check of the weighted step in [`sim/`](sim/).

## Result

The model is deterministic LOCAL. The network is an n-node graph G with unique O(log n)-bit identifiers, and the nodes know n or a polynomial upper bound on it. Rounds are synchronous, messages are unbounded, and the nodes do not need to know the maximum degree Δ. ν(G) is the size of a maximum matching, and an α-approximation is a matching of size at least ν(G)/α, or of weight at least OPT_w(G)/α in the weighted case.

**Theorem 1.** For every ε ∈ (0, 1/2) there is a deterministic LOCAL algorithm that computes a (1 + ε)-approximate maximum cardinality matching in O(poly(1/ε) · log n) rounds.

**Theorem 2.** For every ε ∈ (0, 1/2] there is a deterministic LOCAL algorithm that computes a (2 + ε)-approximate maximum weight matching, for nonnegative edge weights, in O(log(1/ε) · log n) rounds. The bound does not depend on the range of the weights.

Both follow from the constant approximation in O(log n) rounds of [1], combined with known reductions: the approximation booster of [2] for Theorem 1, and the weight-class and gain reductions of [3, Appendix B], [4] for Theorem 2. The theorems are not stated in [1] or [3] in this form; the pipeline is described in [3, Section 3.5]. Theorem 1 uses [2, Theorem 6.1] with its repeat-until loops replaced by loops of fixed length, as stated in [2, Section 6]; the same pipeline of [3] also uses this replacement.

| Problem, deterministic LOCAL | Previous best bound | Here |
|---|---|---|
| (1 + ε)-approximate maximum matching | Õ_ε(min{(log n)^{6/5}, (log Δ)^{3/2} (log log Δ)² + √(log Δ) log* n}) [3] | O(poly(1/ε) · log n), implied by [1], [2] |
| (2 + ε)-approximate maximum weight matching | O(log(1/ε) · min{(log n)^{6/5} (log log n)^C, (log Δ)^{3/2} (log log Δ)² + √(log Δ) log* n}) [3] | O(log(1/ε) · log n), implied by [1], [3] |
| constant-approximate maximum matching | O(log n) [1] | |

The new bounds are smaller than those of [3] when the maximum degree is large, roughly when log Δ is at least (log n)^{2/3}; for smaller Δ the degree-based bounds of [3] are smaller. Together the two give the minimum of both (the degree-based bounds of [3] use a known constant-factor bound on Δ).

Any constant approximation of maximum matching needs Ω(min{log Δ/log log Δ, √(log n/log log n)}) rounds, even with randomness [5].

## Proof of Theorem 1

**Booster** ([2, Theorem 6.1]). Let ε ∈ (0, 1/2). Assume access to (i) an algorithm A_matching that computes a c-approximate maximum matching, c = O(1), in time T_matching; (ii) a traversal of all edges in time T_traverse; (iii) and (iv) algorithms that propagate an update of size poly(1/ε) through, and aggregate, every part of a partition of G into disjoint connected parts of size poly(1/ε), in parallel over the parts, in times T_propagate and T_aggregate; (v) poly(1/ε) words of storage per node and matched edge. Then a (1 + 2ε)-approximate maximum matching of G is computed in time O((T_matching + T_traverse + T_propagate + T_aggregate) · poly(1/ε)).

**Instantiation in LOCAL.** Items (ii) and (v) are free in LOCAL. For (iii) and (iv), a connected part with at most s = poly(1/ε) nodes has diameter less than s in G, so all its nodes learn the whole part in s rounds; this gives T_propagate, T_aggregate = O(poly(1/ε)).

For (i), the booster calls A_matching once on G, for an initial constant-approximate matching [2, Section 6.1], and otherwise only on auxiliary graphs H of two kinds [2, Sections 6.6.1 and 6.7.1]:

- the nodes of H are free nodes, or free nodes and matched edges that lie in no structure;
- each free node α owns its structure S_α, a connected set of at most poly(1/ε) nodes of G that contains α, and the structures are pairwise disjoint; each matched edge owns its two endpoints;
- an edge of H joins two owners only if some edge g of G joins their owned sets, and whether it does is decided from the states of the two owned sets and g. In the second kind, H may have self-loops; every node with a self-loop is removed, and A_matching runs on the induced subgraph of the remaining nodes [2, Algorithm 7].

Give every node of H a designated node of G: α itself for a free node, and the endpoint with the smaller identifier for a matched edge. A free node is unmatched and matched edges are disjoint, so designated nodes are distinct and H gets distinct identifiers from G, with at most n nodes. One round of A_matching on H is simulated in G as follows: the designated node broadcasts its message through its owned set, each node of the set sends it over its edges of G, and the replies are gathered back. An owned set has diameter at most poly(1/ε), so this takes poly(1/ε) rounds. Each node of an owned set knows the whole set after the aggregation, and one exchange over each incident edge g of G tells it the state of the set on the other side, so it decides which incident edges of G realize edges of H, and whether its owner has a self-loop. Parallel edges of H are merged, and the realizing edge g (with the recorded arc) is the one with the lexicographically smallest pair of identifiers, so both sides agree on it.

Now take for A_matching the algorithm of [1, Theorem 1.1], which computes a matching of size at least ν/12 in O(log n) rounds on simple graphs whose nodes have unique O(log n)-bit identifiers and know a polynomial upper bound on the number of nodes. H is simple after the merging, has at most n nodes with identifiers from G, and n is a valid upper bound, so the algorithm runs on H with parameter n in O(log n) rounds of H, that is, T_matching = O(poly(1/ε) · log n) rounds of G. The booster with ε/2 in place of ε gives a (1 + ε)-approximation in

O((poly(1/ε) · log n + poly(1/ε)) · poly(1/ε)) = O(poly(1/ε) · log n)

rounds. ∎

## Proof of Theorem 2

This is the argument of [3, Appendix B] with the oracle of [1], whose factor 12 replaces the factor two used there.

**Weight classes.** Discard edges of weight zero. Let ŵ_e = 5^i for 5^i ≤ w_e < 5^{i+1}, and let G_i be the subgraph of edges with ŵ_e = 5^i. Run [1, Theorem 1.1] on all G_i at once (messages are bundled in LOCAL) and get matchings M_i with |M_i| ≥ ν(G_i)/12. Let J be their union, and keep an edge of J if no J-edge of a higher class touches it. The kept set M is a matching.

Charge each discarded edge of J to an incident J-edge of a higher class. An edge of class i receives at most one charge per lower class at each endpoint, of total rounded weight at most 2 Σ_{j<i} 5^j ≤ 5^i/2. Hence ŵ(J \ M) ≤ ŵ(J)/2. For a maximum weight matching M*, ŵ(J) = Σ_i 5^i |M_i| ≥ (1/12) Σ_i 5^i ν(G_i) ≥ ŵ(M*)/12 ≥ w(M*)/60. So

w(M) ≥ ŵ(M) ≥ ŵ(J)/2 ≥ OPT_w(G)/120,

in O(log n) rounds.

**Gains.** Start with M_0 = ∅. Given M_t, give each edge the gain g_t(e) = max{0, w_e − Σ_{f ∈ M_t, f ∩ e ≠ ∅} w_f}, apply the weight-class step to the gains on the edges of positive gain, call the output A_t, and let M_{t+1} be M_t with A_t inserted and the edges of M_t that touch A_t removed. Each removed edge is subtracted in the gain of some edge of A_t, so w(M_{t+1}) − w(M_t) ≥ g_t(A_t). Each edge of M_t touches at most two edges of M*, so g_t(M*) ≥ OPT_w(G) − 2w(M_t), and the weight-class step gives g_t(A_t) ≥ g_t(M*)/120. With u_t = OPT_w(G)/2 − w(M_t) this reads u_{t+1} ≤ (1 − 1/60) u_t, so

w(M_t) ≥ (OPT_w(G)/2) · (1 − (59/60)^t).

For t = ⌈60 ln((2 + ε)/ε)⌉ = O(log(1/ε)) this is at least OPT_w(G)/(2 + ε). Each step takes O(log n) rounds for the weight classes and O(1) rounds for the gains and the update. ∎

## Numerical checks

[`sim/weighted.py`](sim/weighted.py) runs the weight-class step and the gain steps of Theorem 2 on 400 random weighted graphs with up to 8 nodes. In every weight class, the oracle returns the worst matching that meets its factor-12 guarantee: among all matchings with at least ν/12 edges, the one of least true weight. On graphs this small the guarantee asks for a single edge, so the script tests the charging and gain arithmetic rather than the size of the factor. It asserts that the class step gives weight at least OPT/120, that w(M_t) ≥ (OPT/2)(1 − (59/60)^t) for t ≤ 7, and that t = ⌈60 ln((2 + ε)/ε)⌉ suffices. Run it with `python sim/weighted.py` (networkx).

## Scope

- Both theorems are in the deterministic LOCAL model with unbounded messages; nothing is claimed for CONGEST.
- Cited and not proved here: [1, Theorem 1.1], [2, Theorem 6.1] with the form of its auxiliary graphs [2, Sections 6.6.1 and 6.7.1] and with its repeat-until loops replaced by loops of fixed length, as stated after the list of requirements in [2, Section 6], and the reductions of [3, Appendix B], [4], whose steps are written out above.
- The dependence on ε in Theorem 1 is the polynomial of [2].
- Not formalized in Lean.

## References

1. Y. Bourreau, S. Brandt. Logarithmic-Time Deterministic Distributed Maximum Matching Approximation. arXiv:2612.31829, 2026.
2. M. Fischer, S. Mitrović, J. Uitto. Deterministic (1+ε)-approximate maximum matching with poly(1/ε) passes in the semi-streaming model and beyond. STOC 2022, arXiv:2106.04179.
3. M. Ghaffari, C. Grunau. Faster Deterministic Distributed Matching: Breaking the Log-Squared Barrier. arXiv:2612.31570, 2026.
4. Z. Lotker, B. Patt-Shamir, S. Pettie. Improved distributed approximate matching. Journal of the ACM 62(5), 2015.
5. F. Kuhn, T. Moscibroda, R. Wattenhofer. Local computation: lower and upper bounds. Journal of the ACM 63(2), 2016.

