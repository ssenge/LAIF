# Polylogarithmic approximation of the minimum weight cycle in directed networks

Posted 10 Dec 2026. Status: Claim, with the proofs below; the cycle extraction behind ĝ ≥ OPT, the survival inequalities of Theorem 3, the covering and conditioning steps of one iteration of Theorem 4 and the bound of the planar estimate in Lean, see [Lean](#lean).

## Result

The model is CONGEST: synchronous rounds, messages of O(log n) bits on every edge in both directions, unbounded local computation. The input is a directed graph G with n vertices and positive integer edge weights bounded by a polynomial in n (unweighted graphs have all weights 1). The communication network is the underlying undirected graph, with hop diameter D. OPT is the minimum weight of a directed cycle (OPT = ∞ if G is acyclic).

**Theorem 1.** There is a randomized algorithm that, with high probability, lets every vertex learn a value ĝ with OPT ≤ ĝ ≤ O(log² n) · OPT, in Õ(√n + D + n^{2/5+o(1)} D^{2/5}) rounds. The bound ĝ ≥ OPT holds whenever the shortest path computations are correct, which is the case with high probability.

For D ≤ n^{1/4} the round bound is n^{1/2+o(1)}. In directed networks, a lower bound of Ω̃(√n) rounds holds for every approximation ratio [2, 4]. The previous best bound is a 2-approximation for unweighted and a (2 + ε)-approximation for weighted graphs, both in Õ(n^{2/3} + D) rounds [3], and a (k + 1 − ε)-approximation needs Ω̃(n^{(k+1)/(2k+1)}) rounds for every integer k ≥ 1, assuming the girth conjecture of Erdős [4]. To our knowledge no directed bound below n^{2/3} rounds was known for any approximation ratio.

**Theorem 3 (tradeoff).** For every real k ≥ 1 there is a randomized algorithm that, with high probability, lets every vertex learn a value ĝ with OPT ≤ ĝ ≤ O(k log n) · OPT, in Õ(n^{1/k} · (√n + D + n^{2/5+o(1)} D^{2/5})) rounds.

For k = log n this is Theorem 1. For k = log^δ n with a constant δ ∈ (0, 1), the factor n^{1/k} is n^{o(1)}, so an O(log^{1+δ} n)-approximation takes n^{1/2+o(1)} rounds for D ≤ n^{1/4}. For a constant k the ratio is O(log n) in Õ(n^{1/2+1/k}) rounds for D ≤ n^{1/4}.

**Theorem 4 (sharper tradeoff).** For every real k with 1 ≤ k ≤ log n there is a randomized algorithm that, with high probability, lets every vertex learn a value ĝ with OPT ≤ ĝ ≤ O(k log log n) · OPT, in Õ(n^{1/k} · (√n + D + n^{2/5+o(1)} D^{2/5})) rounds. In particular, for k = log n, an O(log n log log n)-approximation takes Õ(√n + D + n^{2/5+o(1)} D^{2/5}) rounds.

This improves the ratios of Theorems 1 and 3 by a factor log n / log log n at the same round bounds. The ratio O(k log log n) is the one of the best known centralized tradeoff for directed graphs, in Õ(m^{1+1/k}) time [10].

**Theorem 2 (planar networks).** On directed planar networks, with the rotation lists of the embedding as input and arc lengths that are positive integers bounded by a polynomial in n, every vertex can learn a value ĝ with OPT ≤ ĝ ≤ (1 + ε) · OPT in Õ(D/ε) rounds, for every ε ≤ 1 bounded below by an inverse polynomial in n. The algorithm is deterministic, relative to the three cited results under which the distance labels of [5] are proved (realization, distance labels, face identifiers). The labels are those of the Label Hypothesis of [5], modelled on the labels with which (1 + ε)-approximate single source shortest paths on directed planar networks are computed in Õ(D) rounds in [7]. Messages have polylogarithmically many bits. The previous best bound computes the exact value in Õ(D²) rounds with high probability [6, Lemma 4].

## Tool: directed low-diameter decompositions

The algorithm runs the directed low-diameter decomposition LowDiameterDecomposition(G, d) of [1] (Lemma 4 and Algorithm 1 there). It returns a set E_rem of edges such that

1. every strongly connected component of G \ E_rem has weak diameter at most d in G, and
2. every edge e lies in E_rem with probability O(w(e) log² n / d + n^(−18)).

In CONGEST it takes Õ(1) calls to single source shortest paths with a virtual source [1, Corollary 27], each in Õ(√n + D + n^{2/5+o(1)} D^{2/5}) rounds [1, Theorem 26], so Õ(√n + D + n^{2/5+o(1)} D^{2/5}) rounds in total [1, Corollary 28].

The algorithm uses one fact from the proof of property 1 in [1]. Every recursive instance works on an induced subgraph H of G. It either returns after Case 1 with recursive calls (lines 13 to 16), or removes all edges of H (line 19), or returns after Case 2 (lines 20 to 22), its third case, which recurses on A_in and A_out \ A_in. In the third case it has picked a vertex u and computed, by one shortest path call in each direction, the balls Ball_in(u, d/2) and Ball_out(u, d/2) in H, and the vertices that are not passed to a recursive call all lie in both balls (the test of line 18). So every vertex x of such an instance knows dist_H(u, x) and dist_H(x, u).

In the CONGEST implementation of [1], each instance samples exactly ⌈c log n⌉ vertices, and the whole algorithm outputs E_rem = E when this fails. We let instances with at most ⌈c log n⌉ vertices take all their vertices as the sample instead, which keeps properties 1 and 2.

## Algorithm

For each guess g = 2^i, i = 0, 1, …, O(log n), and each of O(log n) independent repetitions:

1. Run LowDiameterDecomposition(G, d) with d = c · g · log² n, for a large constant c.
2. In every instance that ends in its third case, with centre u, every vertex x ≠ u in Ball_in(u, d/2) ∩ Ball_out(u, d/2) proposes dist_H(u, x) + dist_H(x, u).

Finally the network computes the minimum ĝ of all proposals (∞ if there are none) by aggregation over a BFS tree in O(D) rounds, and every vertex learns it.

## Proof of Theorem 1

**ĝ ≥ OPT.** Assume the shortest path computations are correct. A proposal is the weight of a closed walk from u to x and back in H ⊆ G. Since x ≠ u the walk has at least one edge, and a closed directed walk with non-negative weights contains a directed cycle of at most its weight.

**ĝ ≤ O(log² n) · OPT.** Let C be a cycle of weight OPT and take the guess g with OPT ≤ g < 2 OPT. By property 2 and a union bound over the at most n edges of C, the probability that some edge of C lies in E_rem is O(OPT log² n / d) + n^(−17), which is at most 1/2 for c large. If no edge of C is removed, C lies in one strongly connected component K of G \ E_rem with at least two vertices. Recursive calls keep K inside one instance, and an instance that removes all its edges leaves only single vertices, so K ends in an instance in the third case, with centre u, and K lies in both balls of u. A vertex x ≠ u of K proposes at most d/2 + d/2 = d = O(log² n) · OPT. With O(log n) repetitions this happens for at least one repetition with high probability.

**Rounds.** There are O(log² n) runs of the decomposition. In each, the balls of step 2 are the ones the decomposition computes itself, and the case of an instance is one aggregate per instance. This gives Õ(√n + D + n^{2/5+o(1)} D^{2/5}) rounds in total.

## Proof of Theorem 3

The algorithm is the one of Theorem 1 with d = c · k · g · log n and N = ⌈4 n^{1/k} ln n⌉ repetitions for each guess g. The bound ĝ ≥ OPT is shown as before, and so is the step from a cycle C of weight OPT with no removed edge to a proposal of at most d. It remains to show that, for the guess g with OPT ≤ g < 2 OPT, one run removes no edge of C with probability at least n^{−1/k}/4. Then some run of the N succeeds with probability at least 1 − 1/n.

Write ℓ = OPT ≥ 1 and p = c₀ log n / d, where c₀ is the constant of the radius distribution in [1, Algorithm 2] and n is the global number of vertices [1, Remark 16]; p ≤ 1/2 for c large. Every instance makes at most two calls of FindBalancedSet [1, Algorithm 2], one with in-balls and one with out-balls, with fresh randomness, and removes only the edges entering the in-set A_in and leaving the out-set A_out (lines 11 and 12 of [1, Algorithm 1]), or all its edges (line 19), which happens with probability at most n^{−9} [1, Claim 19]. Children have at most 0.9 times as many vertices as their parent with probability at least 1 − n^{−9} [1, Claim 18], so C meets at most 2L calls, with L = O(log n).

**One call.** Take the call with in-balls in an instance H that contains C; the out case is symmetric. Its centres v_1, v_2, … come in a fixed order, with independent radii d_j from the geometric distribution with parameter p conditioned on being at most t = ⌊d/4⌋ [1, Definition 21], and A is the union of the balls Ball_in(v_j, d_j) for j up to some index k. Let I be the first index whose ball meets C, and a = min over x ∈ C of dist_H(x, v_I). Walking along C shows dist_H(x, v_I) ≤ a + ℓ for every x ∈ C. If I > k, C does not meet A. If d_I ≥ a + ℓ, C lies inside the ball of v_I, so inside A or outside A. In both cases no edge of C enters A. The event I = i depends on d_1, …, d_{i−1} only through the balls before i, and on d_i only through d_i ≥ a. So, given I = i, the radius d_i reaches a + ℓ with probability at least (1 − p)^ℓ − (1 − p)^{t+1−a} (Lean: `tail_ratio_ge`). When a < d/8 the second term is at most n^{−c₀/8}; the event I = i with a ≥ d/8 needs d_i ≥ d/8, which has probability at most n^{−9} [1, proof of Lemma 23]. Summing over the at most n centres, the call removes no edge of C with probability at least (1 − p)^ℓ − ε with ε = 2n^{−8}, for c₀ ≥ 72.

**All calls.** With m = 2L calls and the failure events above, C survives with probability at least ((1 − p)^ℓ − ε)^m − 2L · n^{−9} ≥ exp(−2pℓm) − mε − 2L · n^{−9} (Lean: `survival_lower`). Here 2pℓm = 4c₀ L ℓ log n / d ≤ ln n / k once c ≥ 4c₀ L / ln n, which is a constant since L = O(log n) and ℓ ≤ g. So the probability is at least n^{−1/k} − O(n^{−7} log n) ≥ n^{−1/k}/4 for k ≥ 1 and n large. If C survives, its vertices stay together in one instance at every level: a closed walk with no edge entering a set lies inside or outside it (Lean: `closed_not_cut`), and the same holds for edges leaving a set, by `closed_not_cut` for its complement.

**Rounds.** Each run takes Õ(√n + D + n^{2/5+o(1)} D^{2/5}) rounds as in Theorem 1, and there are O(log n) guesses with N runs each, run one after another.

## Proof of Theorem 4

**Decomposition.** We use the directed low-diameter decomposition of [8] in the form of [9, Algorithm 3], without the vertex marks, with diameter parameter Δ = c · k · g · log log n for a guess g and a large constant c. Its iterations i = 1, …, L, with L = ⌈log log m⌉, sample a set S_i of centres from the remaining vertices U and carve balls of radius in the window (a_i, a_{i−1}] of width W_i = Δ/16 · max(1/L, 2^{−i}). In [8, 9] the centres are processed in random order with a common radius. We process them simultaneously instead. In an iteration with out-balls, every centre v draws its own radius R_v = a_i + δ_v, where δ_v is geometric with parameter p_i per unit of a fine grid (ties have probability at most (nΔ)^{−c}), conditioned on δ_v < W_i − 2g, with p_i (W_i − 4g) = ln(K_i / η), η = g/Δ, and K_i = O(2^{2^i} log(nΔ)) a bound on |S_i| that holds with high probability. A vertex x ∈ U is covered if R_v − dist(v, x) ≥ 0 for some v ∈ S_i, and joins the centre that maximizes this value. Each cluster becomes a recursive instance, split into its weak components, and all edges between different instances are removed. Iterations with in-balls are symmetric.

**What stays from [8, 9].** The volume bound for the remaining vertices [9, Lemma 5.2], from [8, Lemma 5], only uses that S_i is sampled from U at the start of the iteration and that every radius is at least a_i. Every cluster lies in the ball of radius a_{i−1} around its centre, a vertex of U at the start of the iteration, so the recursive instances shrink as in [9, proof of Lemma 5.5]. Removing more edges only refines the clustering, so every strongly connected component that remains lies in a final region B_in(s, r) ∩ B_out(t, r) of [9, Algorithm 3, step 8(a)], with s, t in that instance, dist(s, t) ≤ Δ/4 and r ≤ Δ/4. All events that hold with high probability are taken with respect to the global n and Δ.

**One iteration keeps a cycle.** Let C be a cycle of weight ℓ ≤ g that lies in U. For a centre v let b_v be the smallest distance from v to a vertex of C; walking along C shows that every vertex x of C has b_v ≤ dist(v, x) ≤ b_v + ℓ. Only centres with b_v ≤ a_{i−1} can cover a vertex of C. Let Y_v = R_v − b_v. If every Y_v is negative, no vertex of C is covered (Lean: `none_covered`). If the largest Y_v is at least ℓ and exceeds every other one by more than ℓ, every vertex of C is covered and joins the same centre (Lean: `winner_unique`). Without the condition δ_v < W_i − 2g, the geometric distribution forgets the past: given the other radii and that v has the largest value, the excess of Y_v over the threshold is again geometric, so it is more than ℓ (by at least one grid unit), and C stays in one piece, with probability at least (1 − p_i)^{ℓ+1} minus the probability of a tie on the grid, where ℓ + 1 means ℓ plus one grid unit. The condition is an event E with Pr[not E] ≤ K_i (1 − p_i)^{W_i − 2g} ≤ η e^{−2 p_i g} ≤ η (1 − p_i)^ℓ (as p_i ≤ 1/2 per grid unit and ℓ ≤ g; Lean: `exp_neg_two_mul_le`), and conditioning on E lowers the probability by at most Pr[not E] (Lean: `cond_ge_sub`). So one iteration keeps C with probability at least (1 − p_i)^{ℓ+1} (1 − η) − (nΔ)^{−c}.

**All iterations.** Since 1/W_i ≤ 32 min(L, 2^i)/Δ and ln(K_i/η) = O(2^i + log log(nΔ)), the cost ℓ p_i + 2η of one iteration is O(ℓ/Δ · 2^i · log log(nΔ)), the per-iteration bound in [9, Lemma 5.4]. The steps with both heavy kinds of vertices use one common uniform radius in a window of width at least Δ/16 and keep C with probability at least 1 − 16ℓ/Δ. The recursion in the proof of [9, Lemma 5.5] then gives that no edge of C is removed with probability at least exp(−O(ℓ/Δ · log n · log log(nΔ))) − O(n^{−2}). For c large this is at least n^{−1/k}/2 when ℓ = OPT ≤ g. A cycle that is never cut lies in a final region with at least two vertices.

**Algorithm and bound.** For each guess g = 2^i and each of ⌈4 n^{1/k} ln n⌉ repetitions, run the decomposition; in every final region, every vertex x ≠ s proposes dist(t, x) + dist(x, s) + dist(s, t), the weight of a closed walk with at least one arc, at most Δ/4 + Δ/4 + Δ/4. The minimum over all proposals is ĝ. As in Theorem 1, ĝ ≥ OPT, and for the guess with OPT ≤ g < 2 OPT some repetition gives ĝ ≤ 3Δ/4 = O(k log log n) · OPT with high probability.

**Rounds.** All children of an instance are started after its L iterations, so the instances at one recursion depth are vertex-disjoint, and the depth is capped at c log n. Every step is a shortest path computation with a virtual source on disjoint instances or an aggregate per instance, as in [1, Corollary 27]: the labelling of heavy and light vertices by O(log n) sampled sources per instance, one computation per iteration, the choice of s and t by a computation from all in-heavy vertices and one to t, and the centre of each covered vertex by part-wise aggregation along tight edges. This gives O(log² n) shortest path computations per run.

## Proof of Theorem 2

The labels of [5] are computed in Õ(D/ε) rounds for accuracy 1/e with e = ⌈1/ε⌉. Every vertex z gets a chain of O(log n) bags, and for each bag up to Õ(D) hubs h, with values to(z, h) and from(h, z). These values are never below the distances d(z, h) and d(h, z), and at most 1 + 1/e times certain distances inside the bag. For a source v and a target z, the minimum of to(v, h) + from(h, z) over the bags on both chains and their hubs lies between d(v, z) and (1 + 1/e) · d(v, z) [5, Lemma V along chains].

The model of [5] gives every edge a length in each direction. An arc that exists in one direction only gets the length M = 2nW + 1 in the other, where W is the largest arc length. Every closed walk that uses such an arc weighs more than 2nW, while a directed cycle weighs at most nW.

1. Every vertex v sends its label to each neighbour u. A label has Õ(D) words of polylogarithmic size, so this takes Õ(D) rounds, on all edges at once.
2. Every vertex u computes, for each arc (u, v), the value ℓ(u, v) + q(v, u), where q(v, u) is the minimum above with source v and target u.
3. The network computes the minimum ĝ of these values over all arcs in O(D) rounds. If ĝ ≥ M, there is no directed cycle, and every vertex sets ĝ = ∞.

The minimum over arcs (u, v) of ℓ(u, v) + d(v, u) is the weight of a lightest closed walk with at least one arc, which is OPT, or more than 2nW if there is no directed cycle. Replacing d(v, u) by q(v, u) gives a value between this minimum and (1 + ε) times it. Since ε ≤ 1, ĝ ≤ 2nW < M whenever a directed cycle exists, and ĝ ≥ M otherwise, so the output is correct in both cases.

## Lean


[`lean/DirMWC.lean`](lean/DirMWC.lean), Lean 4 with Mathlib, standard axioms only ([`lean/axioms.txt`](lean/axioms.txt)). A walk is a list of vertices in which consecutive vertices are joined by an arc (`List.IsChain Adj`), and its weight `wt w` is the sum of the natural number weights w(a, b) of its arcs. A closed walk is such a list with at least two entries whose first and last entries agree; a cycle is a closed walk whose entries, apart from the last one, are distinct.

- `exists_cycle_wt_le`. Every closed walk contains, as a contiguous piece, a cycle of at most its weight.
- `proposal_ge_cycle`. For walks u :: p ++ [x] and x :: q ++ [u] (each has at least one arc by its form), there is a cycle of weight at most the sum of their weights. Once dist_H(u, x) and dist_H(x, u) are realized by such walks, this gives ĝ ≥ OPT for one proposal.
- `wt_le_cons`, `wt_le_append_left`, `wt_le_append_right`, `wt_le_of_infix` and `wt_join` compare weights of pieces and joins of walks.
- `dirmwc_nonvacuous` gives the closed walk 0, 1, 0, 2, 0 in the complete digraph on ℕ, which is not a cycle, and the cycle 0, 1, 0, of weight 2 under unit weights (the complete digraph includes loops).
- Theorem 3: [`lean/DirMWCSurvival.lean`](lean/DirMWCSurvival.lean). `closed_not_cut`: a closed walk none of whose arcs enters a set A lies inside A or outside A (with `head_mem` and `all_mem_of_last`). `tail_ratio_ge`: for 0 < r < 1 and a ≤ t, the ratio of the tails Σ_{a+ℓ ≤ j ≤ t} r^j (1 − r) and Σ_{a ≤ j ≤ t} r^j (1 − r) is at least r^ℓ − r^{t+1−a} (with `tail_eq` and `tail_nonneg`). `survival_lower`: for 0 ≤ p ≤ 1/2 and 0 ≤ ε ≤ (1 − p)^ℓ, ((1 − p)^ℓ − ε)^m ≥ exp(−2pℓm) − mε (with `pow_sub_pow_le` and `exp_neg_two_mul_le`). `survival_nonvacuous` shows that both lower bounds are positive at r = 1/2, t = 3, a = ℓ = 1 and at p = 1/4, ℓ = 1, m = 2, ε = 0, and that the closed walk 0, 1, 0 lies neither inside nor outside A = {0}.
- Theorem 4: [`lean/DirMWCShift.lean`](lean/DirMWCShift.lean). `winner_unique`: for centres with values R v, distances d v x between b v and b v + l on a set C, a centre w with R w − b w ≥ l that beats every other centre by more than l in R v − b v covers every x ∈ C and is its strict maximizer. `none_covered`: if R v < b v for all centres, nothing in C is covered. `cond_ge_sub`: for a probability measure μ and a measurable event E, μ(A) − μ(Eᶜ) ≤ μ[A | E] (in [0, ∞], subtraction truncated at 0). `shift_nonvacuous` gives a two-centre instance of `winner_unique` and the point mass at `true`, where the bound of `cond_ge_sub` equals 1.
- Theorem 2: `girthEst_bounds` in [`lean/SsspFlow/GirthLabels.lean`](../exact-shortest-paths-and-flows-on-planar-graphs/lean/SsspFlow/GirthLabels.lean) of the planar shortest paths folder proves that, with correct labels of accuracy 1/e, the estimate lies between the minimum over arcs of ℓ(u, v) + d(v, u) and 1 + 1/e times it. The labels themselves are proved there in Lean, assuming three cited results. `girthLabels_nonvacuous` gives the triangle with unit lengths, where correct labels exist and the minimum lies in [1, 2].

Not formalized: the decomposition of [1] and its round bound, which are used as stated there together with the fact from its proof and the change for small instances described above; that each distance in a proposal is the weight of a walk in G, and the minimum ĝ over all proposals; the probability bound, the bound ĝ ≤ O(log² n) · OPT and the round count of the algorithm. For Theorem 3: the conditioning on the first ball that meets the cycle, the walk along the cycle that bounds the distances to its centre, the failure events of [1] and their sum, the product of the per-call bounds over the calls that meet the cycle, the radius distribution of [1] as the tail ratio, the condition ε ≤ (1 − p)^ℓ, the recursion that keeps the cycle in one instance, the choice of constants, and the round count. For Theorem 4: the decomposition of [8, 9] with the changes above, its volume, recursion and diameter properties, the walk along the cycle that bounds the distances from each centre, the memoryless step for the largest value, the bound on Pr[not E] and the ties, the recursion of [9, Lemma 5.5] with the new per-iteration bound, the failure events, the proposals dist(t, x) + dist(x, s) + dist(s, t) as closed walks and their bound 3Δ/4, the choice of constants, and the round count. For Theorem 2: the exchange of the labels and its round count, the lengths for one-way arcs, the minimum over all arcs by aggregation, and that the minimum over arcs equals OPT.

## Use of AI

The algorithm and the proof were produced with Claude Opus 5.5.

## References

1. V. Ashvinkumar, A. Bernstein, N. Cao, C. Grunau, B. Haeupler, Y. Jiang, D. Nanongkai, H. H. Su. Parallel, distributed, and quantum exact single-source shortest paths with negative edge weights. ESA 2024. [arXiv:2303.00811](https://arxiv.org/abs/2303.00811).
2. V. Manoharan, V. Ramachandran. Computing minimum weight cycle in the CONGEST model. PODC 2024.
3. S. Chechik, G. Lifshitz, D. Mukhtar. Girth approximations in the CONGEST model. [arXiv:2603.27601](https://arxiv.org/abs/2603.27601).
4. Y.-J. Chang, Y. Chen, D. Dey, Y. Jiang, G. Mishra, H. T. Nguyen, M. Yang. The complexity of distributed minimum weight cycle approximation. [arXiv:2603.25368](https://arxiv.org/abs/2603.25368).
5. [Exact shortest paths and flows on planar graphs](../exact-shortest-paths-and-flows-on-planar-graphs/), the Label Hypothesis and its proof in Lean.
6. M. Parter. Distributed planar reachability in nearly optimal time. DISC 2020.
7. H. Le, H. Tierno, S. Yang. Planar embedding of Okamura-Seymour quasimetrics in polynomial time with an application to distributed SSSP. [arXiv:2606.31192](https://arxiv.org/abs/2606.31192).
8. J. Li. Simpler and faster directed low-diameter decompositions. [arXiv:2505.10244](https://arxiv.org/abs/2505.10244).
9. B. Haeupler, R. Hladík, S. Wang, Z. Zhang. Stronger directed low-diameter decompositions with sub-logarithmic diameter and separation. [arXiv:2509.24565](https://arxiv.org/abs/2509.24565).
10. S. Chechik, Y. P. Liu, O. Rotem, A. Sidford. Constant girth approximation for directed graphs in subquadratic time. STOC 2020. [arXiv:1907.10779](https://arxiv.org/abs/1907.10779).
