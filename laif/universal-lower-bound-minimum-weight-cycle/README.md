# A universal lower bound for approximating the minimum weight cycle

Posted 11 Dec 2026. Status: Theorem 1 in Lean, as an explicit inequality, assuming two results of [2] (Lemma 2.5 and the bound of ShortcutQuality(G) by disjointness gadgets and the diameter), see [Lean](#lean). Corollary 2 is implied by [1, 2, 4].

## Result

The model is CONGEST: synchronous rounds, messages of O(log n) bits on every edge in both directions, unbounded local computation. The network G is connected, undirected, with n vertices and hop diameter D. The input is a weight function w on the edges, with positive integer weights bounded by a polynomial in n. OPT is the minimum weight of a cycle of (G, w), and OPT = ∞ if G is a forest. An algorithm solves α-Apx-MWC if every vertex outputs a value ĝ with OPT ≤ ĝ ≤ α · OPT. The output format of [1] (every vertex learns the weight of a cycle C with w(C) ≤ α · OPT, and both endpoints of each edge know whether it lies in C) includes this value, so the lower bound applies to it as well.

A lower bound is universal if it holds on every network G separately: it bounds, for each G, the worst case over the weights only. ShortcutQuality(G) is the parameter of [2], and the universal lower bounds of [2] for spanning connected subgraph, minimum spanning tree and further problems are Ω̃(ShortcutQuality(G)).

**Theorem 1.** Let α ≥ 1 with α · n bounded by a polynomial in n. On every connected network G that contains a cycle, every algorithm that solves α-Apx-MWC with error probability at most 1/3 needs Ω̃(ShortcutQuality(G)) rounds in the worst case over the weights. This holds in the supported CONGEST model of [2], where every vertex knows G in advance, and so also in CONGEST. Only weights 1 and ⌈α n⌉ + 1 are used.

On a forest the answer OPT = ∞ is known from the topology, so the condition that G contains a cycle cannot be dropped in the supported model.

**Corollary 2 (implied by [1, Section 9]).** For approximation ratio O(log n), the algorithm of [1] uses polylogarithmically many calls to (1 + ε)-approximate single source shortest paths [1, Section 9]. With the approximately universally optimal (1 + ε)-approximate shortest path algorithms cited there [2, 4], its round complexity matches Theorem 1 up to the factors of those algorithms. So for ratio O(log n) the round complexity of α-Apx-MWC on every network is ShortcutQuality(G) up to these factors, the intermediate goal stated in [1, Section 9].

For smaller ratios the worst case over all networks is higher: a (k + 1 − ε)-approximation needs Ω̃(n^{(k+1)/(2k+1)}) rounds on some networks, assuming the girth conjecture of Erdős [1].

## Proof of Theorem 1

The proof follows the universal lower bound for spanning connected subgraph in [2], with one change in the hard inputs. Lower bounds for cycle containment verification on specific networks are proved in [3, Section 5.3].

**Disjointness gadgets [2, Definition 5.2].** A β-disjointness gadget (P, T, ℓ) in G consists of vertex disjoint paths p_1, …, p_k, each with at least three edges, from s_i to t_i, a tree T ⊆ G that meets each path exactly in its two endpoints, and a moving cut of capacity less than k and distance β for the pairs (s_i, t_i). If G contains a β-disjointness gadget, then computing the disjointness function of bits x_i at s_i and y_i at t_i needs Ω̃(β) rounds, also for bounded-error randomized algorithms that know G [2, Lemma 2.5]. Let WCsubnetwork(G) be the largest β for which G contains a β-disjointness gadget (0 if there is none). Then WCsubnetwork(G) + D = Θ̃(ShortcutQuality(G)) [2, Theorem 5.4, Lemmas 2.6, 2.7 and 5.5].

**Hard weights.** Let B be T together with the edges of the paths that are not incident to any s_i or t_i, and let a_i and b_i be the neighbours of s_i and t_i on p_i. Let H contain B, the edge s_i a_i if x_i = 1, and the edge t_i b_i if y_i = 1. Edges of H get weight 1, all other edges weight W = ⌈α n⌉ + 1. Each vertex can compute the weights of its edges from G and its own bit: the edge s_i a_i is set by the bit of s_i, and its other endpoint a_i is adjacent to s_i, so the simulation argument of [2] applies unchanged (in [2] the same edges carry the bits).

**Cycle containment.** H contains a cycle if and only if x_i = y_i = 1 for some i. If both bits are set, the path p_i together with the path from t_i to s_i in T is a cycle. Otherwise B is a forest in which T and the interiors of the paths lie in different components, and each index adds at most one edge, joining the component of T to the component of the interior of p_i; such an edge never closes a cycle.

**Separation.** If H contains a cycle, OPT ≤ n, since a cycle has at most n edges. If H is a forest, every cycle of G uses an edge of weight W, so OPT ≥ W > α n. An α-approximation ĝ therefore satisfies ĝ ≤ α n exactly when the disjointness function is 0, and every vertex learns it. So the algorithm needs Ω̃(WCsubnetwork(G)) rounds.

**The diameter term.** Let C be a cycle of G and e = uv an edge of C. Give weight 1 to the edges of C other than e, weight W to all edges outside C, and weight 1 or W to e, set by the input of u. With weight 1 on e, OPT ≤ n. With weight W on e every cycle has weight at least W > α n, since every cycle other than C uses an edge outside C. Some vertex z has distance at least D/2 from u (two vertices at distance D cannot both be closer to u), and so at least D/2 − 1 from v. The vertex z must tell the two inputs apart, while its view does not depend on the input of u in the first D/2 − 1 rounds. This gives Ω(D) rounds, also with bounded error.

Together, every such algorithm needs Ω̃(WCsubnetwork(G) + D) = Ω̃(ShortcutQuality(G)) rounds.

## Lean

The folder [`lean/`](lean/) holds Lean 4 modules on Mathlib (pinned in `lake-manifest.json`) and on the message model of Cslib, vendored unchanged in [`lean/Cslib`](lean/Cslib) with its licence and `PORTING.md`. All theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound` ([`lean/axioms.txt`](lean/axioms.txt)).

Lean proves Theorem 1 as an explicit inequality between T and ShortcutQuality(G), assuming two results of [2]:

- `HWZLemma25 G B κ₁`: [2, Lemma 2.5], for every finite set of pairs (s_i, t_i) with distinct s_i and distinct t_i and every moving cut for them of distance β and capacity less than the number of pairs, an algorithm that tells every vertex the disjointness function with error probability at most 1/3 needs at least β/κ₁ rounds.
- `HWZLemma42 G q κ₂` with q = ShortcutQuality(G): the direction ShortcutQuality(G) ≤ κ₂ · (WCsubnetwork(G) + D) of the equivalence proved with [2, Theorem 5.4 and Lemmas 2.6, 2.7, 2.8 and 5.5].

The numbers κ₁ > 0 and κ₂ ≥ 0 stand for the polylogarithmic factors of [2] for messages of B = O(log n) bits. In Lean they are parameters for the given G and B; that they are polylogarithmic in n is part of the cited results, and with it the inequality below is the bound Ω̃(ShortcutQuality(G)).

**Model.** An algorithm runs in synchronous rounds with messages of B ≥ 1 bits on every edge in each direction and unbounded local computation. It is chosen after G, so it may depend on G, as in supported CONGEST. The input of a vertex is the list of the weights of its edges, together with a random seed that is shared by all vertices and uniform on a nonempty finite set; private random bits are a special case. The output of a vertex is a natural number, and the algorithm is correct on a seed if the output ĝ of every vertex satisfies OPT ≤ ĝ ≤ α · OPT (`ApxOK`). The error probability is at most 1/3 for each weight function with values in {1, ⌈α n⌉ + 1} (`SolvesApxMWC`).

- `MWCShortcutQuality.lean`: `shortcutQuality` is ShortcutQuality(G) as in [2, Definition 2.2], the smallest Q such that every family of pairwise disjoint connected parts has shortcuts of congestion c and dilation d with c + d ≤ Q. `mwc_shortcutQuality_lower_bound` is Theorem 1: on every connected network G with a cycle and for every α ≥ 1, an algorithm that solves α-Apx-MWC in T rounds with error probability at most 1/3 has ShortcutQuality(G) ≤ κ₂ (κ₁ (T + 1) + 2T + 2). `shortcutQuality_le_card` and `diam_le_shortcutQuality` give ShortcutQuality(G) ≤ n for every G and D ≤ ShortcutQuality(G) for connected G.
- `MWCUniversal.lean`: the parts of the proof. `gadget_term`: for a disjointness gadget with paths and tree as in [2, Definition 5.2], every lower bound L on the rounds for disjointness between its end vertices gives L ≤ T + 1. This covers the hard weights, the separation, and the simulation, in which one extra round tells a_i and b_i the bits of s_i and t_i. `diameter_term`: D ≤ 2T + 2, without any assumed result. `mwc_universal_lower_bound` combines both.
- `CycleGadget.lean`: the cycle containment step. For a forest `B` with a vertex `r`, vertices `s i`, `t i` reachable from `r`, and vertices `a i`, `b i` reachable from each other but not from `r` or from `a j` for `j ≠ i`, with `s i ≠ t i`, the graph that adds the edge `s i a i` when `x i` is set and `t i b i` when `y i` is set is acyclic if and only if no index has both bits set (`gadget_acyclic_iff`).
- `LocalGather.lean` and `CongestTools.lean`: distances in rounds and the composition of two algorithms in the message model.
- Non-vacuity. `mwc_shortcutQuality_nonvacuous` shows that on the cycle with four vertices all hypotheses of Theorem 1 hold together, including both results of [2] (κ₁ = 3, κ₂ = 4, B = 1, with a gadget of distance 1), for α = 1 and an algorithm with T = 1, and that the shortcut quality there is positive. `gadget_term_nonvacuous` gives a gadget there on which disjointness needs 2 rounds and shows that no deterministic algorithm solves the problem there for α = 1 in 0 rounds. `apxOK_content` shows that for unit weights on this cycle, where OPT = 4, the value 4 is correct for α = 1 and the values 3 and 5 are not. `cycleGadget_nonvacuous` gives a forest on four vertices with one index on which both sides of `gadget_acyclic_iff` occur.

Not formalized: the two results of [2] above, with the size of the factors κ₁ and κ₂, and Corollary 2, which rests on [1, 2, 4].

## References

1. Y.-J. Chang, Y. Chen, D. Dey, Y. Jiang, G. Mishra, H. T. Nguyen, M. Yang. The Complexity of Distributed Minimum Weight Cycle Approximation. arXiv:2603.25368.
2. B. Haeupler, D. Wajc, G. Zuzic. Universally-Optimal Distributed Algorithms for Known Topologies. STOC 2021. arXiv:2104.03932.
3. A. Das Sarma, S. Holzer, L. Kor, A. Korman, D. Nanongkai, G. Pandurangan, D. Peleg, R. Wattenhofer. Distributed Verification and Hardness of Distributed Approximation. STOC 2011, SIAM J. Comput. 2012. arXiv:1011.3049.
4. B. Haeupler, H. Räcke, M. Ghaffari. Hop-Constrained Expander Decompositions, Oblivious Routing, and Distributed Universal Optimality. STOC 2022.
