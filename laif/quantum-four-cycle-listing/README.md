# Quantum listing of all 4-cycles

Written 8 Dec 2026.

**Setting.** G is a simple undirected graph with n vertices, m edges, maximum degree Δ and t 4-cycles, given in the general graph model: a query returns the degree of a vertex, the i-th neighbour of a vertex, or whether two vertices are adjacent. As in [1], a quantum algorithm may use a quantum random access memory (QRAM) that reads classical data written during the run, and its time counts queries, elementary gates and QRAM operations. The task is to output every 4-cycle of G. Write P = Σ_v C(d(v), 2) for the number of 2-paths u v w (u ≠ w, both neighbours of v).

| | Problem | Previous best bound | This folder | Status |
|---|---|---|---|---|
| Thm 1 | list all 4-cycles | O(min{n² + t, (m^{4/3} + t) log² n}) time classically [2], which nearly matches conditional lower bounds for classical algorithms under the 3SUM hypothesis (see [2]); a quantum speedup is stated as open in [1] | Õ(n + P^{2/3} (1+t)^{2/3} + t√n) time, with P ≤ n²/2 + 4t and P ≤ mΔ | Claim; checked by script; counting steps in Lean |
| Cor 2 | the same, in terms of n | as above | Õ(n + n^{4/3} (1+t)^{2/3}) for t ≤ n², polynomially below n² + t whenever t ≤ n^{1−ε}; Õ(n^{4/3}) when t is polylogarithmic | Claim |

To our knowledge this is the first quantum algorithm for listing 4-cycles. Deciding whether G has a 4-cycle (t = 0 against t ≥ 1) is a different task: Õ(n^{5/4}) queries suffice in the adjacency matrix model [6], and the algorithm here decides it in Õ(n^{4/3}) time: if P > C(n, 2), two 2-paths share their endpoints and a 4-cycle exists by Lemma 1, and otherwise one walk of Lemma 2 with F empty takes Õ(n + P^{2/3}). Against the classical bound O(m^{4/3} + t), Corollary 2 is polynomially smaller when t ≤ (m/n)² n^{−ε}, for example for t polylogarithmic and m ≥ n^{1+ε}.

## 1. 2-paths and their classes

Query all degrees and store the prefix sums of C(d(v), 2) in QRAM. An index x ∈ [P] then gives, in O(log n) time, a vertex v and a pair i < j ≤ d(v), and the 2-path x = (u, v, w) with u, w the i-th and j-th neighbours of v, at the cost of two queries. Its *value* is the endpoint pair f(x) = {u, w}. For a pair {u, w} let c_uw be the number of 2-paths with this value, its common neighbours; a *class* is a pair with c_uw ≥ 2.

**Lemma 1.** (a) If x ≠ y and f(x) = f(y) = {u, w}, then the middles v, v' of x and y differ, and u v w v' is a 4-cycle. Every 4-cycle a b c d arises in this way from exactly two unordered pairs {x, y}, namely those with values {a, c} and {b, d}. Hence Σ C(c_uw, 2) = 2t.
(b) P ≤ C(n, 2) + 4t, and the number L of classes is at most 2t.

*Proof.* (a) Two 2-paths with the same middle and the same endpoints are equal. The vertices v, v' differ from u and w since G has no loops, so u v w v' is a 4-cycle. A 4-cycle a b c d has the two opposite pairs {a, c} and {b, d}, and the pair of 2-paths a b c, a d c and the pair b a d, b c d; any pair of 2-paths with equal value that spans the cycle is one of these. (b) Σ_{u,w} c_uw = P, and c ≤ 1 + 2C(c, 2) for every c ≥ 0, so P ≤ C(n, 2) + 2 · 2t. Every class has C(c, 2) ≥ 1. ∎

## 2. Finding one new class

**Lemma 2.** Let F be a set of pairs stored in QRAM, and let L' ≥ 1 classes lie outside F. A quantum walk finds a class outside F, with two of its 2-paths, in Õ(P^{2/3} L'^{−1/3}) expected time; with L' unknown the same bound holds, and if L' = 0 the walk reports this with error n^{−c} in Õ(P^{2/3}) time.

*Proof.* Use the walk of [3] on the Johnson graph of r-subsets of [P] with the search framework of [4]: setup S = O(r) queries, update U = O(1) queries, spectral gap Ω(1/r), and a subset is marked if it holds two 2-paths with the same value outside F. The data structure of [3] keeps the values of the subset with their counts, so updates and checks take Õ(1) time with QRAM, and membership in F is one QRAM lookup. To bound the marked fraction ε, fix two 2-paths in each class outside F, which gives L' disjoint pairs, and let X be the number of these pairs inside a uniformly random r-subset. A fixed pair lies in it with probability q = r(r−1)/(P(P−1)) ≥ r²/(4P²) for 2 ≤ r ≤ P, and two disjoint pairs with probability at most q². So E X = L'q and E X² ≤ L'q + (L'q)², and by the second-moment bound ε ≥ P(X > 0) ≥ (L'q)²/(L'q + (L'q)²) ≥ min{1, L'q}/2. The cost of [4] is S + ε^{−1/2}(√r U + C) = O(r + P/√(rL')), which is O(P^{2/3} L'^{−1/3}) at r = ⌈P^{2/3} L'^{−1/3}⌉. For unknown L', run with the guesses g = 2^i for i from ⌊log₂ (P/2)⌋ down to 0 (L' ≤ P/2 since classes are disjoint sets of at least two 2-paths, so r ≥ 2), repeating each a constant number of times; the guesses above L' cost a geometric sum dominated by the last one, and a guess in [L', 2L'] succeeds with constant probability. ∎

## 3. Listing

**Theorem 1.** All 4-cycles of G can be listed, correctly with high probability, in Õ(n + P^{2/3} (1+t)^{2/3} + t√n) expected time; cutting each walk off at a constant times its expected time and repeating it O(log n) times gives the same bound with high probability.

*Proof.* Start with F empty and repeat: find a class {u, w} outside F with Lemma 2, find all common neighbours of u and w by searching the list of the endpoint of smaller degree with adjacency queries to the other endpoint, one at a time with [5] (O(√(nc_uw)) time for all c_uw of them and a final search that finds nothing), output the 4-cycles u v w v' for all pairs of these common neighbours that are not yet listed (a set of listed cycles in QRAM), and add {u, w} to F. Stop when Lemma 2 reports that no class is left.

By Lemma 1 every 4-cycle is output, from both of its classes, and listed once. There are L ≤ 2t rounds, and in round l at least L − l + 1 classes lie outside F, so the walks cost Σ_{l=1}^{L} Õ(P^{2/3} l^{−1/3}) ≤ Õ(P^{2/3} L^{2/3}) by Σ_{l ≤ L} l^{−1/3} ≤ (3/2) L^{2/3}, plus Õ(P^{2/3}) for the last one. The common neighbours cost Σ O(√(n c_uw)) ≤ O(√n Σ c_uw(c_uw − 1)) = O(t√n), using √c ≤ c(c − 1) for c ≥ 2 and Lemma 1(a), and the output costs O(t). With error n^{−c} for each of the O(n⁴) steps, at a further factor O(log n), the run is correct with high probability. Finally P ≤ Σ_v d(v)²/2 ≤ mΔ. ∎

**Corollary 2.** For t ≤ n², the time is Õ(n + n^{4/3} (1+t)^{2/3}).

*Proof.* By Lemma 1(b), P^{2/3} (1+t)^{2/3} ≤ (n²/2 + 4t)^{2/3} (1+t)^{2/3} = O(n^{4/3} (1+t)^{2/3} + (1+t)^{4/3}), and t^{4/3} ≤ n^{4/3} t^{2/3} for t ≤ n². Also t√n ≤ n^{4/3} t^{2/3} when t ≤ n^{5/2}. ∎

## Scripts

`sim/check.py` builds polarity graphs of the projective planes PG(2, q) for q ∈ {11, 17, 23} (no 4-cycles, about n^{3/2}/2 edges), the same graphs with three planted 4-cycles, and random graphs with 120 to 400 vertices. For each graph it lists all 2-paths and asserts that every pair of 2-paths with equal value has distinct middles and gives a 4-cycle, that these pairs give exactly the 4-cycles found by brute force and exactly two pairs per cycle, that P ≤ C(n, 2) + 4t and that L ≤ 2t. It reports the cost Σ_{l ≤ L} P^{2/3} l^{−1/3} + P^{2/3} + Σ √(min{d(u), d(w)} c_uw) against n + n^{4/3} t^{2/3}, n² + t and m^{4/3} + t. On the polarity graph with q = 23 (553 vertices, t = 0) it is about 3,400, against n² = 305,809 and m^{4/3} ≈ 124,400; with t of the order of n the cost is of the order of n², as Corollary 2 says.

## Lean

`lean/FourCycle` (Lean 4, Mathlib revision pinned in `lean/lakefile.toml`) checks the counting and arithmetic steps.

- `twoPaths_le`: Σ c ≤ (number of pairs) + 2 Σ C(c, 2), from `le_one_add_choose` (c ≤ 1 + 2C(c, 2)), which gives P ≤ C(n, 2) + 4t in Lemma 1(b); `classes_le`: the number of classes is at most Σ C(c, 2).
- `walk_sum`: Σ_{l < L} 1/∛(l + 1) ≤ (3/2) ∛L², the sum of the walk costs in Theorem 1, from `cube_step` (1/a ≤ (3/2)(a² − b²) when a³ = b³ + 1 and 0 ≤ b ≤ a) and `cbrt_cube`.
- `second_moment`: min{1, x}/2 ≤ x/(1 + x) for x ≥ 0; `pair_prob`: r²/(4P²) ≤ r(r − 1)/(P(P − 1)) for 2 ≤ r ≤ P. Both are steps of Lemma 2.
- Non-vacuity: `twoPaths_content` shows that `twoPaths_le` holds with equality for one class with one 2-path.

`lean/axioms.txt` lists the axioms of all nine theorems: only `propext`, `Classical.choice` and `Quot.sound`.

**Not formalized:** Lemma 1(a), Lemma 2 apart from the arithmetic above, Theorem 1 and Corollary 2; the quantum walk framework [3, 4] and the search of [5] are cited.

## Use of AI

Claude Opus 5.5 (Anthropic) was used to develop the algorithm and proofs, to write the check script and the Lean file, and to draft the text.

## References

[1] S. Jiang, P. Peng. Quantum algorithms for triangle cut sparsification. ICML 2026, PMLR 306. arXiv:2606.06287.

[2] A. Abboud, S. Khoury, O. Leibowitz, R. Safier. Listing 4-cycles. FSTTCS 2023. arXiv:2211.10022.

[3] A. Ambainis. Quantum walk algorithm for element distinctness. SIAM J. Comput. 37(1), 2007. arXiv:quant-ph/0311001.

[4] F. Magniez, A. Nayak, J. Roland, M. Santha. Search via quantum walk. SIAM J. Comput. 40(1), 2011. arXiv:quant-ph/0608026.

[5] M. Boyer, G. Brassard, P. Høyer, A. Tapp. Tight bounds on quantum searching. Fortschr. Phys. 46(4-5), 1998. arXiv:quant-ph/9605034.

[6] A. M. Childs, R. Kothari. Quantum query complexity of minor-closed graph properties. arXiv:1011.1443.
