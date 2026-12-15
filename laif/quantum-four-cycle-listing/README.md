# Quantum listing of all 4-cycles

Written 8 Dec 2026.

**Setting.** G is a simple undirected graph with n vertices, m edges, maximum degree Δ and t 4-cycles, given in the general graph model: a query returns the degree of a vertex, the i-th neighbour of a vertex, or whether two vertices are adjacent. As in [1], a quantum algorithm may use a quantum random access memory (QRAM) that reads classical data written during the run, and its time counts queries, elementary gates and QRAM operations. The task is to output every 4-cycle of G. Write P = Σ_v C(d(v), 2) for the number of 2-paths u v w (u ≠ w, both neighbours of v).

| | Problem | Previous best bound | This folder | Status |
|---|---|---|---|---|
| Thm 1 | list all 4-cycles | O(min{n² + t, (m^{4/3} + t) log² n}) time classically [2], which nearly matches conditional lower bounds for classical algorithms under the 3SUM hypothesis (see [2]); a quantum speedup is stated as open in [1] | Õ(n + P^{2/3} (1+t)^{1/3} + P^{1/2} t^{3/4} + t√n) time, with P ≤ n²/2 + 4t and P ≤ mΔ | Claim; checked by script; counting steps in Lean, and Lemma 1(b) in Lean given the identity of Lemma 1(a) |
| Cor 2 | the same, in terms of n | as above | Õ(n + n^{4/3} (1+t)^{1/3} + n t^{3/4}) for t ≤ n², polynomially below n² + t whenever t ≤ n^{4/3−ε}; Õ(n^{4/3}) when t is polylogarithmic | Claim |

To our knowledge this is the first quantum algorithm for listing 4-cycles. Deciding whether G has a 4-cycle (t = 0 against t ≥ 1) is a different task: Õ(n^{5/4}) queries suffice in the adjacency matrix model [6], and the algorithm here decides it in Õ(n^{4/3}) time: if P > C(n, 2), two 2-paths share their endpoints and a 4-cycle exists by Lemma 1, and otherwise one walk of Lemma 2 takes Õ(n + P^{2/3}). Against the classical bound O(m^{4/3} + t), Corollary 2 is polynomially smaller when 1 + t ≤ (m/n)⁴ n^{−ε} and t ≤ m^{16/9} n^{−4/3−ε}, for example for t polylogarithmic and m ≥ n^{1+ε}.

## 1. 2-paths and their classes

Query all degrees and store the prefix sums of C(d(v), 2) in QRAM. An index x ∈ [P] then gives, in O(log n) time, a vertex v and a pair i < j ≤ d(v), and the 2-path x = (u, v, w) with u, w the i-th and j-th neighbours of v, at the cost of two queries. Its *value* is the endpoint pair f(x) = {u, w}. For a pair {u, w} let c_uw be the number of 2-paths with this value, its common neighbours; a *class* is a pair with c_uw ≥ 2.

**Lemma 1.** (a) If x ≠ y and f(x) = f(y) = {u, w}, then the middles v, v' of x and y differ, and u v w v' is a 4-cycle. Every 4-cycle a b c d arises in this way from exactly two unordered pairs {x, y}, namely those with values {a, c} and {b, d}. Hence Σ C(c_uw, 2) = 2t.
(b) P ≤ C(n, 2) + 4t, and the number L of classes is at most 2t.

*Proof.* (a) Two 2-paths with the same middle and the same endpoints are equal. The vertices v, v' differ from u and w since G has no loops, so u v w v' is a 4-cycle. A 4-cycle a b c d has the two opposite pairs {a, c} and {b, d}, and the pair of 2-paths a b c, a d c and the pair b a d, b c d; any pair of 2-paths with equal value that spans the cycle is one of these. (b) Σ_{u,w} c_uw = P, and c ≤ 1 + 2C(c, 2) for every c ≥ 0, so P ≤ C(n, 2) + 2 · 2t. Every class has C(c, 2) ≥ 1. ∎

## 2. One walk

Let D ⊆ [P] be a set of 2-paths stored in QRAM, with |D| ≥ P/2. The walk of [3] runs on the Johnson graph J(D, r) of r-subsets of D, and a subset is *marked* if it holds two 2-paths with the same value. With the search framework of [4] it has setup S = O(r) queries, update U = O(1) queries and spectral gap Ω(1/r). The data structure of [3], or the quantum radix tree of [7, Section 5], keeps the values of the subset with their counts, so updates and checks take Õ(1) time with QRAM, and the r-subsets of a set D given by its complement in [P] are handled as in [7, Section 5].

**Lemma 2.** If L' ≥ 1 classes have at least two 2-paths in D, the marked fraction is ε ≥ min{1, L'q}/2 with q = r(r−1)/(|D|(|D|−1)) ≥ r²/(16P²) for 2 ≤ r ≤ |D|.

*Proof.* Fix two 2-paths of D in each such class, which gives L' disjoint pairs, and let X be the number of these pairs inside a uniformly random r-subset. A fixed pair lies in it with probability q, and two disjoint pairs with probability at most q². So E X = L'q and E X² ≤ L'q + (L'q)², and by the second-moment bound ε ≥ P(X > 0) ≥ (L'q)²/(L'q + (L'q)²) ≥ min{1, L'q}/2. ∎

The search below needs ε bounded away from 1. For a class with c ≥ 2 members in D write μ_c = C(c, 2) q for the expected number of its pairs in a random r-subset, so that ε ≤ Σ_c μ_c.

**Lemma 4.** Let r ≤ |D|/2 and η = 1/1500. If a uniformly random r-subset of D is marked with probability at most 2η, then Σ_c μ_c ≤ 1/32.

*Proof.* Let K_c be the number of members of class c in the random subset, and p_c = P(K_c ≥ 2). The counts (K_c) of a sample without replacement are negatively associated [8], and the indicators of K_c ≤ 1 are non-increasing functions of disjoint coordinates, so 1 − 2η ≤ P(all K_c ≤ 1) ≤ Π_c (1 − p_c) ≤ exp(−Σ_c p_c), and Σ_c p_c ≤ 4η < 1/352. Write λ_c = c r/|D|. If λ_c ≤ 1, let Y = C(K_c, 2). Then E Y = μ_c ≥ λ_c²/8, and from C(K, 2)² = C(K, 2) + 6 C(K, 3) + 6 C(K, 4) and E C(K_c, j) ≤ λ_c^j/j! we get E Y² ≤ μ_c + λ_c³ + λ_c⁴/4 ≤ 11 μ_c, so p_c = P(Y > 0) ≥ (E Y)²/E Y² ≥ μ_c/11. If λ_c > 1, a subset of ⌊|D|/r⌋ ≥ 2 members of the class has λ ∈ [1/2, 1], so p_c ≥ 1/352 by the first case and monotonicity, which is impossible. Hence Σ_c μ_c ≤ 11 Σ_c p_c ≤ 44η ≤ 1/32. ∎

## 3. Chained walks

The walk is not restarted after each class. As in [7, Section 4], the state after a successful search is reused.

**Lemma 3.** Let |ψ⟩ be the uniform superposition over the marked r-subsets of D. For a marked S let X(S) be the 2-paths of S whose value occurs at least twice in S, let U(S) be their values, and let D' be D without all 2-paths whose value lies in U(S). Measuring X(S) gives some X, and leaves the uniform superposition over the unmarked (r − |X|)-subsets of D'.

*Proof.* For fixed X with values U, the map S ↦ S \ X is a bijection from the marked S with X(S) = X onto the unmarked (r − |X|)-subsets of D'. It is well defined: S \ X has no repeated value, since every repeated value of S is in U, and S \ X contains no 2-path with a value in U, since such a 2-path would be in X. It is onto: for an unmarked S' ⊆ D' of size r − |X|, the set S' ∪ X is marked and its repeated values are exactly U, so X(S' ∪ X) = X. It is injective since S = S' ∪ X. All amplitudes are equal, so the post-measurement state is uniform. ∎

A search that fails leaves the uniform superposition over the unmarked r-subsets, since the check is measured [7, Section 4]. In both cases the next search starts from the uniform superposition |U⟩ over the unmarked vertices of the current Johnson graph. From |U⟩ the search runs by phase estimation of the search iterate of [4], whose two eigenvectors in the plane of |U⟩ and the marked state have eigenphases ±2θ with sin² θ = ε and give |U⟩ with equal weight. If ε ≤ 1/2, then 0 < θ ≤ π/4 and the two eigenphases are 4θ apart, and estimating the phase with precision 2^{−i} for i = 1, 2, …, each level twice, and measuring the check finds a marked vertex with probability at least 1/3 once 2^{−i} < θ/4; otherwise the check returns |U⟩. This takes O(ε^{−1/2} √r) expected time, and when no class is left a precision r/(8P) certifies this with error n^{−3} after O(log n) repetitions, in Õ(P/√r) time.

## 4. Listing

**Theorem 1.** All 4-cycles of G can be listed, correctly with high probability, in Õ(n + P^{2/3} (1+t)^{1/3} + P^{1/2} t^{3/4} + t√n) expected time.

*Proof.* If P < 12, list all 2-paths directly. Otherwise start with D = [P]. For a guess g = 1, 2, 4, … of t, set r_g = min{⌈P^{2/3} g^{1/3}⌉, ⌈P/√g⌉, ⌊P/4⌋}; if g ≥ P^{2/3}, list all 2-paths of D classically in O(n + P) time and finish, and otherwise r_g ≥ 2 and a stage runs. It starts with a test: draw O(log n/η) uniformly random r_g-subsets of D classically, in Õ(r_g) time; if more than a fraction 3η/2 of them are marked, double g and start again. Otherwise, with high probability, the hypothesis of Lemma 4 holds; set up the walk on J(D, r_g) and repeat the search of Section 3. After each find with outcome X and values U, list for every value {u, w} ∈ U all common neighbours of u and w by searching the list of the endpoint of smaller degree with adjacency queries to the other endpoint, one at a time with [5] (O(√(nc_uw)) time for all c_uw of them and a final search that finds nothing), output the 4-cycles u v w v' for all pairs of these common neighbours that are not yet listed (a set of listed cycles in QRAM), and remove the 2-paths of these classes from D, with their entries in the walk's state as in Lemma 3; the index of the 2-path u v w in [P] needs the positions of u and w in the list of v, found by searches in O(√d(v)) time. A stage ends when no class is left, which ends the run, or after 2g classes, which starts the next stage with 2g. If D drops below P/2, then more than P/2 2-paths lie in classes; since a class with c ≥ 2 members has c ≤ 2C(c, 2), Lemma 1 gives P ≤ 8t, and listing all P 2-paths classically in O(n + P) = O(P^{1/2} t^{1/2} + n) time finishes the run. When the walk's subsets shrink below r_g/2 elements, the walk is set up again on the current D in O(r_g) time; at most 4t 2-paths are removed in all, so these set-ups cost O(r_g + t) per stage.

By Lemma 1 every 4-cycle is output, from both of its classes, and listed once. Let D_0 be the set D at the start of a stage. Within the stage the current set D keeps at least P/2 ≥ |D_0|/2 ≥ 6 elements and the walk's subsets have at most r_g elements, so q grows by a factor at most 12 and, by Lemma 4, ε ≤ 12 Σ_c μ_c ≤ 3/8 for every search of the stage, as Section 3 requires. A test fails only if ε > η for the r_g-subsets, and ε ≤ Σ_c μ_c ≤ 2t · 8 r_g²/P² ≤ 64 t/g by ⌈P/√g⌉ ≤ 2P/√g, so tests fail only for g ≤ 64 t/η. In particular the classical listing at g ≥ P^{2/3} happens only after a failed test, when t = Ω(P^{2/3}) and O(P) = O(P^{1/2} t^{3/4}); a stage that is not ended by its last search finds 2g ≤ 2L ≤ 4t classes. So the run ends with g = O(t + 1), and the failed tests cost Õ(r_g) each, within the cost of their stage. In a stage with guess g, at most 2g classes are found, the classes are found while l = L', L' − 1, … classes are left, and by Lemma 2 the l-th find from the end costs O(√r + P/√(r l)) expected time. Since Σ_{l ≤ k} l^{−1/2} ≤ 2√k, a stage costs O(r_g + g√r_g + P √(g/r_g)) including its set-ups, its last search Õ(P/√r_g), and set-ups after shrinking, at O(r_g) per r_g/2 removed 2-paths. With r_g as chosen, this is O(P^{2/3} g^{1/3}) when g ≤ P^{2/5} and O(P^{1/2} g^{3/4}) otherwise, so the stages add up to Õ(P^{2/3} (1+t)^{1/3} + P^{1/2} t^{3/4}). The common neighbours cost Σ O(√(n c_uw)) ≤ O(√n Σ c_uw(c_uw − 1)) = O(t√n), using √c ≤ c(c − 1) for c ≥ 2 and Lemma 1(a), the indices of the removed 2-paths O(√n Σ c_uw) = O(t√n), and the output O(t). With error n^{−c} for each of the O(n⁴) steps, at a further factor O(log n), the run is correct with high probability. Finally P ≤ Σ_v d(v)²/2 ≤ mΔ. ∎

**Corollary 2.** For t ≤ n², the time is Õ(n + n^{4/3} (1+t)^{1/3} + n t^{3/4}).

*Proof.* By Lemma 1(b), P ≤ n² + 4t, so P^{2/3} (1+t)^{1/3} = O(n^{4/3} (1+t)^{1/3} + (1+t)) and P^{1/2} t^{3/4} = O(n t^{3/4} + t^{5/4}). For t ≤ n², both 1 + t and t^{5/4} are O(n t^{3/4} + 1), and t√n ≤ n t^{3/4}. ∎

## Scripts

`sim/check.py` builds polarity graphs of the projective planes PG(2, q) for q ∈ {11, 17, 23} (no 4-cycles, about n^{3/2}/2 edges), the same graphs with three planted 4-cycles, and random graphs with 120 to 400 vertices. For each graph it lists all 2-paths and asserts that every pair of 2-paths with equal value has distinct middles and gives a 4-cycle, that these pairs give exactly the 4-cycles found by brute force and exactly two pairs per cycle, that P ≤ C(n, 2) + 4t and that L ≤ 2t. It reports the cost r + L√r + Σ_{l ≤ L} P/√(rl) + P/√r + Σ √(min{d(u), d(w)} c_uw) of Theorem 1, with r = min{P^{2/3}(1+t)^{1/3}, P/√(1+t)}, against n + n^{4/3}(1+t)^{1/3} + n t^{3/4}, n² + t and m^{4/3} + t; it stays within a factor 2.2 of the first. On the polarity graph with q = 23 (553 vertices, t = 0) the cost is about 6,300, against n² = 305,809 and m^{4/3} ≈ 124,400.

`sim/reuse_check.py` checks Lemma 3 and Lemma 2 exhaustively for 400 random functions on 3 to 11 items and every subset size r: for every outcome X of the extraction, the sets S \ X over the marked S with X(S) = X are exactly the unmarked (r − |X|)-subsets of D', each once (75,249 outcomes in 2,924 instances), and the marked fraction lies between min{1, L'q}/2 and the number of colliding pairs times q.

`sim/lemma4_check.py` checks the per-class steps of Lemma 4 exactly with hypergeometric counts, for all sets of up to 120 items, class sizes c ≥ 2 and 2 ≤ r ≤ N/2 (279,070 cases): E C(K, j) ≤ λ^j/j! for j = 3, 4, μ_c ≥ λ²/8, and P(K ≥ 2) ≥ μ_c/11 for λ ≤ 1 and ≥ 1/352 for λ > 1. For random class structures with up to 3,000 items it computes the marked fraction exactly and asserts Σ_c μ_c ≤ 1/32 whenever the fraction is at most 2η.

## Lean

`lean/FourCycle` (Lean 4, Mathlib revision pinned in `lean/lakefile.toml`) checks the counting and arithmetic steps.

- `twoPaths_le`: Σ c ≤ (number of pairs) + 2 Σ C(c, 2), from `le_one_add_choose` (c ≤ 1 + 2C(c, 2)), which gives P ≤ C(n, 2) + 4t in Lemma 1(b); `classes_le`: the number of classes is at most Σ C(c, 2).
- `reuse_sum`: Σ_{l < L} 1/√(l + 1) ≤ 2√L, the sum of the costs of the chained searches in Theorem 1, from `inv_sqrt_step` (1/√a ≤ 2(√a − √(a − 1)) for a ≥ 1); `reuse_content` shows that the constant 2 cannot be replaced by 1/2.
- `walk_sum`: Σ_{l < L} 1/∛(l + 1) ≤ (3/2) ∛L², from `cube_step` and `cbrt_cube`, the corresponding sum for searches of cost P^{2/3} l^{−1/3}.
- `second_moment`: min{1, x}/2 ≤ x/(1 + x) for x ≥ 0; `pair_prob`: r²/(4P²) ≤ r(r − 1)/(P(P − 1)) for 2 ≤ r ≤ P. Both are steps of Lemma 2 (with |D| in place of P).
- Non-vacuity: `twoPaths_content` shows that `twoPaths_le` holds with equality for one class with one 2-path.

- `path_count_from_cycle_count` (`lean/FourCycle/Paths.lean`): if Σ C(c, 2) = 2t, the identity of Lemma 1(a), then P = Σ c is at most the number of endpoint pairs plus 4t, the bound of Lemma 1(b). `path_count_nonvacuous` gives an instance, one 4-cycle with two endpoint pairs and two 2-paths each.

`lean/axioms.txt` lists the axioms of all fourteen theorems: only `propext`, `Classical.choice` and `Quot.sound`.

**Not formalized:** Lemma 1(a), which enters Lemma 1(b) as a hypothesis, Lemma 2 apart from the arithmetic above, Lemma 3, Theorem 1 and Corollary 2; the quantum walk framework [3, 4], its reuse and data structure [7] and the search of [5] are cited.

## Use of AI

Claude Opus 5.5 (Anthropic) was used to develop the algorithm and proofs, to write the check script and the Lean file, and to draft the text.

## References

[1] S. Jiang, P. Peng. Quantum algorithms for triangle cut sparsification. ICML 2026, PMLR 306. arXiv:2606.06287.

[2] A. Abboud, S. Khoury, O. Leibowitz, R. Safier. Listing 4-cycles. FSTTCS 2023. arXiv:2211.10022.

[3] A. Ambainis. Quantum walk algorithm for element distinctness. SIAM J. Comput. 37(1), 2007. arXiv:quant-ph/0311001.

[4] F. Magniez, A. Nayak, J. Roland, M. Santha. Search via quantum walk. SIAM J. Comput. 40(1), 2011. arXiv:quant-ph/0608026.

[5] M. Boyer, G. Brassard, P. Høyer, A. Tapp. Tight bounds on quantum searching. Fortschr. Phys. 46(4-5), 1998. arXiv:quant-ph/9605034.

[6] A. M. Childs, R. Kothari. Quantum query complexity of minor-closed graph properties. arXiv:1011.1443.

[7] X. Bonnetain, A. Chailloux, A. Schrottenloher, Y. Shen. Finding many collisions via reusable quantum walks. EUROCRYPT 2023. arXiv:2205.14023.

[8] K. Joag-Dev, F. Proschan. Negative association of random variables, with applications. Annals of Statistics 11(1), 1983.
