# Quantum bounded weighted edit distance

13 December 2026

Strings X, Y ∈ Σ^{≤n} are given by quantum oracles. A weight function w on edits is *normalized*: w(a, a) = 0 and every other substitution, insertion or deletion costs at least 1, with real values, given by an O(1)-time oracle. The weighted edit distance ed_w(X, Y) is the least total weight of an alignment of X onto Y. In the bounded problem a threshold k is given, and the task is to compute d = ed_w(X, Y) with an optimal alignment if d ≤ k, and to report d > k otherwise.

## Result

**Theorem 1 (Claim).** There is a quantum algorithm that, for every normalized weight function w, computes d = ed_w(X, Y) together with an optimal alignment, using Õ(√n + √(nd)) quantum queries and Õ(√n + √(nd) + d³) time. If all weights are integers at most W, the time is Õ(√n + √(nd) + min{W d², d^{2.5}}). It succeeds with high probability. Given a threshold k, it stops within the budget for d = k when d > k.

The time model is that of [1]: quantum subroutines on O(log n) qubits, classical random-access memory, no QRAM. The weight oracle is part of the input and costs no queries.

| | Previous best bound | This folder |
|---|---|---|
| Quantum queries, normalized weights | O(n) (reading the input); no quantum bound known to us | Õ(√n + √(nd)), tight up to polylogarithmic factors |
| Quantum time, normalized weights | Õ(n + √(nd³)) classical [2]; O(n + d²) for integer metric weights, classical [5] | Õ(√n + √(nd) + d³) |
| Quantum time, integer weights at most W | Õ(n + min{Wd², d^{2.5}}) classical [4] | Õ(√n + √(nd) + min{W d², d^{2.5}}) |
| Quantum, unit weights | Õ(√n + √(nd)) queries, Õ(√(nd) + d²) time [1] | (special case) |

The query bound matches the lower bound Ω(√(nd)) of the unit-weight case, which already counts the ones in a binary string [1]. Any classical algorithm needs Ω(n) queries already for d = 1. Up to polylogarithmic factors, the time is sublinear for d ≤ n^{1/3} and equals Õ(√n + √(nd)) for d ≤ n^{1/5}. For integer weights bounded by a constant, the time is Õ(√n + √(nd) + d²), the bound of the unit-weight case [1].

## How it works

The algorithm follows the recursive scheme of [1]: split X at its middle position x, find a position y such that (x, y) lies on an optimal alignment (an *anchor*), and recurse on both halves, with exponentially growing thresholds and paused recursive calls. In [1] an anchor is found inside a window around x in which X is compressible: i is the least position with |LZ(X(i..x])| ≤ 6k + 2 and j the largest with |LZ(X(x..j])| ≤ 6k + 2, where LZ denotes the LZ77 factorization. The window is retrieved with the quantum LZ77 algorithm of [1] in Õ(√(kn)) queries, and the local problem is then solved without further queries.

With weights, the fixed window Y(i..j + |Y| − |X|] of the unit-weight case can have weighted distance far above k from X(i..j] even when ed_w(X, Y) is small. An example is X = cZ and Y = Zd, where only c and d have cheap insertion and deletion costs; with substitutions between a, b cheap and those involving c or d expensive, the weights even form a metric. The window therefore gets free ends:

**Lemma 2 (weighted anchors).** Let ed_w(X, Y) ≤ k and let i, j be as above. Consider alignments of X(i..j] onto a fragment Y(y_s..y_e] with |y_s − i| ≤ k and |(|Y| − y_e) − (|X| − j)| ≤ k (with y_s = 0 if i = 0 and y_e = |Y| if j = |X|). For every such alignment of least weight and every point (x, y) of it in row x, the pair (x, y) lies on an optimal alignment of X onto Y. Conversely, every point (x, y) in row x of an optimal alignment of X onto Y lies on such a least-weight local alignment.

*Proof.* The restriction of an optimal alignment A of X onto Y is a feasible local alignment, so a least-weight local alignment A′ has weight at most k. Since all non-match operations cost at least 1, the unweighted costs of A and A′ are also at most k; let c₁ and c₂ be the unweighted costs of A′ before and after its point in row x, so c₁ + c₂ ≤ k. Along any alignment, the offset (column minus row, measured from the diagonal through the start of the window, or through its end) changes by at most the unweighted cost.

Left. Suppose that A and A′ have no common point (x_ℓ, y_ℓ) ≤ (x, y). If i > 0, minimality of i gives x − i ≥ 6k + 2, so y ≥ x − k > i + k ≥ y_s, and the parts of A and A′ that align onto Y(y_s..y] are disjoint. The compression lemma of [1] (Lemma 4.5, a statement about unweighted costs of arbitrary alignments) gives |LZ(X(i..x])| ≤ |i − i′| + 2k + 2c₁ + 1, where i′ is the row of A at column y_s and |i − i′| ≤ |i − y_s| + |y_s − i′| ≤ 2k. So |LZ(X(i..x])| ≤ 6k + 1 and |LZ(X(i − 1..x])| ≤ 6k + 2, against the choice of i. If i = 0, both alignments start at (0, 0).

Right. Suppose that A and A′ have no common point (x_r, y_r) ≥ (x, y), and j < |X|. Then j − x ≥ 6k + 2, and the parts of A and A′ that align onto the columns from y to the end of A′ are disjoint. Lemma 4.5 of [1], applied with these alignments and the fragment X(x..j], gives |LZ(X(x..j])| ≤ |x − x″| + 2k + 2c₂ + 1, where x″ is the row of A at column y and |x − x″| ≤ (k + c₁) + k, since A′ starts with offset at most k and has cost c₁ up to (x, y). Hence |LZ(X(x..j])| ≤ 4k + 1 + c₁ + 2c₂ ≤ 6k + 1, and |LZ(X(x..j + 1])| ≤ 6k + 2, against the choice of j. If j = |X|, both alignments end at (|X|, |Y|).

Between the two common points, both A and A′ are least-weight paths, so exchanging the parts gives an optimal alignment of X onto Y through (x, y), or a least-weight local alignment through (x, y). For the converse direction the same counts hold with the roles of A and A′ exchanged. ∎

**Lemma 3 (fixed ends).** Let lo ≤ hi be the range of allowed starts and elo ≤ ehi the range of allowed ends. Add a fresh symbol # with w(#, c) = 1 for every c ∈ Σ and deletion cost 1, and set X″ = #^{hi−lo} X(i..j] #^{ehi−elo} and Y″ = Y(lo..ehi]. A pad block can absorb t ≤ hi − lo characters of Y at cost exactly hi − lo and never at less; absorbing more costs at least hi − lo plus the excess e. Hence ed_w(X″, Y″) ≤ (hi − lo) + (ehi − elo) + k ≤ 5k. Moreover, the part of an optimal alignment of X″ onto Y″ that aligns X(i..j] satisfies the counting in the proof of Lemma 2: the excess e is added to the start offset and taken off the weight, which gives 2k + e + 2k + 2(k − e) + 1 ≤ 6k + 1 on the left and the same bound on the right, so Lemma 2 applies to it in both directions.

The local strings have LZ77 factorizations of O(k log² n) phrases [1]. The local instance (X″, Y″) is solved with the dynamic algorithm of [3, Theorem B.18] (trade-off parameter 1, threshold 5k). It starts from a one-character string and builds X″ by one copy-paste per LZ77 phrase, or O(log n) copy-pastes for a self-overlapping phrase, in Õ(k²) time each. It is then queried with the O(k) edits of an optimal unweighted alignment of X″ onto Y″. That alignment comes from the compressed diagonal-transition algorithm used in [1] in Õ(k²) time. The query returns an optimal weighted alignment in Õ(k²) time, so a local instance costs Õ(k³) time and no queries. Testing a candidate anchor uses three such instances. For integer weights at most W, the local instance is solved instead with the algorithm of [4, Theorem 7.6], which takes O(min{K² W log² n, K^{2.5} log³ n}) time plus O(K² log n) operations of the PILLAR interface (longest common prefix and suffix of two fragments, character access, length) on X″ and Y″, where K = ed_w(X″, Y″) ≤ 5k; it is stopped once the time bound for K = 5k is exceeded. The pads keep the weights integral. PILLAR access to X″ and Y″ comes from the dynamic structure of [3, Lemma B.16] over the string X″ · Y″, which is built from a one-character string by Õ(k) copy-pastes along the LZ77 phrases (O(log n) for a self-overlapping phrase), at O(log n (log log n)^{O(1)}) time per block edit and per operation. A local instance then costs Õ(k + min{W k², k^{2.5}}) time. Two copies of the whole algorithm, one for each term of the minimum, run side by side, and the first answer is taken.

In the cost accounting of [1], the time per level grows as the cube (or W times the square, or the power 2.5) of the threshold instead of the square; the argument goes through with the factor r⁹ of the time budget replaced by r¹³, because d₁^p + d₂^p ≤ (d₁ + d₂)^p for p ≥ 1 and the geometric sums change only in their constants. In the base case |X| = 1, the answer is the least of the deletion of X[1] and the substitution or match of X[1] with one character of Y, plus the insertion of all other characters of Y; it reads the |Y| + 1 ≤ 3d characters of Y, since ed_w(X, Y) ≥ ed(X, Y) ≥ max(1, |Y| − 1). If X is empty, the answer is the total insertion cost of Y, with |Y| ≤ d queries.

## Assuming

- The quantum LZ77 factorization ([1], Theorem 1.2), the compression lemma ([1], Lemma 4.5), the LZ77 size bounds ([1], Fact 2.3), the compressed diagonal-transition algorithm ([1], Theorem 3.1) and the token scheduling of the recursion ([1], Section 4.1).
- The dynamic bounded weighted edit distance algorithm with block edits ([3], Theorem B.18) and the dynamic PILLAR structure ([3], Lemma B.16), initialized with a one-character string.
- The PILLAR algorithm for integer weights ([4], Theorem 7.6).

## Lean

The folder `lean/` (library `WeightedEdit`, Lean 4 with Mathlib) checks the following with the standard axioms only; `axioms.txt` lists them. Weighted edit distance is defined by its dynamic program (`ed`), alignments as lists of operations.

- Capping and comparison: `ed_le_iff_ed_cap_le`, `ed_eq_of_ed_cap_le` (capping the weights at k+1 keeps the pairs at distance at most k and their distances), `weighted_comparison`, `ed_map_le`.
- Base case of the recursion: `ed_unit_ge_sub`, `ed_unit_ge_sub'` (the unweighted distance is at least the difference of the lengths; with `ed_mono` and `unit_le_of_normalized` this bounds `ed_w` from below for normalized weights).
- `ed_unit_ge_max`: with no letter in common the unweighted distance is at least the larger length (pad blocks of Lemma 3).
- `left_count`, `right_count`, `fixed_end_count`: the counting inequalities of Lemmas 2 and 3, each at most 6k + 1.
- `power_split` (d₁^p + d₂^p ≤ (d₁ + d₂)^p for p ≥ 1) and `geom_sqrt_le` (the thresholds that double): the arithmetic of the time budget per level.
- Content: `unit_normalized`, `cap_strict` (capping changes a distance above k).
- `Exchange`: alignments as lattice paths and the exchange step (`exchange`: two least-cost paths through the same two points can swap their middle parts).
- `Paths`, `Window`: points on alignment paths, the offset bound `offset_le`, `offset_diff_le` (the offset changes by at most the unweighted cost), splitting at a column or a row, and `restrict_through` (the part of a cheap alignment inside a window is a local alignment).
- `LZ`: the size of the LZ77 factorization (`lzSize`, `lzGrowth_lzSize`: one more character adds at most one phrase, `lzSize_id`, `lzSize_const_le`).
- `Anchors`, `AnchorWindow`, `AnchorConverse`: Lemma 2 (weighted anchors) in both directions, `left_common_point`, `right_common_point`, `anchor_forward`, `anchor_converse`, `anchor_exists`. The compression lemma of [1] (Lemma 4.5) is the hypothesis `LZCompressionLemma`; `weighted_anchor_instance` shows that it can hold.
- `Pad`: Lemma 3 (pad blocks) as `pad_cost_le`, `pad_cost_ge`, `pad_cost_eq`, `pad_cost_ge_len`, with the examples `pad_cost_eq_example`, `pad_cost_excess_example`.
- `Budget`: the time budget of the recursion, `level_le` (one level costs at most C d^p) and `total_le` (L levels), with the examples `valid_example`, `level_example`.
- `PMCost`: the query and time bounds of the pattern-matching reduction.

## Checks

`sim/anchor_check.py` checks Lemmas 2 and 3 by exhaustive dynamic programming on random compressible strings with random integer weights: length 160 with weights in [1, 4], and length 360 with weights in [1, 2] and one random edit, where most windows are proper (i > 0 or j < |X|). One least-weight local alignment is sampled at random among the ties. The first direction of Lemma 2 is checked for the free-end window and for the padded fixed-end instance, and the converse for the padded instance, with the window constant 6 and with the smaller constant 1. The script also checks the metric example above, where a fixed window gives an anchor that lies on no optimal alignment. Run: `python3 sim/anchor_check.py 6 60 pad long`.

Not formalized: the assembly of Theorem 1 (the recursive algorithm, its quantum search steps and the correctness of its base cases) is a written proof (Claim). Lean covers the lemmas listed above, with the assumed statements named in "Assuming".

## References

1. D. Gibney, C. Jin, T. Kociumaka, S. V. Thankachan. Near-optimal quantum algorithms for bounded edit distance and Lempel-Ziv factorization. SODA 2024, 3302-3332. arXiv:2311.01793.
2. A. Cassis, T. Kociumaka, P. Wellnitz. Optimal algorithms for bounded weighted edit distance. FOCS 2023, 2177-2187.
3. I. Boneh, E. Gorbachev, T. Kociumaka. Bounded weighted edit distance: dynamic algorithms and matching lower bounds. ESA 2025. arXiv:2507.02548.
4. E. Gorbachev, T. Kociumaka. Bounded edit distance: optimal static and dynamic algorithms for small integer weights. STOC 2025, 2157-2166. arXiv:2404.06401.
5. J. Wang. Bounded weighted edit distance with metric costs. arXiv:2611.13984.

## Use of AI

The proofs, the scripts and this text were produced with Claude Opus 5.5.
