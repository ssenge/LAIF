# Quantum pattern matching under weighted edit distance

Date: 2026-12-14. Status: Claim (written proof, not formalized).

## Problem

We are given a pattern P of length m, a text T of length n, a threshold k and oracle access to a weight function w on edit operations. The function is normalized in the sense of [3]: w(a→a) = 0, and every other substitution, insertion or deletion costs at least 1. It may be asymmetric and need not be a metric. The task (PMwWE) is to report every position i for which some fragment T[i..j) has weighted edit distance at most k from P. In the decision version we only ask whether such a position exists. Strings are accessed through a quantum query oracle.

## Result

**Theorem 1.** For normalized weights, quantum algorithms solve PMwWE as follows:

| Version | Quantum queries | Quantum time |
|---|---|---|
| reporting | Õ(k·n/√m) | Õ(k·n/√m + k⁴·n/m) |
| decision | Õ(k·√n) | Õ(k·√n + k⁴·√(n/m)) |

If all weights are at most W, the query bounds become Ô(√(W'k)·n/√m) for reporting and Ô(√(W'kn)) for decision, where W' = min(W, k+1). For integer metric weights at most W, the k⁴ term in the time can be replaced by Õ(k^{3.5}W⁴ + W'²k²).

Here Õ hides polylogarithmic factors and Ô hides factors n^{o(1)}.

| | Previous best bound | This folder |
|---|---|---|
| reporting, general weights, quantum time | Õ(k⁴·n/√m) [3, Corollary 10.8] | Õ(k·n/√m + k⁴·n/m) |
| decision, quantum queries | O(n) (read the input), Õ(k⁴·√n) implied by [3] | Õ(k·√n); Ô(√(W'kn)) for weights at most W |
| decision, lower bound | Ω(√(n/m)·√(k(m−k))) for unit weights [1, Main Theorem 4] | |

For unit weights (W' = 1) the query bound coincides with [2] up to factors n^{o(1)}. For general weights it lies within a factor √W' ≤ √(k+1) of the lower bound. The time bound improves on [3] by a factor min(k³, √m) up to polylogarithmic factors.

## Idea

The algorithm of [2] for unweighted pattern matching builds a small set S of approximate occurrences. Their alignments define a graph whose black components are runs of equal characters. Each black component outside a period cover C_S is replaced by its own sentinel character, which gives proxy strings P# and T# of compressed size Õ(k). The structural part of [1] then shows that every k-error occurrence is preserved in P# and T#. That proof uses that an occurrence is realized by an optimal alignment.

For weights we keep the construction of S unchanged, since every weighted k-occurrence is an unweighted k-occurrence. Only the period cover changes: it is taken with respect to the covering function W'·w_S in place of w_S. Everything else follows from one inequality.

**Lemma 2 (weighted comparison).** Cap the weights at k+1, w̄ = min(w, k+1), and let W' be an upper bound on all capped weights: W' = k+1 in general, and W' = min(W, k+1) if all weights are at most W. Let X be a w̄-optimal alignment of fragments P[x..x') and T[y..y'), and let A be any alignment of the same pair. Then the unweighted cost of X is at most W' times the unweighted cost of A.

*Proof.* Every edit of X costs at least 1, so the unweighted cost of X is at most its w̄-cost. By optimality, that is at most the w̄-cost of A, and every edit of A costs at most W'. ∎

Capping does not change the set of weighted k-occurrences. A w-optimal alignment of cost at most k is also w̄-optimal, because any alignment that uses an edit of cost above k already costs more than k.

The structural part is applied, as in [2], with a parameter K' = O(k) (K' = k·m^{o(1)} with the approximate gap test) that bounds the unweighted costs of the alignments in S, while the weighted occurrences have cost at most k ≤ K'. In [1, Lemma 4.22, step (3)] the unweighted inequality "cost of X ≤ cost of A" is used. With Lemma 2 the bound on the self-edit distance becomes (W'+1) times the sum of the covering weights, at most 2W' times. All other steps use only unweighted costs of X, which are at most k. The alignment A is still built from the unweighted covering function, so its cost stays at most w. The period cover and the capture threshold are taken with the scaled function W'·w_S. This function still covers S, since the covering conditions are monotone. With these choices each inequality of [1, Section 4] holds with w replaced by W'·w.

**Lemma 3 (proxy strings).** Set w#(x→y) = W' whenever x ≠ y and x or y is a sentinel. This covers a→#_c, #_c→a, #_c→#_d, ε→#_c and #_c→ε. All other weights stay w̄. Then for every fragment T[t..t'), the weighted distance of P# to T#[t..t') is at least the w̄-distance of P to T[t..t'), and the two distances are equal when the latter is at most k.

*Proof.* Map any alignment of the proxy strings back to the original strings. A match of a sentinel with itself joins two equal characters of one black component, which costs 0. Any other operation on a sentinel cost W' and now costs at most W'. For the other direction, let X be a w-optimal alignment of cost at most k. Its position is captured by S. The weighted version of [1, Proposition 4.26] shows that X matches every sentinel position with a position of the same sentinel and never edits a sentinel. So X costs the same in the proxy strings. ∎

For integer metric weights at most W, the sentinel weight W' = min(W, k+1) keeps the function a metric with values in [0..W], since min(d, c) of a metric d is a metric.

## Algorithm

The text is split into O(n/m) segments of length at most 5m/4 + k, as in [2, Main Theorem 3]. On each segment:

1. If 4K' > m, read the segment and run the classical dynamic program in O(m(m+k)) time. Here the shortcut of the unit-weight case (every position is an occurrence once k ≥ m) does not apply, and the dynamic program replaces it.
2. Otherwise, run the loop of [2, Theorem 6.32] with unweighted thresholds. It returns a set S of O(log m) alignments of unweighted cost O(k) that captures every unweighted k-occurrence, and therefore every weighted one. For general weights the gap test inside the loop is the exact bounded edit distance algorithm of [4] with threshold 2k, stopped after the time and query budget for distance 2k with answer "no". It is called from quantum minimum finding over Õ(k) candidate blocks, which takes Õ(k√m) queries and Õ(k√m + k^{2.5}) time. For weights at most W the approximate gap test of [2] keeps the loop at Ô(√(km)) queries.
3. Build the period cover with the covering function W'·w_S, of total weight Õ(W'k), by [1, Proposition 6.5 and Lemma 6.6], which accept any covering function given by interval sums. This takes Õ(√(W'km)) queries and Õ(√(W'km) + W'²k²) time. Then build the xSLP of P# and T# of size Õ(W'k) as in [2].
4. Run the PILLAR algorithm of [3, Main Theorem 2] on P#, T# and the sentinel weights. This takes O(k⁴ log²(mk)) time for general weights and Õ(k^{3.5}W⁴) for integer metric weights.

Reporting runs this on all segments. Decision runs Grover search over the segments.

## Lean

The folder `lean/` (library `WeightedEdit`, Lean 4 with Mathlib) checks the following with the standard axioms only; `axioms.txt` lists them. Weighted edit distance is defined by its dynamic program (`ed`), alignments as lists of operations.

- `weighted_comparison` (Lemma 2), with `unit_le_of_normalized`, `le_mul_unit` and `cap_normalized`.
- `ed_le_iff_ed_cap_le`, `ed_eq_of_ed_cap_le`: capping the weights at k+1 keeps the pairs at distance at most k and their distances.
- `ed_map_le` (Lemma 3, first part): if every proxy operation costs at least the decoded operation, the proxy distance is at least the decoded distance.
- `seg_read_le`, `decision_le`, `reporting_le`, `general_weights_le` (Theorem 1, query bounds): in a cost model where search over segments and the per-segment bounds of [2, Theorem 6.32] and [1, Proposition 6.5, Lemma 6.6] enter as hypotheses, the read-all case fits the per-segment bound, and the totals are √2·S·A·√(W'kn) for decision and 2A·√(W'k)·n/√m for reporting, with √(W'kn) ≤ √2·k√n for general weights.
- Content: `weighted_comparison_nonvacuous` (two alignments of one pair with unweighted costs 1 and 2), `cap_strict` (capping changes a distance above k), `improves_previous` (for k ≥ 2 and m ≥ 4 the reporting time is below the previous bound).

## Scope

- The proof adapts [1, Section 4] and [2, Theorem 6.32] and is written out in full only for the changed steps. The adaptation of [1, Section 4] (the scaled covering function and the inequalities of Lemma 4.22 and Proposition 4.26 with weights) and the equality part of Lemma 3 are not formalized.
- Assuming: [1, Section 4] (Lemmas 4.11, 4.18, 4.22, 4.23, Proposition 4.26, Lemma 4.27, Theorem 4.29); [1, Proposition 6.5, Lemma 6.6]; [2, Theorem 6.32, Corollary 6.21, Lemma 4.16]; [3, Main Theorem 2]; [4, Theorem 1.1].
- For general weights the query bound is within a factor √W' ≤ √(k+1) of the lower bound for unit weights.

## References

1. T. Kociumaka, J. Nogler, P. Wellnitz. On the communication complexity of approximate pattern matching. STOC 2024. arXiv:2403.18812.
2. T. Kociumaka, J. Nogler, P. Wellnitz. Near-optimal-time quantum algorithms for approximate pattern matching. arXiv:2410.06808.
3. P. Charalampopoulos, T. Kociumaka, P. Wellnitz. Pattern matching under weighted edit distance. FOCS 2025. arXiv:2510.17752.
4. D. Gibney, C. Jin, T. Kociumaka, S. V. Thankachan. Near-optimal quantum algorithms for bounded edit distance and Lempel-Ziv factorization. SODA 2024. arXiv:2311.01793.

## Use of AI

The result and this text were produced with Claude Opus 5.5.
