# Parameterized pattern matching in the plain quantum query model: a lower bound

Written 26 Dec 2026.

Parameterized matching: a pattern P of length m parameterized-matches a window of the text T of length n if one bijection of the alphabet maps the pattern onto the window. Two strings match if and only if their previous-occurrence encodings are equal (the encoding of a position is the distance to the previous occurrence of its symbol in the string, or 0).

The known quantum algorithm [1] uses Õ(√n + √m) queries for patterns that are not parameterized-periodic, **given oracle access to the previous-occurrence arrays of T and P**. This folder treats the *plain model*, in which only T and P are queried.

**Theorem 1 (lower bound).** Let m ≥ 6, N = ⌊n/m⌋ − 1 ≥ 1, and let the alphabet have at least m + n symbols. Every bounded-error quantum algorithm that decides whether P* = (0, 0, 1, 2, …, m − 3) parameterized-matches some window of T, with T accessed by queries and P* known in advance, needs Ω(√(n/m) · m^{2/3}) = Ω(√n · m^{1/6}) queries. The pattern P* is not parameterized-periodic.

**Consequence.** In the plain model Õ(√n + √m) queries are not possible when m^{1/6} exceeds every polylogarithmic factor, so the previous-occurrence arrays of [1] carry a polynomial amount of information. The algorithm of [1], run on plain oracles with each previous-occurrence value found by maximum finding in O(√m) queries, uses Õ(√(nm)) queries.

**Status: Proof.paper.** The proof is below; the construction is checked by an exhaustive script. No Lean. The bound is for the plain model with queries counted; time is not bounded.

## Before and after

| Problem | Previous best bound | After |
|---|---|---|
| Quantum queries, parameterized matching, aperiodic pattern, plain model | Õ(√(nm)) (from [1] with maximum finding for each previous-occurrence value); lower bound Ω(√n + m^{2/3}) from exact matching and a single window (element distinctness [2]) | Ω(√n · m^{1/6}) |
| Single window (n = m), aperiodic pattern | Õ(m^{2/3}) by a walk on pairs (Section 3) | Ω(m^{2/3}) (element distinctness, Section 2) |

## 1. The matching windows of P*

A window x of length m matches P* if and only if x_0 = x_1 and x_1, …, x_{m−1} are pairwise distinct, because the previous-occurrence encoding of P* is (0, 1, 0, …, 0).

P* is not parameterized-periodic: for 1 ≤ s ≤ m/2 the string P*[0..m−s) has its second symbol equal to the first, while P*[s..m) has all symbols distinct.

## 2. Proof of Theorem 1

Put M = m − 2. For y ∈ [r]^M with r ≥ M, let ED(y) = 1 if y has M distinct symbols and ED(y) = 0 otherwise (total element distinctness). Any bounded-error quantum algorithm for ED needs Ω(M^{2/3}) queries when r ≥ M [2].

**Construction.** Choose symbols q₀, …, q_{N−1} and z₁, z₂, … that are pairwise distinct and outside [r]. For y¹, …, y^N ∈ [r]^M let

T = q₀ q₀ y¹ · q₁ q₁ y² · … · q_{N−1} q_{N−1} y^N · z₁ z₁ z₂ z₂ …,

cut at length n. Block k occupies positions (k−1)m, …, km − 1 (blocks counted from 1; positions from 0).

**Lemma 1.** P* matches the window at a if and only if a = (k−1)m for some k and y^k has M distinct symbols.

*Proof.* A matching window starts with two equal symbols, T_a = T_{a+1}. The adjacent equal pairs of T are the pairs (q, q) at the block starts, the pairs (z, z) of the padding, and the pairs y^k_i = y^k_{i+1} inside a block; the symbols q, z are fresh, so a block start never continues into an equal pair across a block boundary.

- Window at a block start a = (k−1)m: it equals q_{k−1} q_{k−1} y^k. By Section 1 it matches if and only if q_{k−1} differs from the symbols of y^k (true) and y^k has distinct symbols.
- Window at a padding pair z_j z_j: the following m − 2 ≥ 4 symbols contain the next padding pair z_{j+1} z_{j+1}, whose two equal symbols both lie among x_1, …, x_{m−1}. No match. (If fewer than m symbols remain the window does not exist.)
- Window starting inside the y-part of block k with T_a = T_{a+1}: here a ≥ (k−1)m + 2 and a + 1 ≤ km − 1, so a + m − 1 ≥ km + 1 and the window contains the whole next pair (q_k, q_k), or the first padding pair when k = N, at positions j and j + 1 with j ≥ 2. Then x_1, …, x_{m−1} repeats a symbol. No match.
- No other position has T_a = T_{a+1}. ∎

**Reduction.** A query to T is a constant (a q or z symbol) or one query to one y^k. So an algorithm that decides whether some window matches P* decides OR_N(ED(y¹), …, ED(y^N)), with the same number of queries.

**Composition.** For Boolean functions f and g, where g may be partial and have an arbitrary input alphabet, Q(f ∘ g^N) = Ω(Q(f) · Q(g)) [3, Corollary 5.6], by the composition of the negative-weight adversary bound of [4], [3]. With f = OR_N, Q(OR_N) = Θ(√N), and g = ED_M, Q(ED_M) = Ω(M^{2/3}), this gives Ω(√N · M^{2/3}). Since N = Θ(n/m) and M = Θ(m), the bound is Ω(√(n/m) · m^{2/3}). ∎

`sim/lb.py` checks Lemma 1 on 3000 random instances against brute force (all matching positions of the text, compared with the predicted positions).

## 3. Upper bounds in the plain model

- **One window, Õ(m^{2/3}).** The window x matches P if and only if for all positions u < v, [P_u = P_v] = [x_u = x_v]. A quantum walk on r-subsets of the positions that stores (u, P_u, x_u), with marked fraction (r/m)², spectral gap 1/r and one query per update, checks this in O(r + (m/r)√r) = O(m^{2/3}) queries, like element distinctness [5].
- **All windows, Õ(√(nm)).** Grover search over the alignments, with each previous-occurrence value found by maximum finding [6] in O(√m) queries.

**Remark.** Combining block-wise search with the window test gives Õ(√n · m^{1/6}) queries if the pattern has a small set of position pairs that rules out all shifts of an occurrence by at most m/2. For P* one pair suffices. For all parameterized-aperiodic patterns of length at most 9 a set of at most two pairs exists in one of the two directions; for longer patterns this is not proved.

## References

1. R. Shah, L. Sthapit. Quantum algorithm for parameterized aperiodic pattern matching. arXiv:2611.35397, 2026.
2. A. Ambainis. Polynomial degree and lower bounds in quantum complexity: collision and element distinctness with small range. Theory of Computing 1, 2005.
3. T. Lee, R. Mittal, B. W. Reichardt, R. Špalek, M. Szegedy. Quantum query complexity of state conversion. FOCS 2011. arXiv:1011.3020.
4. P. Høyer, T. Lee, R. Špalek. Negative weights make adversaries stronger. STOC 2007. arXiv:quant-ph/0611054.
5. A. Ambainis. Quantum walk algorithm for element distinctness. SIAM J. Comput. 37(1), 2007. arXiv:quant-ph/0311001.
6. C. Dürr, P. Høyer. A quantum algorithm for finding the minimum. arXiv:quant-ph/9607014, 1996.

## Use of AI

Claude Sonnet 5.5 (Anthropic) was used to explore approaches, to develop and check the proof, and to write the scripts and the text.
