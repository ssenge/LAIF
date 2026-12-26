# Quantum triangle listing by vertex sampling

Written 26 Dec 2026.

**Setting.** G is a simple undirected graph on n vertices with t triangles, given by its adjacency matrix: one query returns whether two vertices are adjacent. The task is to output all triangles of G. Costs are numbers of queries; time and QRAM are not considered.

**Assumed finder, F(α).** Every simple undirected graph H on s vertices can be searched for a triangle with Õ(s^α) queries: the algorithm outputs a triangle of H or reports that there is none, and errs with probability at most 1/3 on every input. This holds for α = 5/4 [1] and, with a polynomially smaller exponent α = 5/4 − δ, δ = 1/7328, by [2].

| | Problem | Previous best bound | This folder | Status |
|---|---|---|---|---|
| Thm 1 | list all t triangles | Õ(n^{5/4} t^{7/12} + n^{7/6} t^{7/9}) [4], stated as time with QRAM, with the same bound for queries up to polylogarithmic factors | Õ(n^α t^{1−α/3} + t√n) given F(α) | Proof.paper, assuming F(α) |
| Cor 2 | the same for t = Θ(n) | Õ(n^{35/18}) [4]; the gap to Ω(n^{3/2−o(1)}) [5] is stated as open in [5] | Õ(n^{11/6}) for α = 5/4; Õ(n^{11/6 − 1/10992}) for α = 5/4 − 1/7328 | Proof.paper, assuming F(α) |

The first term n^{5/4} t^{7/12} of the previous bound is also what Theorem 1 gives for α = 5/4. For t ≤ n^{3/7} the two bounds agree. For n^{3/7} < t ≤ n^{9/5} Theorem 1 gives Õ(n^{5/4} t^{7/12}), below the second term of [4]. The bound of Theorem 1 is below the trivial n² only for t < n^{9/7}, and it stays above the lower bound of [5] for listing a constant fraction of Θ(n) triangles.

## 1. The algorithm

R is a set of removed pairs, stored classically. For a vertex set S, the graph H = G[S] ∖ R has an oracle that answers 0 on pairs in R and otherwise queries G, so one query to H costs one query to G.

**Procedure LIST(p, N).** Start with R = ∅ and an empty output. Repeat N times: draw S by including every vertex independently with probability p. Then, as long as H = G[S] ∖ R contains a triangle:
1. run the finder on H (with O(log n) repetitions, and check the returned triangle (a, b, c) with 3 queries);
2. find W = {w : aw, bw ∈ E ∖ R} by repeated Grover search over the n − 2 vertices w, until the search certifies that no marked vertex is left; output the triangles {a, b, w} for w ∈ W;
3. add the pair ab to R.

**Procedure LIST-ALL.** For t̃ = 1, 2, 4, …: run LIST(t̃^{−1/3}, ⌈c t̃ ln n⌉) with R and the output kept from earlier runs, and stop the run as soon as it has performed more than 2t̃ + 1 loop iterations. Output the triangles found and stop at the first run that is not stopped early.

## 2. Correctness

Call a triangle *listed* when one of its edges is in R.

**Lemma 1.** (a) Every triangle is output at most once, and a triangle is output exactly when its first edge enters R. (b) Every iteration outputs at least one triangle, so the number I of iterations is at most t. (c) With c_i = |W| in iteration i, Σ c_i is the number of triangles output, so Σ c_i ≤ t.

*Proof.* Let e be the first edge of a triangle T to enter R. At that moment the other two edges of T are not in R, so T is {a, b, w} with w ∈ W and is output. For every later iteration with a pair ab ∈ T, the vertex completing T fails the test aw, bw ∈ E ∖ R, because e ∈ R. This gives (a) and (c). The triangle (a, b, c) returned by the finder has no edge in R, so c ∈ W and c_i ≥ 1, which gives (b). ∎

**Lemma 2 (coverage).** In a call LIST(p, N) with N ≥ p^{−3} (c' ln n) every triangle of G is listed at the end with probability at least 1 − n^{−c'}, whatever happened before the call.

*Proof.* Let T be a triangle that is not listed at the start of sample j. The sample S_j is drawn independently of the history, and T ⊆ S_j with probability p³. In that case T is in H when the loop starts. The loop ends only when H has no triangle. R only grows, so at the end of the loop an edge of T has entered R, and T is listed. Hence T stays unlisted after sample j with probability at most 1 − p³ and after N samples with probability at most (1 − p³)^N ≤ n^{−c'}. ∎

By Lemma 2 and a union bound over at most n³ triangles, the first run that is not stopped early lists all triangles with probability at least 1 − 1/n, for a suitable constant c. This does not depend on t̃. A run with t̃ ≥ t is never stopped early, since I ≤ t. The output equals the set of all triangles of G with probability 1 − 1/poly(n), and it never contains a non-triangle, because every triangle is checked.

## 3. Cost

Fix a run with parameter t̃, so p = t̃^{−1/3} and N = Θ(t̃ log n). By a Chernoff bound the sample size is at most 2pn + O(log n) in all samples, with probability 1 − n^{−c}. Each finder call costs Õ((pn + 1)^α) queries, with the error of every call amplified to n^{−c}. There are N failing calls, one at the end of each sample, and at most min{t, 2t̃ + 1} successful calls. Together this is

Õ((t̃ + min{t, t̃}) · (n t̃^{−1/3})^α) = Õ(n^α t̃^{1−α/3}).

The Grover searches in iteration i cost Õ(√(n (c_i + 1))) queries (the search of [3] with an unknown number of marked items, plus a certificate that none is left). By Lemma 1 and the Cauchy–Schwarz inequality,

Σ_i √(n(c_i + 1)) ≤ √(2n) · √(I · Σ c_i) ≤ √2 · t√n.

The first run that is not stopped early has t̃ ≤ 2 max{t, 1}. For α < 3 the costs n^α t̃^{1−α/3} of the runs form a geometric sum, which is Õ(n^α max{t, 1}^{1−α/3}). This proves Theorem 1 with the bound Õ(n^α max{t,1}^{1−α/3} + t√n). For t = n and α = 5/4 the first term has exponent 1 + 2α/3 = 11/6, and the second term, n^{3/2}, is smaller. With α = 5/4 − δ the exponent is 11/6 − 2δ/3 = 11/6 − 1/10992.

For general t = n^x the exponent is max{α + x(1 − α/3), 1/2 + x}, and the first term dominates up to x = 9/5. The previous bound has the exponent max{5/4 + 7x/12, 7/6 + 7x/9}; its second term is larger exactly for x > 3/7.

## Scope

- Query complexity only. The time of the procedure, and in particular of the finders of [1] and [2] in a model with QRAM, is not analysed.
- The bound is conditional on F(α). The case α = 5/4 uses [1]. The case α = 5/4 − δ uses the preprint [2].
- The algorithm lists all triangles. The lower bound of [5] is for listing a constant fraction of Θ(n) of them.

## Scripts

- `sim/listing_sim.py`: a classical stand-in for the procedure, with brute-force triangle search in place of the finder, on 40 seeded graphs including graphs with one heavy vertex and one heavy edge. It asserts that every triangle is output once, I ≤ t, Σ c_i equals the number of triangles output, the output is a subset of the triangles, and that all triangles are listed.
- `sim/exponents.py`: the exponents of Theorem 1 and of the previous bound as exact fractions, with asserts for the values 11/6 and 11/6 − 1/10992 at t = n, the gain 1/9, the crossover x = 3/7 between the two terms of the previous bound, and the crossover x = 9/5 of Theorem 1.

Not formalized: the whole proof is on paper only; there is no Lean file.

## Use of AI

Various frontier AI models (e.g. Claude Opus/Fable, OpenAI GPT-6.1, ...) were used throughout this research: to explore approaches, to develop and check proofs, to write the simulation scripts and the text.

## References

[1] F. Le Gall. Improved quantum algorithm for triangle finding via combinatorial arguments. FOCS 2014, arXiv:1407.0085.

[2] A. Cornelissen, A. S. Gilani, F. Le Gall, S. Patro, X. Zhou. Improved quantum triangle finding via graph collision. arXiv:2612.35061, 2026.

[3] M. Boyer, G. Brassard, P. Høyer, A. Tapp. Tight bounds on quantum searching. Fortschritte der Physik 46, 493-505 (1998), arXiv:quant-ph/9605034.

[4] S. Jiang, P. Peng. Quantum algorithms for triangle cut sparsification. ICML 2026, PMLR 306. arXiv:2606.06287.

[5] Y. Chen, A. Mukherjee, M. Yang. Quantum query lower bounds for triangle-listing and spanners. arXiv:2609.37091, 2026.
