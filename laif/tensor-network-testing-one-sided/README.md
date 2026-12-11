# Bounds for testing tree tensor network states with one-sided error

9 December 2026, upper bound for well-conditioned matrix product states 11 December 2026

**Problem.** Copies of an unknown pure state |ψ⟩ on the vertices of a tree G with n vertices are given. A tester must accept with probability 1 if |ψ⟩ is a tree tensor network state (TTNS) of bond dimension at most r on G, and reject with probability at least 1/3 if |ψ⟩ is ε-far from every such state in trace distance (one-sided error). Matrix product states (MPS) are the case where G is a path. The copy complexity is O(nr²/ε²) [1, 2]. For r ≥ 2 + log n, it was shown in [1] that Ω(nr²/(ε² log n)) copies are necessary with one-sided error, and for r ≥ C log n a lower bound of Ω(nr²/(ε² log²(nr))) holds even with two-sided error [5]. For constant r the best previous one-sided lower bound is Ω(√(nr) + r²) [3, as stated in 1], and [1] asks whether O(√n) copies could suffice.

**Results.** Write m = n − 1 for the number of edges.

| | Previous best bound | This folder |
|---|---|---|
| One-sided testing of TTNS(G, r), every r ≥ 2 | Ω(nr²/(ε² log n)) for r ≥ max(50, 1 + log(4m)) [1]; Ω(√(nr) + r²) for every r [3] | Ω(n^(1−1/r) r²/ε²) for every r ≥ 2 (Theorem 1) |
| r ≥ log₂ n | Ω(nr²/(ε² log n)) [1]; Ω(nr²/(ε² log²(nr))) for r ≥ C log n, also two-sided [5]; O(nr²/ε²) [1] | Θ(nr²/ε²) (Corollary 2) |
| One-sided testing of MPS of bond dimension r, inputs whose r-th Schmidt coefficient is at least β at every cut | O(nr²/ε²) [1, 2] | O(1/ε² + r log(r + 1)/β), independent of n (Theorem 3) |

For every constant r ≥ 3 this exceeds √n, so O(√n) copies do not suffice for one-sided testing at bond dimension 3 or more. For r = 2 the bound is Ω(√n), which matches the √n copy complexity shown in [1] for products of bipartite states of Schmidt rank at most 2.

Theorem 3 shows that the n-dependence of one-sided testing comes from small Schmidt coefficients: the hard instance above has β of order ε²/n.

**Status.** Claim. The edge rejection lemma (on words) and all scalar steps are checked in Lean (`lean/`); the reduction to rank tests and the distance of the hard instance are taken from [1]. `sim/` checks the rejection bound by exact enumeration and Monte Carlo. Theorem 3 is a Claim with a written proof; its telescoping, its decreasing-chain step and its scalar bound are checked in Lean, and `sim/wellcond.py` checks its type lemma by Monte Carlo.

## Setting

The hard instance is the one of [1, Section 4]. Every vertex v carries (C^d)^⊗deg(v) with d ≥ 2r − 1, one factor per incident edge. On every edge e the state is

|φ⟩ = √(1 − δ) |1⟩|1⟩ + √(δ/(d − 1)) Σ_{j=2..d} |j⟩|j⟩,  δ = 4ε²/m,

and φ_G is the tensor product of these edge states. For ε ∈ (0, 1/√6] the state φ_G is ε-far from TTNS(G, r) [1, Lemma 4.1 and Eq. (17)]. Every one-sided test with N copies accepts φ_G with probability at least Pr[LDS(x) ≤ r]^m [1, Lemma 4.2 and Eq. (19)], where x is a word of N independent letters drawn from p = (1 − δ, δ/(d − 1), ..., δ/(d − 1)) and LDS is the length of the longest strictly decreasing subsequence (weak Schur sampling and the rank test of [4]).

## Proof

**Lemma (edge rejection).** Pr[LDS(x) ≥ r + 1] ≤ C(N, r) δ^r / r! ≤ (Nδ)^r/(r!)².

*Proof.* A strictly decreasing subsequence has distinct letters, so it contains the dominant letter 1 at most once. If LDS(x) ≥ r + 1, some r positions carry letters from {2, ..., d} in strictly decreasing order. For a fixed set of r positions this has probability C(d − 1, r)(δ/(d − 1))^r ≤ δ^r/r!: the letters at the r positions are independent, each tail letter has probability δ/(d − 1), and an r-set of distinct tail letters can be placed in decreasing order in one way. A union bound over the C(N, r) position sets and C(N, r) ≤ N^r/r! finish the proof.

**Theorem 1.** Let r ≥ 2, ε ∈ (0, 1/√6] and N ≤ m^(1−1/r) r²/(8e²ε²). Then every one-sided test with N copies accepts φ_G with probability at least 3/4. Hence one-sided testing of TTNS(G, r) needs more than m^(1−1/r) r²/(8e²ε²) copies.

*Proof.* Put μ = Nδ = 4ε²N/m. The condition on N gives μ ≤ (r/e)² m^(−1/r)/2, so μ^r ≤ (r/e)^(2r)/(2^r m) ≤ (r!)²/(4m), using r! ≥ (r/e)^r and 2^r ≥ 4. By the lemma each edge rejects with probability q ≤ μ^r/(r!)² ≤ 1/(4m). So the acceptance probability is at least (1 − q)^m ≥ 1 − mq ≥ 3/4. A test that accepts φ_G with probability at least 3/4 rejects it with probability at most 1/4, which is below the required 1/3.

**Corollary 2.** For r ≥ log₂ m one has m^(−1/r) ≥ 1/2, so Theorem 1 gives a lower bound of m r²/(16e²ε²) = Ω(nr²/ε²) copies. Together with the O(nr²/ε²) upper bound of [1], the one-sided copy complexity of testing TTNS(G, r) is Θ(nr²/ε²) for r ≥ log₂ n.

The lower bound in [1] bounds, by a Chernoff estimate and a union bound over the edges, the number of tail letters at the worst edge, which is of order log m; this is why it needs r ≥ 1 + log(4m). The lemma above bounds the expected number C(N, r)δ^r of tail r-sets directly, which removes both the condition and the log n factor.

## Upper bound for well-conditioned matrix product states

Here G is a path with sites 1, ..., n, and cut k separates sites 1, ..., k from the rest. For N copies of ψ the test measures, for every cut k, weak Schur sampling on the N copies of sites 1, ..., k and accepts if every outcome λ has at most r rows. The projectors of different cuts commute [2, Lemma 29], and the test accepts every matrix product state of bond dimension at most r with probability 1. Write ε² = 1 − max_h |⟨h|ψ⟩|² over such states h.

**Theorem 3.** Let r ≥ 1 and let the r-th largest squared Schmidt coefficient of ψ be at least β > 0 at every cut where both sides have dimension greater than r. At the other cuts the Schmidt rank is at most r, the cut test always accepts and the truncation below changes nothing, so these cuts are left out of the argument. Put b = β/16. If N ≥ 50 and Nb ≥ e, the test accepts ψ with probability at most

exp(−N min(ε², β/4)) + r(1 + ln(Nb))/(Nb) + 2r e^(−Nβ/64) + e^(−N/25).

Hence N = O(1/ε² + r log(r + 1)/β) copies give rejection probability at least 2/3 for every such ε-far ψ, with no dependence on n.

*Proof.* (i) Truncation chain. Let φ_0 = ψ and φ_k = (Q_k ⊗ I)φ_(k−1), where Q_k projects onto the top r left Schmidt vectors of φ_(k−1) at cut k. The projectors are nested, so φ_(n−1) is a matrix product state of bond dimension at most r up to normalization and ε² ≤ U := 1 − ‖φ_(n−1)‖². Write U_(<k) = 1 − ‖φ_(k−1)‖² and u'_k for the weight that φ_(k−1)/‖φ_(k−1)‖ has outside the top r Schmidt vectors at cut k. Let K be the largest index with U_(<K) ≤ β/4 (K = n − 1 if U ≤ β/4) and drop the cuts after K, which can only raise the acceptance. Since ‖ψ − φ_(k−1)‖ = √U_(<k) ≤ √β/2, the inequality of Weyl for singular values gives every one of the top r Schmidt coefficients of φ_(k−1) at cut k a square of at least β/4, also after normalization. For k < K one has u'_k ≤ (β/4)/(1 − β/4) ≤ 1/3.

(ii) One cut at a time. Write ψ_k = φ_k/‖φ_k‖ and A_k for the acceptance of ψ_k by the cuts k + 1, ..., K. The projector Q^⊗N onto copies whose first site block lies in the range of Q commutes with every cut projector and is accepted by the first cut, so A_(k−1) ≤ s_k A_k + B_k with s_k = (1 − u'_k)^N. Here B_k is the probability that a word of N letters drawn from the Schmidt spectrum of ψ_(k−1) at cut k contains at least one letter outside the top r and has its longest strictly decreasing subsequence of length at most r (weak Schur sampling [4]).

(iii) Type lemma. Order the letters so that the letters outside the top r are largest and the top r letters are decreasing. Consider a word with at least one such letter and at least c ≥ Nb copies of each top letter, in uniformly random order. With probability at least 1 − δ a fixed outside letter lies before the last δN positions. Split those positions into r blocks of length δN/r; block t misses the t-th largest top letter with probability at most e^(−δc/r). If no block misses its letter, the word has a strictly decreasing subsequence of length r + 1. With δ = r ln(Nb)/(Nb) the acceptance of such a word is at most η = r(1 + ln(Nb))/(Nb). Given j ≤ N/2 outside letters, the top letters are independent with weights at least β/4, so a count below Nb has probability at most r e^(−Nβ/64), and for k < K at least one outside letter and more than N/2 of them occur together with probability at most (1 − s_k)e^(−N/25): given at least one outside letter, their number is at most 1 plus a binomial variable with N − 1 trials and success probability at most 1/3, and N ≥ 50. Hence B_k ≤ (1 − s_k)(η + r e^(−Nβ/64) + e^(−N/25)) for k < K and B_K ≤ (1 − s_K)η + r e^(−Nβ/32).

(iv) Telescoping. Unrolling (ii) gives A_0 ≤ Π s_k + Σ_k (1 − s_k)(Π_(l<k) s_l)(η + ...) + r e^(−Nβ/32) ≤ Π s_k + η + r e^(−Nβ/64) + e^(−N/25) + r e^(−Nβ/32), and Π s_k = (1 − U_(≤K))^N ≤ exp(−N min(ε², β/4)).

## Scope

- The hard instance needs local dimension at least (2r − 1)^deg(v) at vertex v, as in [1] and the earlier MPS lower bounds [1, 2, 3]. For MPS this is (2r − 1)² at inner sites; the end sites can be padded to the same dimension. MPS with fixed small physical dimension, for example qubits, are not covered.
- For constant r the bound is n^(1−1/r); whether one-sided testing at constant r needs a number of copies linear in n stays open. At r = 2 the product instance cannot give more than √n [1].
- Theorem 3 covers matrix product states on a path; trees are not treated. Its β-dependence is not shown to be tight.
- Only one-sided error is treated. With two-sided error the lower bound of [5] applies for r ≥ C log n, and for constant r the best two-sided bound stays Ω((√(nr) + r)/ε²) [3].

## Lean

`lean/TTNSTest/Basic.lean` and `lean/TTNSTest/Words.lean` (Lean 4 with Mathlib; build with `lake build TTNSTest`):

- `T_le`: for letter weights q ≥ 0, the total weight of strictly decreasing sequences of length r with letters below a is at most (Σ_{b<a} q_b)^r/r!. With q the tail weights this is the bound δ^r/r! for a fixed set of positions. Non-vacuity: `T_example` evaluates a case with three decreasing pairs against the bound 9/2.
- `word_bound`: for letter weights p ≥ 0 summing to 1 over the alphabet {0, ..., m − 1}, the total weight of words of length N with a strictly decreasing subsequence of length r + 1 is at most C(N, r) times the weight of strictly decreasing sequences of r letters other than 0. It rests on `marg` (letters outside a set of positions sum out), `sum_seq` (the weight of strictly decreasing sequences, computed exactly) and `card_strictMono_le` (at most C(N, r) increasing position maps). Non-vacuity: `rej_example` exhibits a word with a decreasing subsequence of length 2.
- `edge_le`: C(N, r)δ^r/r! ≤ (Nδ)^r/(r!)².
- `pow_div_exp_le_factorial`: (r/e)^r ≤ r!.
- `lower_bound`: for m ≥ 1, r ≥ 2, ε > 0 and N ≤ m^(1−1/r) r²/(8e²ε²), (1 − C(N, r)(4ε²/m)^r/r!)^m ≥ 3/4. Non-vacuity: `lower_bound_sat` shows the hypotheses hold with N = 100, and `lower_bound_content` shows that the conclusion fails for larger N.

`lean/TTNSTest/WellCond.lean` (steps of Theorem 3):

- `telescope`: for 0 ≤ s_k ≤ 1, c ≥ 0, ρ_k ≥ 0 and A_k ≤ s_k A_(k+1) + (1 − s_k)c + ρ_k, one has A_0 ≤ (Π_(k<K) s_k) A_K + c(1 − Π_(k<K) s_k) + Σ_(k<K) ρ_k, the unrolling of step (iv). Non-vacuity: `telescope_sat` checks the hypotheses for A = 1, s = 1/2, c = 1, ρ = 0, where the bound holds with equality.
- `chain_of_blocks`: a letter at least r at position p followed by the letters r − 1, ..., 0 at increasing positions gives a strictly decreasing subsequence of length r + 1 (step (iii)). Non-vacuity: `not_hasDecChain_const` shows that a constant word has no such subsequence of length 2.
- `type_bound`: for r > 0 and c ≥ x ≥ 1, with δ = r ln(x)/x one has δ + r exp(−δc/r) ≤ r(1 + ln x)/x. Non-vacuity: `type_bound_content` shows the right side is below 1 for r = 1 and x = 100.

`lean/axioms.txt` lists the axioms of every theorem: only `propext`, `Classical.choice` and `Quot.sound`.

Not formalized: for Theorem 3, the truncation chain and the singular value step, the one-cut step through weak Schur sampling and the probability estimates of the type lemma; for Theorem 1, the reduction to the rank test on each edge, the identity between its acceptance probability and the longest strictly decreasing subsequence, and the distance of φ_G (all taken from [1]).

## Simulations

`sim/wellcond.py` (Python 3, no arguments) checks the type lemma of Theorem 3 and the bound on B_k by Monte Carlo for r = 2 to 4 and N up to 800.

`sim/edge_bound.py` (Python 3, no arguments) checks Pr[LDS ≥ r] ≤ C(L, r)/r! for uniform words by exact enumeration (alphabet up to 5, length up to 7), the edge rejection bound by exact enumeration over the number of tail letters (largest ratio to the bound 0.64), and a Monte Carlo estimate with the dominant letter kept, for d up to 9 and r up to 4.

## References

1. B. Lovitz, A. Lowe. Nearly tight bounds for testing tree tensor network states. IEEE Transactions on Information Theory 72(5):3074-3097, 2026. arXiv:2410.21417.
2. M. Soleimanifar, J. Wright. Testing matrix product states. SODA 2022, pages 1679-1701. arXiv:2201.01824.
3. K. Chen, Q. Wang, Z. Zhang. Local test for unitarily invariant properties of bipartite quantum states. IEEE Transactions on Information Theory, 2026. arXiv:2404.04599.
4. R. O'Donnell, J. Wright. Quantum spectrum testing. Commun. Math. Phys. 387 (2021). arXiv:1501.05028.
5. Q. Wang. A unified complexity framework for quantum property testing. arXiv:2608.02600.

## Use of AI

The results, proofs and scripts in this folder were produced with Claude Opus 5.5 (Anthropic) and checked with machine and AI checks.
