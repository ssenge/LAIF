# Quantum time complexity of Klee's coverage

Written 2 Dec 2026.

Klee's coverage problem asks, for n axis-parallel boxes B_1, ..., B_n in R^d and a base box Γ, whether Γ ⊆ B_1 ∪ ... ∪ B_n. It is the decision version of Klee's measure problem [6]. Classically, both problems are solved in time O(n log n) for d ≤ 2 [1, 6] and O(n^{d/2}) for d ≥ 3 [2]. Under the 3-uniform hyperclique hypothesis, coverage in R^d has no O(n^{γ_d − ε}) algorithm, with γ_3 = 3/2, γ_4 ≥ 40/21, γ_5 ≥ 20/9, γ_6 ≥ 18/7 and γ_7 ≥ 3 [3, 7]. A quantum divide and conquer algorithm in [1] solves coverage in time O(n^{d/4+ε}·QW) for d ≥ 8 and O(n²·QW) for 5 ≤ d ≤ 7, and gives no speedup for d ≤ 4. The quadratic term comes from the slab simplification step, in which removing one slab can turn further boxes into slabs; a linear-time version of this step is left open in [1].

This folder gives a linear-time slab simplification. With it, the algorithm of [1] runs in time Õ(n) for d = 3, n^{1+ε} for d = 4 and n^{d/4+ε} for 5 ≤ d ≤ 7. A matching Ω(n) query lower bound holds in every dimension, so the bound for d = 3 is tight up to polylogarithmic factors.

**Model.** Time bounds are in the QRAG model of [1]: a quantum computer with a quantum memory of N registers that can be read and written by memory gates in superposition, with the memory itself possibly in superposition. A memory gate costs QW_N, all other one- and two-qubit gates cost 1. For N polynomial in n, [1] takes QW_N = O(log² n). The boxes are written in memory at the start. Lower bounds are in the query model, with the box oracle |i⟩|z⟩ ↦ |i⟩|z ⊕ B_i⟩. Algorithms err with probability at most 1/10.

## Results

| d | Previous best bound (quantum) [1] | Classical [2, 6] | Quantum bound (this folder) | Quantum lower bound |
|---|---|---|---|---|
| 2 | none below classical | O(n log n) | O(n log n·QW) | Ω(n) (Theorem 5) |
| 3 | none below classical | O(n^{3/2}) | O(n log n·QW) (Theorem 3) | Ω(n) (Theorem 5) |
| 4 | none below classical | O(n²) | O(n^{1+ε}·QW) (Theorem 3) | Ω(n) (Theorem 5) |
| 5 | O(n²·QW) | O(n^{5/2}) | O(n^{5/4+ε}·QW) (Theorem 3) | Ω(n); n^{10/9 − o(1)} under Hypothesis 6 |
| 6 | O(n²·QW) | O(n³) | O(n^{3/2+ε}·QW) (Theorem 3) | Ω(n); n^{9/7 − o(1)} under Hypothesis 6 |
| 7 | O(n²·QW) | O(n^{7/2}) | O(n^{7/4+ε}·QW) (Theorem 3) | Ω(n); n^{3/2 − o(1)} under Hypothesis 6 |
| ≥ 8 | O(n^{d/4+ε}·QW) | O(n^{d/2}) | O(n^{d/4+ε}·QW) (Theorem 3 and Remark 4) | Ω(n) |

Here ε > 0 is any constant. With QW = O(log² n), the bound for d = 3 is O(n log³ n).

### Notation

All boxes are half-open products of intervals. Since coverage depends only on the order of the coordinates in each dimension, an instance can be stored in **rank space**: the base box is ∏_k [0, G_k) with integer G_k ≤ 2n + 1, every box is a product of integer intervals [lo_k, hi_k), and the unit cells c ∈ ∏_k {0, ..., G_k − 1} are either inside a box or disjoint from it. The first conversion to rank space sorts the coordinates in time O(n log n·QW) [1]; later conversions use counting sort in time O(n + ΣG_k).

A box is a **k-slab** if it contains the base box in every dimension except k. Eliminating a k-slab with k-th interval [a, b) removes the cells with c_k ∈ [a, b) from the base box and glues the remaining parts together. An instance is **simplified** if it has no slab.

### Theorem 1 (linear-time slab closure)

Given a rank-space instance with n boxes, one can in O(d(n + ΣG_k)) = O(dn) time either decide that the base box is covered, or compute a simplified rank-space instance that is covered if and only if the original one is.

*Proof.* For each dimension k let A_k ⊆ {0, ..., G_k − 1} be the set of alive cells, initially all of them, and keep the invariant that every uncovered cell lies in ∏_k A_k. A box b **covers dimension k** if [lo_k, hi_k) contains all of A_k; since the interval is convex, this holds if and only if lo_k ≤ L_k and hi_k ≥ R_k + 1, where L_k and R_k are the least and largest alive cells. If b covers every dimension except j, it contains every cell of ∏_k A_k whose j-th coordinate lies in [lo_j, hi_j), so these cells may be removed from A_j and the invariant is kept. Removing cells only moves L_k up and R_k down, so a box that covers dimension k keeps doing so. Hence the set of eliminations is monotone, and the process has a unique result, independent of the order.

The algorithm keeps, per dimension, the box lists sorted by lo_k ascending and by hi_k descending (counting sort), and two list pointers. When L_k or R_k moves, the pointers advance over the boxes that now satisfy lo_k ≤ L_k or hi_k ≥ R_k + 1. Every box keeps a count of covered dimensions; at count d − 1 it is put in a queue as a slab in its remaining dimension j, and at count d the base box is covered. To eliminate [a, b) in dimension k: if a ≤ L_k, set reach_k ← max(reach_k, b), otherwise store maxR_k[a] ← max(maxR_k[a], b). Then, while reach_k > L_k, increase L_k by one and set reach_k ← max(reach_k, maxR_k[L_k]). Every interval that starts at or before L_k has thus been folded into reach_k, so all cells below L_k are dead and L_k is alive. R_k is maintained symmetrically with minL_k[b − 1]. If L_k > R_k for some k, every cell is covered. Each pointer moves at most G_k or n times, each box enters the queue at most 2d times, and each elimination costs O(1) besides pointer moves, which gives O(d(n + ΣG_k)).

If the base box is not found to be covered, compute the dead cells of each dimension from a difference array over the at most n eliminated intervals, the prefix sums P_k(c) = |A_k ∩ [0, c)|, and map every box that is not a slab to ∏_k [P_k(lo_k), P_k(hi_k)), dropping boxes that become empty. The map sends ∏_k A_k cell by cell onto the new base box ∏_k [0, |A_k|), and b ∩ ∏_k A_k onto the image of b, so coverage is preserved. P_k(lo_k) = 0 holds if and only if lo_k ≤ L_k, so no slab is left. A final counting sort returns to rank space. ∎

In a simplified instance every box fails to cover at least two dimensions, so it has a (d − 2)-face that meets the interior of the base box.

### Lemma 2 (linear create step)

Fix a constant h ≥ 2. For a simplified instance a, let F(a) be the (d − 2)-faces of its boxes that meet the interior of the base box, counted with multiplicity per box, and give a face orthogonal to the axes i and j the weight h^{(i+j)/d}; w(a) is the total weight [1, 2]. Given a simplified rank-space instance a with n boxes, one can in O(hdn) time compute h' ≤ h simplified rank-space instances a^{(1)}, ..., a^{(h')} such that a is covered if and only if all a^{(k)} are covered, and w(a^{(k)}) ≤ w(a)/h^{2/d} for every k.

*Proof.* Let W be the weight of the faces orthogonal to axis 1. Bucket these faces by their first coordinate and cut the base box by at most h − 1 hyperplanes x_1 = v so that the faces orthogonal to axis 1 inside each open piece Γ_k weigh at most W/h (greedy over the buckets; a face on a cut lies inside no piece). The instance a^{(k)} consists of the boxes meeting the interior of Γ_k, clipped to Γ_k, followed by Theorem 1, and its axes are renamed cyclically, (1, 2, ..., d) to (d, 1, ..., d − 1), by permuting the coordinates of each box. The base box is covered if and only if every closed piece is covered. Renaming multiplies the weight of a face orthogonal to axis 1 by h^{(d−2)/d} and the weight of every other face by at most h^{−2/d}; faces orthogonal to axis 1 inside Γ_k weigh at most W/h before renaming. Hence the faces of a^{(k)} before simplification weigh at most (W/h)·h^{(d−2)/d} + (w(a) − W)·h^{−2/d} ≤ w(a)/h^{2/d} [1, 2]. Clipping, slab elimination and gluing only delete faces from the interior and never change the axes of a face, so the bound survives Theorem 1. Each piece costs O(dn) time. ∎

Every face weighs at least h^{3/d} ≥ 1, so a simplified instance has at most w(a) boxes.

### Theorem 3 (quantum time)

For every constant ε > 0, Klee's coverage in R^d can be decided in quantum time O(n log n·QW) for 2 ≤ d ≤ 3 and O(n^{d/4+ε}·QW) for d ≥ 4, where QW = QW_{N(n)} for a memory of polynomial size N(n).

*Proof.* Theorem 23 of [1] applies to a constructible-instance (h, m)-disjunctive problem: if the h constitutive strings of every instance of length ℓ are computed classically in time S(ℓ), and the problem is the OR of the problem on these strings of length ⌈ℓ/m⌉, then the problem is solved in a QRAG with memory of polynomial size N in time T(ℓ) with

  T(ℓ) ≤ c√h (T(ℓ/m) + log h) + O(S(ℓ)·QW),

where c is the constant of Corollary 3 of [1] (search with a bounded-error oracle [5] in time O(√J (log J + τ)) for J indices), which does not depend on h.

Encode an instance as a simplified rank-space instance a together with a **weight budget** ℓ ≥ w(a), written as a string of length ℓ: the boxes of a followed by ℓ − |a| null boxes (empty boxes, weight 0). This is possible since |a| ≤ w(a). The create step drops the null boxes, applies Lemma 2, and writes each a^{(k)} with budget ⌈ℓ/h^{2/d}⌉ ≥ w(a^{(k)}), padded with null boxes; if fewer than h pieces arise, the last one is repeated. It runs in time S(ℓ) = O(hdℓ), so m = h^{2/d}. The problem "not covered" is the OR over the pieces, with trivial completion. Instances of constant budget are solved directly. Preprocessing sorts into rank space and applies Theorem 1, in time O(n log n·QW), and sets ℓ_0 = ⌈w(a)⌉ ≤ 2d(d − 1)h² n = O(n) for constant h.

The recurrence T(ℓ) ≤ c√h T(ℓ/h^{2/d}) + O(ℓ·QW) has the exponent α(h) = log(c√h)/log(h^{2/d}) = d/4 + (d/2)·log c/log h. For 2 ≤ d ≤ 3 and h > c^{2d/(4−d)}, α(h) < 1 and T(ℓ) = O(ℓ·QW). For d ≥ 4 and h ≥ c^{d/(2ε)}, T(ℓ) = O(ℓ^{d/4+ε}·QW). The memory of Theorem 23 is polynomial in n since h and m are constants. ∎

### Remark 4 (on Theorem 41 of [1])

The proof of Theorem 41 of [1] bounds the weight of an instance by w(a) ≤ κ|a| with a constant κ that depends on d, and pads every sub-instance to length κ|a|/h^{2/d} by repeating one of its boxes. A face orthogonal to the axes d − 1 and d has weight h^{(2d−1)/d}, so an instance of n boxes, each with one such face in the interior and the full extent in the other d − 2 axes, has weight of order n·h^{2−1/d}. Then κ grows with h, the shrink factor h^{2/d}/κ is below 1 for every h ≥ 2, and repeated boxes add weight. This hints at a possible gap in the proof of Theorem 41 of [1]; the following repair restores it (including the case d ≥ 8). Measure the length of an instance by its weight budget and pad with null boxes, as in the proof of Theorem 3. The invariant |a| ≤ w(a) ≤ ℓ then holds at every level, the shrink factor is m = h^{2/d}, and the recurrence of [1] with the create cost of [1] gives O(n^{d/4+ε}·QW) for d ≥ 8 as stated there.

### Theorem 5 (query lower bound)

For every d ≥ 1 and n ≥ 2, every quantum algorithm that decides Klee's coverage in R^d for N = 2n − 2 boxes with bounded error makes Ω(N) queries to the box oracle. Hence its time is Ω(N), and the same holds for Klee's measure problem.

*Proof.* For f: {1, ..., 2n − 2} → {1, ..., n}, let B_i = [f(i), f(i) + 1) × [0, 1)^{d−1} and Γ = [1, n + 1) × [0, 1)^{d−1}. Then Γ is covered if and only if f is surjective, and one query to B_i is one query to f. Deciding whether such an f is surjective needs Ω(n) quantum queries [4]. Coverage is the case "volume of the union of the boxes clipped to Γ equals vol(Γ)", and a clipped box costs one query, so the bound carries over to the measure problem. ∎

With Theorem 3, the quantum time complexity of coverage is Θ̃(n) for d = 2 and d = 3, and lies between Ω(n) and O(n^{1+ε}·QW) for d = 4.

### Proposition 6 (conditional lower bounds for 5 ≤ d ≤ 7)

**Hypothesis 6 (quantum 3-uniform hyperclique).** For K ≥ 4 and ε > 0, no quantum algorithm with oracle access to the hyperedges of a K-partite 3-uniform hypergraph with n vertices per part decides whether it contains a K-hyperclique in time O(n^{K/2 − ε}).

Brute-force search over K-tuples by amplitude amplification takes time Õ(n^{K/2}). If a (d, K, α) prefix covering design exists [3] and Hypothesis 6 holds for this K, then Klee's coverage in R^d with N boxes has no quantum algorithm with box-oracle access in time O(N^{K/(2α) − ε}). The designs of [3] give exponents 10/9 for d = 5, 9/7 for d = 6 and 3/2 for d = 7.

*Proof.* The reduction of [3, Proposition 17] maps a K-partite 3-uniform hypergraph to N = O(n^α) boxes such that the base box is uncovered if and only if the hypergraph has a K-hyperclique. Each box index determines a triple of parts with an assignment of vertices, or a consistency box; the box is computed with at most one hyperedge query and O(1) arithmetic on indices, and a triple that is a hyperedge gives an empty box. So a coverage algorithm with time T(N) yields a hyperclique algorithm with time Õ(T(O(n^α))), and T(N) = O(N^{K/(2α) − ε}) would contradict Hypothesis 6. The exponents are γ_d/2 with the values of γ_d in [3, Table 1]. ∎

## Scope

- For d = 4 the upper bound O(n^{1+ε}·QW) and the lower bound Ω(n) differ by a factor n^ε.
- For 5 ≤ d ≤ 7 the upper bounds n^{d/4+ε} lie above the unconditional lower bound Ω(n), and above the conditional bounds of Proposition 6 by factors n^{5/36+ε}, n^{3/14+ε} and n^{1/4+ε}.
- The time bounds hold in the QRAG model of [1] and use quantum writes to memory in superposition. Hypothesis 6 is stated here; to our knowledge it has not been studied.
- The depth problem (a point covered by the most boxes) and quantum algorithms for Klee's measure problem in d ≥ 3 below the classical bound are not covered.

## Checks

- [sim/klee_linear_create.py](sim/klee_linear_create.py) implements Theorem 1 and Lemma 2 in rank space and the full recursion classically. On 4000 random instances in d = 2, 3, 4 it asserts that the slab closure agrees with the naive repeated elimination and with brute-force coverage, that no slab is left, that every simplified instance has at most w(a) boxes, that w(a^{(k)}) ≤ w(a)/h^{2/d} after every cut (h ∈ {2, 4, 9}), and that the recursion decides coverage correctly. On a family in which 2m eliminations must happen one after another (m up to 16000, boxes in random order) it asserts the operation bound of Theorem 1.
- [sim/klee_slab_cascade.py](sim/klee_slab_cascade.py) compares the pointer form of the slab closure with the naive fixpoint on 3000 random instances.
- [sim/klee_bounds.py](sim/klee_bounds.py) computes the exponent α(h) of Theorem 3, the exponents of the table, and checks the reduction of Theorem 5, the reduction from d-clique (one box per pair of coordinates and non-edge) for d = 3, 4, and the prefix covering designs (3, 3g, 2g + 1) and (d, d + 1, 3) of [3] against their definition.

**Not formalized:** Theorems 1, 3 and 5, Lemma 2, Remark 4 and Proposition 6 are Claims.

## References

1. J. Allcock, J. Bao, A. Belovs, T. Lee, M. Santha. On the quantum time complexity of divide and conquer. ICALP 2025. arXiv:2311.16401.
2. T. M. Chan. Klee's measure problem made easy. FOCS 2013.
3. E. Gorbachev, M. Künnemann. Combinatorial designs meet hypercliques: higher lower bounds for Klee's measure problem and related problems in dimensions d ≥ 4. arXiv:2303.08612.
4. P. Beame, W. Machmouchi. The quantum query complexity of AC0. Quantum Information and Computation (2012). arXiv:1008.2422.
5. P. Høyer, M. Mosca, R. de Wolf. Quantum search on bounded-error inputs. ICALP 2003.
6. V. Klee. Can the measure of ∪[a_i, b_i] be computed in less than O(n log n) steps? American Mathematical Monthly 84(4) (1977).
7. M. Künnemann. A tight (non-combinatorial) conditional lower bound for Klee's measure problem in 3D. FOCS 2022.
