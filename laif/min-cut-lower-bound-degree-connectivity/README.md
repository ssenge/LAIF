# Quantum query lower bound for minimum cut and edge connectivity in terms of minimum degree and connectivity

Written 27 Dec 2026.

**Setting.** G is a simple undirected graph with n vertices, given in the adjacency array model: a query returns the degree of a vertex, or the k-th entry of its neighbour list. Let δ be the minimum degree and λ the edge connectivity. Known bounds for unweighted graphs: Ω(n) [1], Ω(n^{3/2}) on dense graphs [1, 2], an upper bound Õ(√(mn)) [1], and Õ(n√(λ+1)) from [3] (with the lower bound Ω(n√Λ) of [3] when δ ≥ n/5 − 1).

| | Problem | Previous best bound | This folder | Status |
|---|---|---|---|---|
| Thm 1 | exact λ, λ_st, or deciding λ < Λ, on simple graphs with minimum degree δ | Ω(n) [1]; Ω(δ√Λ) by padding the dense bound of [3]; Ω(n√Λ) only when δ ≥ n/5 − 1 [3] | Ω(√(nδΛ)) queries on graphs with δ ≤ n/5 − 1 and λ ≤ Λ ≤ δ/2 | Proof.paper, assuming the adversary theorem; checked by script |

The bound is larger than both Ω(n) and Ω(δ√Λ) when δΛ = ω(n) and Λ = o(δ), by a factor √(n/δ) over the second. For example δ = n^{3/4}, Λ = n^{1/2} gives n^{9/8} against n; the upper bound of [3] is n^{5/4}. At Λ = Θ(δ) and at δ = Θ(n) it agrees with the lower bounds of [3]. It never exceeds n√Λ.

## 1. The graphs

Let d ≥ 4 be even, h = d/2, t ≥ d + 1, n = 5t, 1 ≤ p ≤ d/4 and r = Λ = 2p. There are five classes A, B, C, D, Z, each with vertices X_i, i ∈ Z_t.

1. Inside each class, X_i is adjacent to X_{i±1}, …, X_{i±h}. Every class vertex has exactly d class neighbours.
2. A cell is a pair (i, s) with i ∈ Z_t and 0 ≤ s ≤ d − 1. Put j = i + s. There are N = td cells and N hidden bits x. Cell (i, s) is the 4-cycle A_i, B_{i+j}, D_i, C_j. If x = 1 it contributes the edges A_i B_{i+j} and D_i C_j, and if x = 0 the edges A_i C_j and B_{i+j} D_i.
3. Z_i is adjacent to A_i for i = 0, …, r − 1.

Each cell contributes exactly one edge to each of its four vertices, in both cases, so the degrees do not depend on x. The graph is simple, the minimum degree is exactly d (the vertex Z_{t−1}), the maximum degree is at most 2d + 1, and there are (9/2)td + r edges. Let W be the Hamming weight of x and assume W ∈ {p − 1, p + 1}.

## 2. Edge connectivity

**Lemma A.** A set S containing some but not all vertices of a class has at least h = d/2 edges leaving it. *Proof.* Pick i with X_i ∈ S and X_{i+1} ∉ S. The h + 1 vertices X_i, …, X_{i+h} are pairwise adjacent, and with a of them in S there are a(h + 1 − a) ≥ h class edges across. ∎

**Lemma B.** For a union S of classes with Z ∉ S, the cut has the size core(S) + r·[A ∈ S], where core(S) is N for one or three classes, 2W for {A,C} or {B,D}, 2(N − W) for {A,B} or {C,D}, 2N for {A,D} or {B,C}, and 0 for all four. *Proof.* Count per cell: the edges AB and DC (for x = 1) cross exactly the splits of the first kind, and AC and BD (for x = 0) the second kind; all four edge types cross the third. ∎

**Proposition C.** λ(G_x) = min(r, 2W): it is 2p − 2 for W = p − 1 and 2p for W = p + 1. Moreover λ_st = λ for s = Z_{t−1}, u = B_0. *Proof.* By Lemma B the unions of classes give min(r, 2W, N, 2(N − W)) = min(r, 2W), since N = td ≥ 4p(4p + 1). The value r is attained by {Z}, and 2W by {B, D}. Split sets have at least d/2 ≥ 2p = r edges by Lemma A. Both minimizing sets separate s from u. ∎

## 3. Array simulation

Fix the order of every neighbour list: first the 2h class neighbours in the order +1, …, +h, −1, …, −h, then one slot for each incident cell in the order of the cell index, then the attachment slot. The entry of the slot of a cell is a function of one bit of x only (for A_i it is B_{i+j} or C_j, for B_{i+j} it is A_i or D_i, and so on), the position of that bit is fixed independently of x, and all other entries and all degrees do not depend on x. One array query is therefore implemented with two bit queries: compute the cell index, query the bit, add the entry, query the bit again, and uncompute.

## 4. The bound

**Theorem 1.** Every bounded-error quantum algorithm that computes λ, λ_st or decides λ < Λ on the graphs of Section 1 uses Ω(√(tdp)) = Ω(√(nδΛ)) array queries.

*Proof.* By Proposition C and Section 3, such an algorithm gives a bounded-error algorithm with twice as many bit queries that distinguishes Hamming weight p − 1 from p + 1 on N bits. By the adversary theorem [4] with the relation x ⊂ y (every x of weight p − 1 has C(N−p+1, 2) partners, every y has C(p+1, 2), and the per-coordinate limits are N − p and p; the same instantiation is used in [2]), this needs Ω(√((N − p + 1)(p + 1))) queries. Since p ≤ N/2, this is Ω(√(Np)). With N = td, n = 5t, δ = d and Λ = 2p it is Ω(√(nδΛ)). ∎

**Corollary 2.** For n = 5t, even δ with 4 ≤ δ ≤ t − 1 and even Λ with 2 ≤ Λ ≤ δ/2, computing λ on simple graphs with n vertices, minimum degree δ, Θ(nδ) edges and λ ≤ Λ needs Ω(√(nδΛ)) = Ω(√(mΛ)) queries. The upper bound Õ(n√(Λ+1)) of [3] leaves a gap of √(n/δ).

## Scope

- The graphs are given with the neighbour-list order of Section 3. Sorted or randomly ordered neighbour lists are not covered.
- n is a multiple of 5 and Λ is even.
- The bound exceeds Ω(n) only when δΛ = ω(n).
- The adversary theorem [4] is used as a stated classical result; the Hamming-weight instance is checked by brute force for N ≤ 8 in `sim/lb_family.py`.
- Not formalized: the whole proof is on paper, with exact checks by script.

## Scripts

`sim/lb_family.py`: builds the graphs for several (t, d, p) and checks with exact integer arithmetic that they are simple, that degrees and minimum degree are as stated, that the connectivity and the s-t connectivity equal min(r, 2W) (Stoer–Wagner and max-flow), all fifteen union-of-class cut values of Lemma B, the class connectivity of Lemma A, the array model of Section 3, and the adversary relation for small N. One core, a few seconds.

## Use of AI

Various frontier AI models (e.g. Claude Opus/Fable, OpenAI GPT-6.1, ...) were used throughout this research: to explore approaches, to develop and check proofs, to write the simulation scripts and the text.

## References

[1] S. Apers, T. Lee. Quantum complexity of minimum cut. CCC 2021, arXiv:2011.09823.
[2] T. Lu, R. Ren, S. Liu, K. Tang. Tight quantum query bounds for minimum cut and multicut on dense graphs. arXiv:2611.17845, 2026.
[3] Exact minimum cut with adjacency array queries, by the edge connectivity: folder [min-cut-by-connectivity-array](../min-cut-by-connectivity-array/) of this repository.
[4] A. Ambainis. Quantum lower bounds by quantum arguments. J. Comput. Syst. Sci. 64 (2002).
