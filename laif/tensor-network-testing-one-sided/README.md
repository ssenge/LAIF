# Bounds for testing tree tensor network states with one-sided error

9 December 2026, upper bounds for well-conditioned matrix product states and for classical chain states 11 December 2026, extended to classical tree states 13 December 2026, Theorem 1 in Lean 14 December 2026, steps of Theorem 4 in Lean 15 December 2026

**Problem.** Copies of an unknown pure state |ψ⟩ on the vertices of a tree G with n vertices are given. A tester must accept with probability 1 if |ψ⟩ is a tree tensor network state (TTNS) of bond dimension at most r on G, and reject with probability at least 1/3 if |ψ⟩ is ε-far from every such state in trace distance (one-sided error). Matrix product states (MPS) are the case where G is a path. The copy complexity is O(nr²/ε²) [1, 2]. For r ≥ 2 + log n, it was shown in [1] that Ω(nr²/(ε² log n)) copies are necessary with one-sided error, and for r ≥ C log n a lower bound of Ω(nr²/(ε² log²(nr))) holds even with two-sided error [5]. For constant r the best previous one-sided lower bound is Ω(√(nr) + r²) [3, as stated in 1], and [1] asks whether O(√n) copies could suffice.

**Results.** Write m = n − 1 for the number of edges.

| | Previous best bound | This folder |
|---|---|---|
| One-sided testing of TTNS(G, r), every r ≥ 2 | Ω(nr²/(ε² log n)) for r ≥ max(50, 1 + log(4m)) [1]; Ω(√(nr) + r²) for every r [3] | Ω(n^(1−1/r) r²/ε²) for every r ≥ 2 (Theorem 1) |
| r ≥ log₂ n | Ω(nr²/(ε² log n)) [1]; Ω(nr²/(ε² log²(nr))) for r ≥ C log n, also two-sided [5]; O(nr²/ε²) [1] | Θ(nr²/ε²) (Corollary 2) |
| One-sided testing of MPS of bond dimension r, inputs whose r-th Schmidt coefficient is at least β at every cut | O(nr²/ε²) [1, 2] | O(1/ε² + r log(r + 1)/β), independent of n (Theorem 3) |
| One-sided testing of TTNS(G, r), r ≥ 2, classical tree states (site-factor laws on the edge letters; Markov laws on a path) | O(nr²/ε²) [1, 2] | O(r⁵ log(r) n^(1−1/r)/ε²), matching Theorem 1 on every tree in n and ε up to a factor polynomial in r (Theorem 4) |

For every constant r ≥ 3 this exceeds √n, so O(√n) copies do not suffice for one-sided testing at bond dimension 3 or more. For r = 2 the bound is Ω(√n), which matches the √n copy complexity shown in [1] for products of bipartite states of Schmidt rank at most 2.

Theorem 3 shows that the n-dependence of one-sided testing comes from small Schmidt coefficients: the hard instance above has β of order ε²/n. Theorem 4 shows that on classical tree states, a class that contains the hard instance on every tree, the lower bound of Theorem 1 is attained for every fixed r.

**Status.** Theorem 1 is checked in Lean (`lean/`), with the reduction to rank tests of [1] as a stated hypothesis; the distance of the hard instance is taken from [1]. `sim/` checks the rejection bound by exact enumeration and Monte Carlo. Theorem 3 is a Claim with a written proof; its telescoping, its decreasing-chain step and its scalar bound are checked in Lean, and `sim/wellcond.py` checks its type lemma by Monte Carlo. Theorem 4 is a Claim with a written proof; the main statement of each step (i) to (vii) is checked in Lean as a separate theorem, step (i) with the weak Schur sampling identity of [4] as a stated hypothesis, and the assembly of these steps into the bound on N is not formalized; `sim/split_lp.py` checks the splitting step by linear programming on random instances; `sim/tree_accept.py` checks its acceptance identity on trees by brute force.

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

## Upper bound for classical tree states

Let G be a tree with edges 1, ..., m. Every edge k carries a letter x_k from a finite alphabet, and every vertex v carries the letters x_δ(v) of its incident edges. A classical tree state is

|ψ_p⟩ = Σ_x √p(x) ⊗_v |x_δ(v)⟩_v,  p(x) ∝ Π_v φ_v(x_δ(v)),

with nonnegative site factors φ_v. On the path with sites 1, ..., n this is

|ψ_p⟩ = Σ_x √p(x) |x_1⟩_1 |x_1 x_2⟩_2 ⋯ |x_(n−2) x_(n−1)⟩_(n−1) |x_(n−1)⟩_n,

where x = (x_1, ..., x_m) is a Markov chain with law p on finite alphabets and x_k sits on edge k. On every tree, the hard instance φ_G of Theorem 1 has this form with independent letters. Fix a root of G and let T_k be the set of vertices on the side of edge k away from the root. For N copies of ψ the test measures, for every edge k, weak Schur sampling on the N copies of the vertices in T_k and accepts if every outcome λ has at most r rows. Two sets T_k are nested or disjoint, so the projectors of different edges commute: nested sets behave as the cuts of a path [2, Lemma 29], and disjoint sets act on different tensor factors. On a path with the root at site n this is the test of Theorem 3. The test accepts every TTNS(G, r) with probability 1.

**Theorem 4.** Let r ≥ 2, Q_r = (r + 1)! (e/(e − 1))^r, L_r = ⌈(r + 1)(1 + ln(12(r + 1)))⌉, β_r = 4L_r and T_r = min{(2r + 1)(Q_r ln 3 + 1), 4e²r²β_r/(1 − e^(−β_r))}, and let the classical tree state ψ_p be ε-far from every TTNS(G, r). If N ≥ 3 + 8r²(r + 1)(1 + T_r/(2r)) m^(1−1/r)/ε², the test rejects ψ_p with probability at least 2/3.

Since T_r/(2r) + 1 ≤ 2Q_r, the condition N ≥ 3 + 16 r²(r + 1) Q_r m^(1−1/r)/ε² also suffices; the second term of T_r is the smaller one for r ≥ 6. Since T_r = O(r³ log r), N = O(r⁵ log(r) m^(1−1/r)/ε²) copies suffice for every r ≥ 2.

Here a one-sided test must accept every TTNS(G, r) with probability 1. For ε ≤ 1/√6 and edge alphabets of size at least 2r − 1, Theorem 1 applies to the hard instance, which lies in the class, so the test is optimal in n and ε in the worst case over classical tree states, up to a factor O(r³ log r). Theorem 4 also holds for every state (V_1 ⊗ ⋯ ⊗ V_n)ψ_p with isometries V_j on the sites. The acceptance probability is unchanged: each cut projector is a linear combination of permutations of the copies on the left side of the cut, and V^⊗N intertwines these operators on the original and on the image space. The distance is unchanged too: for φ ∈ TTNS(G, r), the state (V_1^† ⊗ ⋯ ⊗ V_n^†)φ has bond dimension at most r and norm at most 1, and its overlap with ψ_p equals the overlap of φ with the image state; conversely, the image of a state in TTNS(G, r) is again in TTNS(G, r). This class contains every product of bipartite states, one on each edge of G, with the Schmidt index of the state on edge k as its letter. On a path it contains every product of bipartite states on the neighbouring pairs (1, 2), (3, 4), ...: the Schmidt index of pair i is the letter of edge 2i − 1, and the edges between pairs carry a single letter. A one-sided lower bound above n^(1−1/r) at constant r therefore needs inputs that are not of this form, even after local isometries; this makes precise, for the joint test, the remark in [1] that a linear lower bound would need a hard instance other than a product of bipartite states.

*Proof.* Below, y denotes a random letter configuration with law p. Let x^1, ..., x^N be independent with law p, write w_k = (x^1_k, ..., x^N_k) for the word at edge k, and let f(w) be the probability that a uniformly random rearrangement of w has no strictly decreasing subsequence of length r + 1.

(i) Acceptance. The test accepts ψ_p with probability E[Π_k f(w_k)]. The projector of edge k is Σ_π c_k(π) π, a sum over permutations π of the copies of the vertices in T_k with a class function c_k. Take the projectors in any fixed order. Vertex v is moved by σ_v, the product in that order of the permutations π_k of the edges k on the path from v to the root. For the edge k between v and its parent u one has σ_v = α π_k β and σ_u = αβ, where α and β do not depend on π_k (on a path with the root at site n, σ_j = π_j π_(j+1) ⋯ π_m). A product of such permutations maps a basis configuration of the N copies to one that is consistent at every edge if and only if, for every k, the conjugate σ_u^(−1) σ_v = β^(−1) π_k β only exchanges copies with the same letter at edge k. A consistent rearrangement moves the letters of every vertex as one block between copies, so it leaves Π_c Π_v φ_v(x^c_δ(v)) unchanged and has the same probability as the original configuration. Since c_k is a class function, summing over the π_k in turn factorizes the sum into Π_k Σ_π c_k(π) over the permutations that fix w_k. This factor equals f(w_k): comparing coefficients in the identity of [4] for ρ^⊗N shows that weak Schur sampling of a basis state |w⟩ returns the RSK shape of a uniformly random rearrangement of w, whose number of rows is the length of its longest strictly decreasing subsequence.

(ii) Distance. For sets S_k of at most r letters, conditioning p on x_k ∈ S_k for all k gives a law of the same form (site factors times indicators). Given x_k the two sides of edge k are independent, so its state lies in TTNS(G, r), and it has squared overlap Pr[y_k ∈ S_k for all k] with ψ_p. Hence U := min_S Pr[y_k ∉ S_k for some k] ≥ ε².

(iii) Two facts on f. Adding letters does not increase f, since a uniform rearrangement restricted to a subword is uniform. If w contains g disjoint groups of r + 1 copies with distinct letters, then f(w) ≤ (1 − 1/(r + 1)!)^g, since the relative orders of disjoint groups are independent and uniform. So the acceptance does not increase with the number of copies, and the acceptance with N' copies is at most twice the acceptance with a Poisson(N'/2) number of copies, since that number is at most N' with probability at least 1/2.

(iv) One heavy edge. Let Top_k be r most likely letters of y_k and τ_k = Pr[y_k ∉ Top_k]. Blocks of at most (2r + 1)/τ_k consecutive copies contain a group of r + 1 distinct letters at edge k with probability at least (1 − 1/e)^r, independently: the first copy gives one letter, and each of r further runs of ⌈1/τ_k⌉ copies adds a new letter with probability at least 1 − 1/e, since at most r letters have been seen. There are at least ⌊Nτ_k/(2r + 1)⌋ disjoint blocks, so by (iii) the acceptance is at most exp(−⌊Nτ_k/(2r + 1)⌋/Q_r), which is at most 1/3 once Nτ_k ≥ (2r + 1)(Q_r ln 3 + 1). A second argument gives the same once Nτ_k ≥ 4e²r²β_r/(1 − e^(−β_r)). By (iii), which applies equally to the single factor E f(w_k), it suffices that the acceptance with a Poisson(N/2) number of copies is at most 1/6; then the letter counts at edge k are independent Poisson with means μ_a = N Pr[y_k = a]/2. If some letter outside Top_k has μ_a ≥ β_r, then r + 1 letters have mean at least β_r = 4L_r, and with probability at least 1 − (r + 1)e^(−β_r)(eβ_r/L_r)^(L_r) ≥ 11/12 each of them appears at least L_r times (the Poisson tail bound Pr[Poi(μ) < L] ≤ e^(−μ)(eμ/L)^L decreases in μ ≥ L). Keep only the copies of these r + 1 letters, which by (iii) does not decrease the acceptance, and cut their uniform rearrangement, of length N'', into r + 1 consecutive blocks of at least N''/(r + 1) − 1 positions. A letter with c ≥ L_r copies misses a given block with probability at most e^(1 − c/(r + 1)) ≤ 1/(12(r + 1)), and if for every i the i-th block holds the i-th largest of the r + 1 letters, there is a strictly decreasing subsequence of length r + 1; so the acceptance is at most 1/12 + 1/12. If every letter outside Top_k has μ_a < β_r, the number D of distinct such letters that appear is a sum of independent indicators with mean at least (Nτ_k/2)(1 − e^(−β_r))/β_r ≥ 2e²r², so D ≥ e²r² with probability at least 1 − e^(−e²r²/4) ≥ 11/12. One copy of each of these D letters is in uniformly random order, and by the Robinson-Schensted correspondence at most r^(2D) of the D! orders have no strictly decreasing subsequence of length r + 1 (they correspond to pairs of standard Young tableaux of the same shape with at most r rows, and a tableau with at most r rows is determined by the sequence of rows of 1, ..., D, so there are at most r^D of them). With D! ≥ (D/e)^D and D ≥ e²r², the acceptance is at most 1/12 + (er²/D)^D ≤ 1/12 + e^(−D) ≤ 1/6. So the acceptance is at most 1/3 once Nτ_k ≥ T_r. Assume from now on that Nτ_k < T_r for every k. Then Σ_k τ_k² ≤ U/4, since otherwise some τ_k exceeds √(U/(4m)), while the condition on N gives N ≥ 2T_r √(m/U).

(v) A good base copy. For a copy x let B(x) be the sum of τ_k over the edges with x_k ∉ Top_k. Its mean is Σ_k τ_k² ≤ U/4, so B(x) ≤ U/2 with probability at least 1/2, and one of the first three copies has this property with probability at least 7/8. Fix the first such copy x and drop the copies before it, which by (iii) does not decrease the acceptance. Let G be the set of edges with x_k ∈ Top_k. Sets S_k ∋ x_k of at most r letters on G, extended by Top_k elsewhere, are admissible in (ii), so U_x := min_S Pr[y_k ∉ S_k for some k ∈ G] ≥ U − B(x) ≥ U/2.

(vi) Splitting. Distribute the probability p(y) of every outcome y among the edges k ∈ G with y_k ≠ x_k. This gives weights ν_k on the letters other than x_k at edge k; let θ_k be the smallest ν_k-weight outside a set of at most r − 1 letters. By linear programming duality the largest possible value of Σ_k θ_k equals the minimum of E_y[max λ_k(y_k ∉ L)], with the maximum over k ∈ G with y_k ≠ x_k, over laws λ_k of sets L of at most r − 1 letters. The sets L_k of letters ℓ with λ_k(ℓ ∈ L) > 1 − 1/r have at most r − 1 elements, and an outcome that leaves {x_k} ∪ L_k at some k ∈ G contributes at least 1/r. So some split has Σ_k θ_k ≥ U_x/r ≥ U/(2r). Moreover θ_k ≤ τ_k on G (take L = Top_k without x_k).

(vii) Independent edges. Take a Poisson((N − 3)/2) number of further copies and give every copy to at most one edge according to the split; by (iii) this costs a factor 2, and at edge k only x_k and the copies given to k are kept, which does not decrease the acceptance. The copies given to different edges form independent Poisson processes. At edge k split them into r rounds: each round adds a letter other than x_k and the letters seen so far with probability at least 1 − e^(−z_k), where z_k = (N − 3)θ_k/(2r). With probability F_k ≥ (1 − e^(−z_k))^r the edge then shows r letters other than x_k, which form a group with x_k, so given x the acceptance is at most 2 Π_k (1 − F_k/(r + 1)!). Since z_k < T_r/(2r), concavity gives 1 − e^(−z_k) ≥ z_k/(1 + z_k) ≥ z_k/(1 + T_r/(2r)). Hölder's inequality and Σ_k z_k ≥ (N − 3)U/(4r²) give Σ_k F_k ≥ ((N − 3)U/(4r²(1 + T_r/(2r))))^r/m^(r−1), which is at least 2.27 (r + 1)! under the condition on N, as (2.27 (r + 1)!)^(1/r) ≤ 2(r + 1). The acceptance is at most 1/8 + 2e^(−2.27) < 1/3.

## Scope

- The hard instance needs local dimension at least (2r − 1)^deg(v) at vertex v, as in [1] and the earlier MPS lower bounds [1, 2, 3]. For MPS this is (2r − 1)² at inner sites; the end sites can be padded to the same dimension. MPS with fixed small physical dimension, for example qubits, are not covered.
- For constant r the bound is n^(1−1/r); whether one-sided testing of general states at constant r needs a number of copies linear in n stays open. For classical tree states Theorem 4 shows that order n^(1−1/r) copies suffice. At r = 2 the product instance cannot give more than √n [1].
- Theorem 3 covers matrix product states on a path; trees are not treated. Its β-dependence is not shown to be tight.
- Theorem 4 covers classical tree states. Its constant is O(r⁵ log r), against r² in Theorem 1, and states that do not have this letter structure after local isometries are not covered.
- Only one-sided error is treated. With two-sided error the lower bound of [5] applies for r ≥ C log n, and for constant r the best two-sided bound stays Ω((√(nr) + r)/ε²) [3].

## Lean

`lean/TTNSTest/Basic.lean` and `lean/TTNSTest/Words.lean` (Lean 4 with Mathlib; build with `lake build TTNSTest`):

- `T_le`: for letter weights q ≥ 0, the total weight of strictly decreasing sequences of length r with letters below a is at most (Σ_{b<a} q_b)^r/r!. With q the tail weights this is the bound δ^r/r! for a fixed set of positions. Non-vacuity: `T_example` evaluates a case with three decreasing pairs against the bound 9/2.
- `word_bound`: for letter weights p ≥ 0 summing to 1 over the alphabet {0, ..., m − 1}, the total weight of words of length N with a strictly decreasing subsequence of length r + 1 is at most C(N, r) times the weight of strictly decreasing sequences of r letters other than 0. It rests on `marg` (letters outside a set of positions sum out), `sum_seq` (the weight of strictly decreasing sequences, computed exactly) and `card_strictMono_le` (at most C(N, r) increasing position maps). Non-vacuity: `rej_example` exhibits a word with a decreasing subsequence of length 2.
- `edge_le`: C(N, r)δ^r/r! ≤ (Nδ)^r/(r!)².
- `pow_div_exp_le_factorial`: (r/e)^r ≤ r!.
- `lower_bound`: for m ≥ 1, r ≥ 2, ε > 0 and N ≤ m^(1−1/r) r²/(8e²ε²), (1 − C(N, r)(4ε²/m)^r/r!)^m ≥ 3/4. Non-vacuity: `lower_bound_sat` shows the hypotheses hold with N = 100, and `lower_bound_content` shows that the conclusion fails for larger N.

`lean/TTNSTest/Theorem1.lean` (Theorem 1):

- `edge_rej_le`: for the letter law p = (1 − δ, δ/(d − 1), ..., δ/(d − 1)) of the hard instance (d ≥ 2, 0 ≤ δ ≤ 1), the words of length N with a strictly decreasing subsequence of length r + 1 have weight at most C(N, r)δ^r/r! (the edge lemma).
- `theorem1_edge`: for m ≥ 1, r ≥ 2, 0 < ε² ≤ 1/6, d ≥ 2 and N ≤ m^(1−1/r) r²/(8e²ε²), the accepted words at one edge, with δ = 4ε²/m, have weight a with a^m ≥ 3/4.
- `theorem1`: under the hypothesis `HardInstanceAcc` ([1, Lemma 4.2 and Eq. (19)]: every one-sided test with N copies accepts the hard instance with probability at least a^m), every such test accepts with probability at least 3/4. Non-vacuity: `hardInstanceAcc_sat` shows that the hypothesis is satisfiable, and `theorem1_content` shows that a^m ≥ 3/4 fails for N = 2, r = 1, d = 2, δ = 1/2, m = 2.
- `edge_q_le`: C(N, r)(4ε²/m)^r/r! ≤ 1/(4m) under the condition on N.

`lean/TTNSTest/WellCond.lean` (steps of Theorem 3):

- `telescope`: for 0 ≤ s_k ≤ 1, c ≥ 0, ρ_k ≥ 0 and A_k ≤ s_k A_(k+1) + (1 − s_k)c + ρ_k, one has A_0 ≤ (Π_(k<K) s_k) A_K + c(1 − Π_(k<K) s_k) + Σ_(k<K) ρ_k, the unrolling of step (iv). Non-vacuity: `telescope_sat` checks the hypotheses for A = 1, s = 1/2, c = 1, ρ = 0, where the bound holds with equality.
- `chain_of_blocks`: a letter at least r at position p followed by the letters r − 1, ..., 0 at increasing positions gives a strictly decreasing subsequence of length r + 1 (step (iii)). Non-vacuity: `not_hasDecChain_const` shows that a constant word has no such subsequence of length 2.
- `type_bound`: for r > 0 and c ≥ x ≥ 1, with δ = r ln(x)/x one has δ + r exp(−δc/r) ≤ r(1 + ln x)/x. Non-vacuity: `type_bound_content` shows the right side is below 1 for r = 1 and x = 100.

`lean/TTNSTest/ChainSplit.lean` (step (vi) of Theorem 4):

- `split_exists`: for finite sets of outcomes, edges and letters, a base word x, a nonnegative weight μ on outcomes and r ≥ 1, there are a split p ≥ 0 with Σ_k p(y, k) ≤ μ(y) and p(y, k) = 0 whenever y agrees with x at edge k, and sets S_k ∋ x_k of size at most r, such that for every choice of sets L_k of size at most r − 1, the μ-mass of the outcomes leaving S at some edge is at most r Σ_k Σ_y p(y, k)[y_k ≠ x_k, y_k ∉ L_k]. The proof uses the minimax theorem of Mathlib on the compact convex sets of splits and of mixed strategies over the L_k, followed by threshold rounding at weight 1 − 1/r. The rounding steps are `roundSet_card` (at most r − 1 letters pass the threshold) and `charge_of_not_mem` (a letter below the threshold misses L with weight at least 1/r). Non-vacuity: `split_content` gives a one-edge instance with two outcomes of weight 1/2 and r = 2 in which every admissible S is left with positive mass, so the conclusion forces a positive split.

`lean/TTNSTest/ChainScalars.lean` (scalar steps of Theorem 4):

- `one_sub_exp_ge`: z/(1 + z) ≤ 1 − exp(−z) for z ≥ 0. Content: `one_sub_exp_ge_content`, strict at z = 1.
- `zbar_le`: for r ≥ 2 and Q ≥ 6, (2r + 1)(Q ln 3 + 1)/(2r) + 1 ≤ 2Q, with `log_three_lt` (ln 3 < 1.2). Content: `zbar_content` shows the bound fails for Q = 1.
- `factorial_le_pow` and `root_const`: (r + 1)! ≤ (r + 1)^r and 2.27 (r + 1)! ≤ (2(r + 1))^r for r ≥ 2.
- `rejection_sum`: for r ≥ 2, m ≥ 1 and X ≥ 2(r + 1) m^(1−1/r), one has 2.27 (r + 1)! ≤ X^r/m^(r−1). Non-vacuity: `rejection_sum_sat` checks the hypothesis with m = 1, r = 2, X = 6.
- `power_mean`: (Σ_i z_i)^r/|s|^(r−1) ≤ Σ_i z_i^r for z ≥ 0 and r ≥ 1 (the Hölder step).
- `final_const`: 1/8 + 2 exp(−2.27) < 1/3. Content: `final_const_content` shows the same inequality fails with 2 in place of 2.27.

`lean/TTNSTest/ChainEdge.lean` (constants of the second single-edge argument in step (iv) of Theorem 4, for L ≥ (r + 1)(1 + ln(12(r + 1)))):

- `block_const`: (r + 1) e^(1 − L/(r + 1)) ≤ 1/12. Content: `block_const_content` shows that it fails for r = 1, L = 2.
- `poisson_const`: (r + 1) e^(−4L)(4eL/L)^L ≤ 1/12, using `log_four_lt` (ln 4 < 2). Content: `poisson_const_content` shows that it fails for L = 0.
- `distinct_const`: for r ≥ 2 and D ≥ e²r², e^(−e²r²/4) + e^(−D) ≤ 1/6, using `exp_neg_three_lt` (e^(−3) < 1/12). Non-vacuity: `distinct_const_sat` checks the hypothesis for r = 2, D = 30.
- `perm_tail`: for r ≥ 1 and D ≥ e²r², r^(2D)/D! ≤ e^(−D). Non-vacuity: `perm_tail_sat` checks the hypothesis for r = 1, D = 8, and `perm_tail_content` shows that the conclusion fails for r = 2, D = 1.

The remaining modules check the steps of the proof of Theorem 4 one by one. Build each with `lake build TTNSTest.<Module>`, for example `lake build TTNSTest.AccIdentity`. The word rearrangement probability f(w) of the proof is `shuf r w`, and the acceptance E[Π_(k ∈ S) f(w_k)] of N samples on a set S of edges is `AccS p r N S`.

`lean/TTNSTest/AccIdentity.lean` (step (i)):

- `acceptance_identity`: let p be a site-factor law on a rooted tree, given by the laminar family of the vertex sets T_k, and let the projector of every edge be Σ_π c_k(π) π with coefficients that satisfy `WSSCoeff`. Then for every order of the edges the acceptance of N copies of the classical tree state by the product of the projectors equals E[Π_k f(w_k)]. The hypothesis `WSSCoeff` is the weak Schur sampling identity of [4]: c_k is a class function, and the sum of c_k(π) over the permutations π that fix a word w is f(w). Non-vacuity: `wss_two` and `wss_one` prove `WSSCoeff` for the symmetric projector on two copies (r = 1) and for one copy, `pathTree_rooted` and `star3_rooted` show that paths and the star with three leaves are instances, and `ex_accept` evaluates one case to 3/4.

`lean/TTNSTest/Distance.lean` (step (ii)), with TTNS(G, r) defined as the real vectors of Schmidt rank at most r at every edge cut:

- `far_imp_U`: if r ≥ 1 and the classical tree state ψ_p of a site-factor law is ε-far from TTNS(G, r), then Pr[y_k ∉ S_k for some k] ≥ ε² for all sets S_k of at most r letters. It rests on `cond_mem_ttns` (the conditioned state lies in TTNS(G, r)) and `overlap_cond` (its overlap with ψ_p). Farness is required against real vectors only, which is implied by farness against complex ones. Content: `ex_not_mem` gives a classical tree state on one edge that is not in TTNS(G, 1).

`lean/TTNSTest/Shuffle.lean`, `lean/TTNSTest/Acc.lean` and `lean/TTNSTest/Poisson.lean` (step (iii)):

- `shuf_le_restrict` and `shuf_groups`: adding letters does not increase f, and g disjoint groups of r + 1 distinct letters give f(w) ≤ (1 − 1/(r + 1)!)^g. Content: `shuf_example`, f = 1/2 for the word (1, 0) and r = 1, where the second bound is attained.
- `antitone_le_two_mix`: for a nonincreasing sequence a with values in [0, 1], a(M) is at most twice its mean at a Poisson(M/2) index. `poisson_split` and `poisson_indep` give the independence of the letter counts in disjoint blocks of a Poissonized word, and `poi_lower_tail` is the lower tail bound used in step (iv).

`lean/TTNSTest/HeavyEdge.lean`, `lean/TTNSTest/HeavyEdge2.lean` and `lean/TTNSTest/RSKCount.lean` (step (iv)), for a letter law with mass at least τ outside every set of at most r letters:

- `heavy_edge_one`: the acceptance E f(w) at one edge is at most 1/3 once Nτ ≥ (2r + 1)(Q_r ln 3 + 1). `edge_marginal` identifies it with the acceptance of the edge under p.
- `heavy_edge_two`: for r ≥ 2 it is at most 1/3 once Nτ ≥ 4e²r²β_r/(1 − e^(−β_r)). The Lean proof works with a fixed number of copies in place of the Poissonized count of step (iv).
- `card_noRej_le`: at most r^(2D) permutations of D letters have no strictly decreasing subsequence of length r + 1.
- Non-vacuity: `heavy_edge_example` and `heavy_edge_two_example` are instances of the two thresholds, `heavy_edge_zero` and `heavy_edge_two_zero` show that the conclusion fails with no copies, and `card_noRej_two` is a case of equality.

`lean/TTNSTest/BaseCopy.lean` (step (v)):

- `good_prob`: if Σ_k τ_k² ≤ U/4 and U > 0, then B(x) ≤ U/2 with probability at least 1/2. `Ux_ge`: for such x, U_x ≥ U/2.
- `base_copy`: if the acceptance given the base copy x is at most β for a set of x of probability at least 1/2, then the acceptance with M + 3 copies is at most 1/8 + β. Non-vacuity: `goodProb_hyp_example` and `baseCopy_example`.

`lean/TTNSTest/Thinning.lean` and `lean/TTNSTest/PoissonEdge.lean` (step (vii)):

- `thinning_bound`: for a split s ≥ 0 of p with Σ_k s(y, k) ≤ p(y), the acceptance of M further copies given x is at most 2 Π_k E[1 − [edge k shows r letters other than x_k]/(r + 1)!], with independent Poisson counts of means M s(y, k)/2. Non-vacuity: `thinning_hyp_example` and `evX_example`.
- `poisson_distinct`: if the letters other than x_k and outside any set of at most r − 1 letters have total rate at least θ, then r letters other than x_k appear with probability at least (1 − e^(−θ/r))^r. Content: `bound_fails_without_hyp` shows that the bound fails without the hypothesis.

`lean/axioms.txt` lists the axioms of the main theorems and of the content lemmas: only `propext`, `Classical.choice` (printed as `choice` in modules that open the namespace `Classical`) and `Quot.sound`.

Not formalized: for Theorem 4, the assembly of the steps into the condition on N and the final rejection probability, including the bounds Σ_k τ_k² ≤ U/4 at the end of step (iv) and θ_k ≤ τ_k in step (vi), the content of `WSSCoeff`, the commutation of the edge projectors, the acceptance of every state in TTNS(G, r) with probability 1, the description of TTNS(G, r) by Schmidt ranks at the edge cuts and the extension to local isometries; for Theorem 3, the truncation chain and the singular value step, the one-cut step through weak Schur sampling and the probability estimates of the type lemma; for Theorem 1, the distance of φ_G and the content of `HardInstanceAcc` (the reduction to the rank test on each edge and the identity between its acceptance probability and the longest strictly decreasing subsequence), all taken from [1].

## Simulations

`sim/poly_T0.py` (Python 3, no arguments) checks the single-edge bound of step (iv) of Theorem 4 for r = 2 to 30: the Poisson tail and block estimates and the distinct-letter estimate with the constants L_r, β_r of the theorem, and the count r^(2M) of permutations without strictly decreasing subsequences of length r + 1 against the hook length formula (M ≤ 14) and against brute force (M ≤ 7).

`sim/split_lp.py` (Python 3 with NumPy and SciPy; arguments: number of instances, seed) checks the splitting step (vi) of Theorem 4: on random laws with r = 2 and 3, up to 4 edges and alphabets of size up to r + 2, it solves the linear program and asserts Σ_k θ_k ≥ U_x/r (smallest ratio 1.57 over the instances with U_x > 0 among 300 random ones).

`sim/tree_accept.py` (Python 3 with NumPy; argument: seed) checks step (i) of Theorem 4 on trees that are not paths (a star with three leaves and a five-vertex spider) with random site-factor laws: the acceptance of the product of edge projectors, computed on the N-copy state by summing permutations of the copies, equals E[Π_k f(w_k)] to 10^(−9), for three orders of the projectors, N = 2 and 3 and r = 1 and 2.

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
