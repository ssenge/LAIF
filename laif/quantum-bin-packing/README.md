# Quantum exact Bin Packing below 2^n

Written 1 Dec 2026.

Bin Packing gets n items with integer sizes 1 ≤ s_i ≤ C and asks for the least number of bins of capacity C that hold all items, or whether k bins suffice. Classically it can be solved in O*(2^n) time by inclusion and exclusion over set partitions [1], and to our knowledge no algorithm in time O((2 − ε)^n) is known for the general problem. For a fixed number m of bins, randomized time O(2^{(1 − σ_m)n}) with a very small σ_m > 0 is known [2]. Quantum dynamic programming over subsets with precomputed tables gives O*(1.817^n) for vertex ordering problems and paths in the hypercube [3]. In Bin Packing the cost of an item depends on the load of the open bin, that is, on the whole history, so the problem does not have that form directly. A next-fit dynamic program with a lexicographic state removes this obstacle.

**Model.** Time counts quantum gates and classical operations, and an algorithm must answer correctly with probability at least 2/3. Theorem 1 uses quantum random access to classical memory (QRACM): a classical table is written once by a classical computation and then read in superposition, each read costing polylog of the table size. Corollary 2 and Theorem 3 use the stronger writable QRAM (QRAQM) of [4, 8], whose cells serve as reversible quantum workspace, with unit cost per access up to polynomial factors. Polynomial factors in n and log C are hidden in O*.

## Results

| Problem | Previous best bound | Quantum bound |
|---|---|---|
| Bin Packing, QRACM | O*(2^n) classical [1] | O(1.78659^n poly(n, log C)) time, table of 1.78657^n entries (Theorem 1) |
| Bin Packing, writable QRAM | O*(2^n) classical [1] | O*(1.74685^n) time, table of 1.74681^n entries, O*(1.40155^n) writable QRAM (Theorem 3) |
| Bin Packing, writable QRAM, total space O(1.430^n) | O*(2^n) classical [1] | O(1.784^n) time, O(1.430^n) QRAM, implied by [4] (Corollary 2) |
| Bin Packing, QRACM, small capacity C | O*(2^n) classical [1] | O*(C · 1.7274^n) time, implied by [11] (Theorem 3.6 and Observation 3.7 there, with junction state (bin, load) of Lemma 1) |

Theorems 1 and 3 are the fastest known for large capacities: Theorem 1 for C ≥ 1.079^n and Theorem 3 for C ≥ 1.022^n, up to polynomial factors. For smaller C the bound implied by [11] is faster.

Theorem 1 is the bound with read-only classical memory. With writable QRAM, Theorem 3 is faster, and Corollary 2 uses less total space.

### The next-fit dynamic program

A state is a pair (b, l): b bins are open so far and the last one holds load l. The start state is (0, C), meaning that no bin is open. States are compared lexicographically, and one item of size s acts by

  ext((b, l), s) = (b, l + s) if l + s ≤ C, and (b + 1, s) otherwise.

For a set W of items and a state σ, let Ext_W(σ) be the lexicographic minimum of the final state of next fit from σ over all orders of W, and dp(X) = Ext_X((0, C)). Let OPT(X) be the least number of bins for X, and m_X the least load of a bin over all packings of X into OPT(X) bins.

**Lemma 1.** (a) σ ≤ σ′ implies ext(σ, s) ≤ ext(σ′, s). (b) dp(X) = min_{i ∈ X} ext(dp(X − i), s_i), and for every 0 ≤ p ≤ |X|, Ext_X(σ) = min_{Y ⊆ X, |Y| = p} Ext_{X∖Y}(Ext_Y(σ)). (c) dp(X) = (OPT(X), m_X) for nonempty X.

*Proof.* (a) If b = b′ then l ≤ l′, and an item that fits after l′ also fits after l. If b < b′, the image of σ has first entry at most b + 1 ≤ b′; when b + 1 = b′ it is (b′, s), which is at most both (b′, l′ + s) and (b′ + 1, s). (b) Split each order after p items. By (a), next fit is monotone in its start state, so the minimum over the first part may be taken first. (c) Every run of next fit is a packing whose open bin is one of its bins, so dp(X) ≥ (OPT(X), m_X). Conversely, take an optimal packing B_1, ..., B_m with a lightest bin last and list its items bin by bin. By induction and (a), the state after B_1, ..., B_i is at most (i, s(B_i)): the first item x of B_{i+1} gives at most ext((i, C), x) = (i + 1, x), and the remaining items of B_{i+1} fit. ∎

**Lemma 2 (merge).** For every 0 ≤ k ≤ |X|, with dp(S) = (b_S, l_S), dp(X ∖ S) = (b_T, l_T),

  OPT(X) = min_{S ⊆ X, |S| = k} b_S + b_T − [b_S, b_T ≥ 1 and l_S + l_T ≤ C].

*Proof.* Each term counts the bins of a real packing: pack both parts optimally and merge their lightest bins when they fit. Conversely, list an optimal packing B_1, ..., B_m bin by bin and let S be its first k items. The bin B_j that is cut splits into P ⊆ S and Q ⊆ X ∖ S. Then dp(S) ≤ (j, s(P)), and reading the list backwards gives dp(X ∖ S) ≤ (m − j + 1, s(Q)). If both first entries are attained, l_S + l_T ≤ s(B_j) ≤ C and the term is m; otherwise the term is at most m anyway. ∎

**Lemma 3 (segment).** For every state (b, l) and set W, Ext_W((b, l)) is the minimum over F ⊆ W with l + s(F) ≤ C (and F = ∅ when b = 0) of (b + b_Z, l_Z), where (b_Z, l_Z) = dp(W ∖ F), and of (b, l + s(F)) when F = W.

*Proof.* Each candidate bounds a run of next fit from above: take the items of F first, which fit into the open bin and leave a state at most (b, C), then the items of W ∖ F in the order that attains dp(W ∖ F). Next fit from (b, C) is next fit from (0, C) shifted by b, so by Lemma 1(a) this run ends at most at (b + b_Z, l_Z). Conversely, in an optimal run from (b, l) the open bin receives some set F*, and the rest is a packing of W ∖ F* into new bins, which with a lightest bin last ends at or above (b + b_Z, l_Z) by Lemma 1(c). ∎

Lemma 3 extends a known state across a segment W with one quantum minimum finding over the 2^|W| subsets F, provided every dp(W ∖ F) is available.

### Theorem 1

There is a bounded-error quantum algorithm in the QRACM model that solves Bin Packing in time O(1.78659^n · poly(n, log C)). It uses a classical table of at most 1.78657^n entries of O(log n + log C) bits, computed classically in O*(1.78657^n) time, and poly(n, log C) qubits.

*Algorithm.* Fix k_0 = 0.26704, k_1 = 0.26739, k_2 = 0.27156, k_3 = 0.30683 and k_4 = 1/2. Every gap k_i − k_{i−1} is at most k_0. Sizes below are ⌊k_i n⌋.
1. Classically compute dp(Y) for all |Y| ≤ k_0 n by Lemma 1(b), in O*(Σ_{j ≤ k_0 n} C(n, j)) ≤ O*(2^{H(k_0)n}) time, and store it in QRACM. A set Y of size j sits at offset Σ_{i<j} C(n, i) + rank(Y), where rank is the combinatorial number system; ranking is a reversible poly(n) circuit.
2. For a set X of size k_i n with i ≥ 1, compute dp(X) as the minimum over Y ⊆ X with |Y| = k_{i−1} n of Ext_{X∖Y}(dp(Y)) (Lemma 1(b)). Here dp(Y) comes from level i − 1 (a table lookup at level 0), and Ext_{X∖Y} from Lemma 3 with one quantum minimum finding over F ⊆ X ∖ Y. Every dp((X ∖ Y) ∖ F) is a table lookup, because |X ∖ Y| ≤ k_0 n.
3. Output the minimum over S with |S| = ⌊n/2⌋ of the merge of dp(S) and dp([n] ∖ S) (Lemma 2). For odd n, the chain has one more level ⌈n/2⌉ with a gap of one item.

All minima use quantum minimum finding [7]. A state is encoded as the integer b(C + 1) + l, so the lexicographic order is the integer order, and an infeasible candidate in Lemma 3 gets a value above every state code.

*Errors.* An outer minimum finding calls an inner routine up to 2^{O(n)} times. Each inner call is therefore repeated O(n) times, the returned values are combined by a coherent majority vote (the minimum value is unique), and the garbage is uncomputed. This brings the error of each call to 2^{−Ω(n)}. The recursion has constant depth, so the overhead is a factor n^{O(1)}.

*Cost.* Let T_i be the time for one dp(X) at level i. Then T_0 = polylog, a segment at level i costs O*(2^{(k_i − k_{i−1})n/2}), and

  T_i = O*(C(k_i n, k_{i−1} n)^{1/2} (T_{i−1} + 2^{(k_i − k_{i−1})n/2})),  total O*(2^{H(k_0)n} + C(n, n/2)^{1/2} T_4).

With C(a, b) ≤ 2^{a H(b/a)} the exponent is max(H(k_0), 1/2 + e_4), where e_0 = 0 and e_i = (k_i/2) H(k_{i−1}/k_i) + max(e_{i−1}, (k_i − k_{i−1})/2). The values are 2^{H(k_0)} = 1.786561 for the table and 2^{1/2 + e_4} = 1.786588 for the quantum part. ∎

### Corollary 2

**Lemma 4 (restricted program).** Let F be a family of subsets of [n] with ∅ ∈ F. Set dp_F(∅) = (0, C) and, for X ∈ F, let dp_F(X) be the minimum of ext(dp_F(X − i), s_i) over all i ∈ X with X − i ∈ F and dp_F(X − i) finite, or +∞ if there is no such i. Then dp_F(X) is the minimum of the next-fit state over all orders of X whose prefix sets all lie in F, and +∞ if there is none.

*Proof.* Induction on |X|. Such an order of X is such an order of X − i followed by its last item i, with X − i ∈ F. By Lemma 1(a), ext(·, s_i) is monotone, so the minimum over the prefixes can be taken first, and it equals dp_F(X − i). ∎

dp_F([n]) takes |F| · poly(n, log C) time and space. If F_1, ..., F_q together support every order of [n], then min_j dp_{F_j}([n]) = (OPT, m_[n]) by Lemma 1(c): every finite value is a next-fit state, and an optimal order is supported by some F_j.

**Corollary 2.** With writable QRAM, Bin Packing can be solved with bounded error in time 2^{(0.515617 + 0.638624/2)n + o(n)} ≤ O(1.784^n), using 2^{0.515617n + o(n)} ≤ O(1.430^n) QRAM.

*Proof.* The time bound of [4] for permutation problems runs quantum minimum finding over a family F_1, ..., F_q of set systems that together support all permutations, with q ≤ P_S^{n+o(n)} and |F_j| ≤ S^{n+o(n)} [5]. Each value A(j) is computed by a dynamic program restricted to F_j, evaluated reversibly in writable QRAM. That proof uses only two facts: the restricted program returns the minimum over the supported orders, and the minimum over j is the optimum. For Bin Packing, Lemma 4 gives the first and Lemma 1(c) the second, with A(j) = dp_{F_j}([n]) encoded as an integer. With the bound P_S ≤ 2^{0.638624} at S = 2^{0.515617} from [6], the time is S^n P_S^{n/2} 2^{o(n)} and the space S^{n+o(n)}, up to factors poly(n, log C). ∎

### Theorem 3

The decomposition into four consecutive pieces and the colouring family are from [8], where pieces are paths with fixed endpoints. Here the junction between the two halves is the merge of Lemma 2, and each of the two middle pieces costs one quantum search by Lemma 3.

*Pieces and colouring.* Fix sizes a, b, c, d with a + b + c + d = n. A colouring is an r-set R ⊆ [n] of red items. For allowed pairs D = {(i, j) : C(r, i) C(n − r, j) ≤ 2^{ln}}, the family is F_R = {S : (|S ∩ R|, |S ∖ R|) ∈ D}. It has at most (n + 1)² 2^{ln} members, listed pair by pair through ranks within R and within [n] ∖ R. For a set X with |X| = a + b and |X ∩ R| = r_X, and Y = [n] ∖ X, let

  σ_X = min over A ⊆ X with |A| = a, |A ∩ R| = r_A, A ∈ F_R, of Ext_{X∖A}(dp_{F_R}(A)),
  τ_Y = min over C ⊆ Y with |C| = c of Ext_C(dp(Y ∖ C)),
  V(R) = min over such X of the merge of σ_X and τ_Y as in Lemma 2.

So the piece A comes from the restricted program of Lemma 4, B = X ∖ A continues it, the suffix Y is read backwards from D = Y ∖ C, and C continues D.

**Lemma 5.** (a) Every candidate value in σ_X, τ_Y and V(R) is the state, or the bin count, of a packing whose last bin has the stated load, so V(R) ≥ OPT, also when a search returns a candidate that is not minimal. (b) Let π* list an optimal packing bin by bin, with pieces A*, B*, C*, D* of sizes a, b, c, d and X* = A* ∪ B*. If |X* ∩ R| = r_X, |A* ∩ R| = r_A and F_R contains every prefix set of π* on A*, then V(R) = OPT.

*Proof.* (a) dp_{F_R}(A) is a next-fit state by Lemma 4. A candidate of Lemma 3 is the packing made of the bins of the start state, the set F added to the open bin, and the packing of dp(W ∖ F). Merging the last bins of packings of X and Y when they fit gives a packing of [n]. (b) Let B_j be the bin of π* cut after a + b items, with P its part in X* and Q the rest. Next fit along π* on X* ends at most at (j, s(P)) (proof of Lemma 1(c)). By Lemma 4, dp_{F_R}(A*) is at most next fit along π* on A*, so by Lemma 1(a) and Lemma 3, σ_{X*} ≤ (j, s(P)). Read backwards, Y* is packed as B_m, ..., B_{j+1}, Q, and the same argument gives τ_{Y*} ≤ (m − j + 1, s(Q)). The case analysis of Lemma 2 bounds the merge by m. ∎

**Lemma 6 (colouring probability).** Split the first a positions of π* into intervals of lengths L_t n with R_t n red positions each, and let (I_t, J_t) be the red and blue counts up to the end of interval t. Let g(i, j) = r H(i/r) + (1 − r) H(j/(1 − r)). If g is at most a constant η < l on every segment from (I_{t−1}, J_{t−1}) to (I_t, J_t), then for all large n at least half of the Π_t C(L_t n, R_t n) colourings of A* with these interval counts have every prefix pair in D.

*Proof.* At position k of interval t the red count is I_{t−1} n plus a hypergeometric variable with mean k R_t/L_t. The tail bound for sampling without replacement [9] gives a deviation above n^{2/3} with probability at most 2 exp(−2n^{1/3}), and a union bound over at most n prefixes leaves less than 1/2. Otherwise the prefix pair lies within n^{2/3} of the segment in each coordinate. Since H is concave, symmetric and H(0) = 0, |H(x) − H(y)| ≤ H(|x − y|) for |x − y| ≤ 1/2, so (1/n) log₂ C(rn, i) C((1 − r)n, j) ≤ η + H(n^{−1/3}/r) + H(n^{−1/3}/(1 − r)) < l. ∎

With R uniform among r-sets, the conditions of Lemma 5(b) hold with probability at least

  p = (1/2) Π_t C(L_t n, R_t n) · C(b, r_X − r_A) · C(c + d, r − r_X) / C(n, r),

by choosing the colours of A* first, then r_X − r_A red items in B* and r − r_X in Y*.

**Theorem 3.** With writable QRAM, Bin Packing can be solved with bounded error in time O*(1.74685^n). It uses a classical table of 1.74681^n entries read through QRACM and O*(1.40155^n) words of writable QRAM.

*Algorithm.* Classically compute dp(S) for all |S| ≤ max(b, c, d) and store it in QRACM. To decide OPT ≤ K, one trial prepares a uniform superposition of colourings R, builds the table dp_{F_R} of Lemma 4 in writable QRAM (entries in order of size, garbage uncomputed), and runs amplitude amplification over X of a check that computes σ_X and τ_Y and accepts if their merge is at most K. Here σ_X is a minimum finding over A, each candidate with an inner minimum finding over F ⊆ X ∖ A by Lemma 3, and τ_Y is a minimum finding over C with an inner one over F ⊆ C. Every value read from the table has size at most max(b, c, d). Trials are amplified over R with O(1/√p) rounds, and a binary search over K with O(log n) repetitions per decision gives OPT. Inner calls run with error 2^{−Ω(n)} as in Theorem 1. Errors are one-sided by Lemma 5(a), and Lemma 5(b) gives acceptance for every R satisfying its conditions.

*Cost.* With N_X = C(rn, r_X n) C((1 − r)n, (a + b − r_X)n), N_A = C(r_X n, r_A n) C((a + b − r_X)n, (a − r_A)n) and N_C = C((c + d)n, cn), the time is

  O*( Σ_{j ≤ max(b,c,d)} C(n, j) + [ 2^{ln} + √N_X (√N_A 2^{bn/2} + √N_C 2^{cn/2}) ] / √p ).

*Parameters,* in units of n/100000 (for other n, add items of size C, each of which raises OPT by exactly 1):

| a | b | c | d | r | r_X | r_A | l |
|---|---|---|---|---|---|---|---|
| 54421 | 11610 | 9379 | 24590 | 55125 | 21936 | 10948 | 0.487016 |

| Interval t | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|
| L_t | 26269 | 5292 | 6113 | 6382 | 6388 | 3977 |
| R_t | 514 | 535 | 1370 | 2373 | 3408 | 2748 |

The segment maxima of g are at most η = 0.487014 < l. With C(m, k) ≤ 2^{m H(k/m)} for the costs, log₂ p / n = −0.635475, and the four terms have bases 1.746801 (table), 1.746847 (building dp_{F_R}), 1.746783 (search over A) and 1.746752 (search over C). The writable QRAM holds (n + 1)² 2^{ln} = O*(1.40155^n) words. ∎

The condition "all large n" in Lemma 6 sets in at a constant size, since the margin l − η is a fixed constant; smaller n are solved by brute force.

## Scope

- Theorem 1 needs QRACM of 1.78657^n entries; without random access memory the scheme gives no speedup. The table is written classically before any quantum step.
- Corollary 2 holds at the single point S = 2^{0.515617} of [4]. Other points of the space and time tradeoff there are not covered. It rests on [4], [5] and [6] as stated there.
- Theorem 3 uses more total space than Corollary 2: its classical table has 1.74681^n entries, against O(1.430^n) for Corollary 2. It rests on Lemmas 1 to 6 and on quantum minimum finding, amplitude amplification [10] and a tail bound [9].
- The constant of Theorem 1 is the optimum of the stated family of schedules up to 10^{−5}, not a lower bound for Bin Packing.
- The comparison with the bound implied by [11] balances the classical precomputation of its schedule against its factor C. The thresholds 1.079^n and 1.022^n are rounded up.
- Sizes are integers in [1, C]. Items of size 0 can be removed, and an item larger than C makes the instance infeasible.

## Checks

- [sim/check_identities.py](sim/check_identities.py) tests Lemma 1(c) against brute force over bin assignments, and Lemma 2 for every split size, Lemma 3 from random start states and the chain identity of Lemma 1(b) for every p. It runs the whole algorithm of Theorem 1 with each quantum minimum finding replaced by an exhaustive minimum, for odd and even n, and tests Lemma 4 against all supported orders for random families and unions of random chains. It covers 600 random instances with n ≤ 8 and C from 1 to 64, including all-equal sizes and large items.
- [sim/constants.py](sim/constants.py) recomputes both exponents of Theorem 1 from the fixed schedule and asserts the stated bases 1.78659 and 1.78657. It re-optimizes the schedule over depths 1 to 5, and recomputes the space and time bases of Corollary 2.
- [sim/sharp_check.py](sim/sharp_check.py) tests Lemma 5 against brute force: for random instances with n ≤ 8, C from 1 to 64, random piece sizes, random allowed pairs D and random colourings, it computes V(R) with exhaustive minima and asserts V(R) ≥ OPT always and V(R) = OPT for every colouring that satisfies the conditions of Lemma 5(b).
- [sim/sharp_verify.py](sim/sharp_verify.py) recomputes the four exponents of Theorem 3 and the segment maxima of g from the integer parameters, and asserts the bases 1.74685 (time), 1.74681 (table) and 1.40155 (writable QRAM).
- [sim/sharp_opt.py](sim/sharp_opt.py) is the parameter search for Theorem 3 (constrained optimization over the piece sizes, colouring parameters and intervals).

**Not formalized:** Theorems 1 and 3, Lemmas 1 to 6 and Corollary 2 are Claims. Quantum minimum finding [7], amplitude amplification [10], the tail bound [9] and the results of [4], [5] and [6] are used as stated there.

## References

1. A. Björklund, T. Husfeldt, M. Koivisto. Set partitioning via inclusion-exclusion. SIAM Journal on Computing 39 (2009).
2. J. Nederlof, J. Pawlewicz, C. M. F. Swennenhuis, K. Węgrzycki. A faster exponential time algorithm for bin packing with a constant number of bins via additive combinatorics. SODA 2021. arXiv:2007.08204.
3. A. Ambainis, K. Balodis, J. Iraids, M. Kokainis, K. Prūsis, J. Vihrovs. Quantum speedups for exponential-time dynamic programming algorithms. SODA 2019. arXiv:1807.05209.
4. J. Dallant. Quantum space-time tradeoffs for TSP and hypercube path via extremal set systems. arXiv:2607.12374.
5. J. Dallant, L. Kozma. Improved space-time tradeoff for TSP via extremal set systems. arXiv:2604.05645.
6. A. Andoni, J. Dallant, L. Kozma, H. Yu. Optimal chain density, entropy, and space-time tradeoffs for the TSP. arXiv:2607.11311.
7. C. Dürr, P. Høyer. A quantum algorithm for finding the minimum. arXiv:quant-ph/9607014.
8. M. Miyamoto. Faster quantum algorithms for TSP and more. arXiv:2611.33730.
9. W. Hoeffding. Probability inequalities for sums of bounded random variables. Journal of the American Statistical Association 58 (1963).
10. G. Brassard, P. Høyer, M. Mosca, A. Tapp. Quantum amplitude amplification and estimation. Contemporary Mathematics 305 (2002).
11. C. Grange, M. Poss, E. Bourreau, V. T'kindt, O. Ploton. Moderate exponential-time quantum dynamic programming across the subsets for scheduling problems. arXiv:2408.05741.
