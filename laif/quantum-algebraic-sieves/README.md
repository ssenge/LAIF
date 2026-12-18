# Quantum speedup of algebraic sieves: Hamiltonicity, TSP with small weights, k-path, set packing

Written 5 Nov 2026.

## Result

The algebraic sieves of [1] and [2] repeat a randomized run until it succeeds. A run fixes a random partition and random field values and then evaluates a sum of 2^L terms. The classical cost is 2^L/P, with P the probability that a run is admissible for a fixed solution. Amplitude amplification over the runs [3] costs 2^L/√P. With new parameters this gives the following bounds. All are bounded-error quantum decision algorithms with one-sided error, polynomially many qubits and no QRAM.

| Problem | Previous best bound | This folder |
|---|---|---|
| Hamiltonicity, undirected, n vertices | O*((4(√2 − 1))^n) = O*(1.6569^n) [1] | O*((8/3)^{n/2}) = O*(1.6330^n) |
| TSP, undirected, positive integer weights of total w | O*(w 1.6569^n) [1]; O*(1.728^n) quantum for any weights, with QRAM [4], rederived in [5]; a possible gap in the counting of [4] is discussed in [6], which gives O*(1.866^n) | O*(w 1.6330^n) |
| k-path, undirected | O*(1.6569^k) [2] | O*(1.6330^k) |
| p-packing of 3-sets | O*(3.3432^p) [2] | O*(2.804^p) |
| p-packing of 4-sets, 5-sets, 6-sets | O*(7.2562^p), O*(15.072^p), O*(30.82^p) [2] | O*(5.976^p), O*(12.316^p), O*(25.08^p) |

O* hides polynomial factors in n. For TSP the bound is below 1.728^n when w < 1.0578^n. TSP with arbitrary weights is unchanged, and so are Set Cover and Feedback Arc Set [4].

The packing baselines are the values of [2, Section 4.7], and 30.82 is 1.7707^6 from [2, Section 1.3]. The sums of 2^L terms are unchanged, so the gain comes only from the repetition. The gain for Hamiltonicity and k-path is a factor 1.0146^n.

## The argument

**Runs.** In each problem, a run is a function of (partition, field values) with value 0 or 1. It is 1 when a sum of 2^L terms over a field of characteristic two is nonzero. Each term takes polynomial time and space. If no solution exists, the sum vanishes as a polynomial, so every run gives 0. If a solution exists, a fixed solution is admissible for the partition with probability P, and then the run gives 1 with probability at least 1/2 over the field values, by the Schwartz-Zippel lemma, for a field of size at least twice the degree.

**Quantum.** A run is computed reversibly with 2^L poly(n) gates and poly(n) qubits: compute a term, add it to a register, uncompute it. Search over (partition, field values) with BBHT [3], cut off after O(1/√P) iterations, then decides with bounded error in time 2^L poly(n)/√P. A solution follows by self-reduction, at a polynomial factor.

**Hamiltonicity [1].** Split V into halves V1, V2. A Hamiltonian cycle with m arcs inside V1 needs L = n/2 + m labels. A fixed cycle has exactly m such arcs with probability at least C(n/2 − 1, n/2 − m − 1)²/C(n, n/2), from the counting in the proof of [1, Lemma 10]. Write s = n/2 − m and σ = s/n. Then 2^L/P^w has exponent n(1 − σ + w(1 − H(2σ))), with H the binary entropy. For w = 1 the minimum is at 2m/n = √2 − 1, which is [1]. For w = 1/2 it is at σ = 1/3, so m = n/6, with value n(3/2 − (1/2) log₂ 3). This gives (8/3)^{n/2}. Unbalanced splits give larger values. Polynomial space comes from [1, Section 4], with the special vertex s = min V1 and a field of size Θ(n²).

**TSP with small weights.** [1, Section 5] tabulates the evaluations T(l) of the sum at y = g^l, for all l below the field size, and reads off the lowest nonzero coefficient in y. That table is exponential when w is. Instead, fix a threshold W, add a random field element γ to the input of a run, and test c = Σ_l T(g^l) Σ_{j ≤ W} (γ g^{−l})^j ≠ 0. In characteristic two, c = Σ_{j ≤ W} γ^j c_j, where c_j is the coefficient of y^j. So c is a polynomial of degree at most n + W in the field values and γ, and it is nonzero exactly when an admissible tour of weight at most W exists. The inner sum is geometric, so no table is needed, and a run costs w 2^L poly(n) polylog(w). Binary search over W adds a factor log w. The field has size at least max{2(n + W), n²/3 + 2, w + 1}.

**k-path [2].** Colour the vertices at random with two colours. A path with k1 vertices of colour 1 and ℓ2 edges inside colour 2 needs L = k1 + ℓ2 labels, with probability P = 2^{−k} C(k1 + 1, k − k1 − ℓ2) C(k − k1 − 1, ℓ2) [2, Lemma 7]. Take k1 = k/2 and ℓ2 = k/6, for the same base (8/3)^{1/2}. The sum is taken for a fixed start vertex, and the start vertex is part of the search. Summed over all start vertices it vanishes, since each path cancels with its reversal.

**Set packing [2].** L = q p0 + (q − 1) p1 + (q − 2) p2, and P is [2, (16)], with p_j = β_j p. The optima of 2^L/√P are at (β1, β2) = (0.1331, 0.8601), (0.1658, 0.8216), (0.1805, 0.8032), (0.1888, 0.7924) for q = 3, 4, 5, 6. This holds for families of polynomial size.

## Machine check

`lean/QuantumSieve.lean` checks the exponents, with Lean 4.36.0-rc1 and Mathlib revision `d875a8de5222f62cf1c2fafc7984588adadc990a`. It contains no `sorry`, and its theorems use only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`). For n = k = 6t and L = 4t:

- `hamiltonicity_cost`: 4^L C(6t, 3t) ≤ ((3/2)(3t + 1))² (8/3)^{6t} C(3t − 1, 2t − 1)², which is 4^L/P ≤ poly(t) (8/3)^n with the P above.
- `kpath_cost`: 4^L 2^{6t} ≤ (3/2)(3t + 1)² (8/3)^{6t} C(3t + 1, 2t) C(3t − 1, t), the same for k-path.
- `choose_lower`: (27/4)^t ≤ (3t + 1) C(3t, t).
- `choose_sq_le`, `hamiltonicity_prob_le_one`, `kpath_prob_le_one` (content of the statements): the probabilities P in the two bounds are at most 1, through C(a, b)² ≤ C(2a, a).
- `hamiltonicity_cost_not_five_halves`, `kpath_cost_not_five_halves`: the base 8/3 cannot be replaced by 5/2, since the two inequalities then fail at t = 16 and t = 11.

`lean/QuantumSieveRun.lean` proves the run statements over a field of characteristic two in a model whose walks, labels and monomials are explicit data: the sum of the 2^L terms equals the sum over the labelled solution walks by inclusion and exclusion (`runSum_eq`), it vanishes when no solution exists (`runSum_eq_zero`, `not_runBit_of_no_solution`), it is nonzero with probability at least 1/2 over the field values when the partition is admissible for a solution and the field has at least twice as many elements as the degree (`runSum_ne_zero_prob`), and the run is marked with probability at least P/2 when an admissible partition has probability at least P (`marked_fraction`); the Hamiltonicity run cost (`ham_run_cost`, with the counting theorem for the partitions) and the k-path run cost (`kpath_run_cost`, from [2, Lemma 7] as a named hypothesis for k = 6t) combine this with the search bound of [3] as the named hypothesis `BBHT`. Instances and failure cases: `xModel_content`, `x2Model_fails`, `vanishing_fails_without_pairing`. The structure of the walks of the specific graph problems is the data of the model, not derived from graphs here, and no gate-level model of the reversible implementation is given.

`lean/QuantumSieveAll.lean` extends the Hamiltonicity bound to every even n and adds a counting statement and an identity. With hamP n m = C(n/2 − 1, n/2 − m − 1)² / C(n, n/2):

- `hamiltonicity_cost_all`: for every even n ≥ 6 there is m < n/2 with 4^{n/2+m}/hamP n m ≤ (n + 1)^6 (8/3)^n, that is, 2^L/√P ≤ (n + 1)³ (8/3)^{n/2} for L = n/2 + m.
- `ham_partition_count`: for even n ≥ 2 and m < n/2, the number of subsets S of the n-cycle with |S| = n/2 and exactly m arcs inside S is at least C(n/2 − 1, n/2 − m − 1)². Dividing by C(n, n/2) gives the probability P of the argument for a fixed cycle.
- `tsp_test_identity`: in a finite field F of characteristic two with a generator g of the multiplicative group and degrees D, W < |F| − 1, Σ_l T(g^l) Σ_{j ≤ W} (γ g^{−l})^j = Σ_{j ≤ W} c_j γ^j for T(y) = Σ_{j ≤ D} c_j y^j, the identity behind the threshold test.
- Content of the statements: `hamP_pos_le_one`, `ham_partition_count_content` (the count is 12 for n = 6, m = 1), `hamiltonicity_cost_all_content` (hamP 6 1 = 1/5 and hamP 12 2 = 25/231), `tsp_test_identity_content` (an instance of the threshold identity over the field with four elements, characteristic 2 and |F| − 1 = 3).

Modules with the prefix `U01` (one claim each, with `*_Axioms` modules; standard axioms only): `U01C1_*` (the mode bound for the binomial terms b(N,k) = C(N,k) 2^{N−k}, with Σ_k b(N,k) = 3^N and mode ⌊(N+1)/3⌋, and the squared cost quantity Θ² = 4^{|L|} 2^{n+1}/A for even and odd n ≥ 8); `U01C2_*` (the TSP cost: the exponent 4^l/P ≤ (2187/64)(3t+1)² (8/3)^n for n ≥ 6, the amplified cost 2^l/√P ≤ 6(n/2 + 1)(8/3)^{n/2}, cancellation of the cycle covers with several cycles in characteristic two, extraction by inclusion and exclusion, the count of admissible subsets for every n, the threshold identity with no false positives and at least half of the points nonzero; the search primitive of [3, Theorem 3] enters as the named hypothesis `BBHT`; these modules are supporting lemmas, and the cost statement of C2 is `U01Y_Tours.C2` below); `U01C3_*` (k-path: the run polynomial as a sum over subsets of walk sums, nonvanishing exactly when an admissible k-path exists, the probability formula by counting, the binomial and exponent estimates); `U01C4_*` (3-set packing: the choice of the split size n₁ with C(n, n₁) ≤ (N+1) C(N,X) C(n−N, n₁−X), the optimal fractions of the exponent G β = (3 − x) ln 2 − ½(H β + (β₁+β₂) ln 3 − 3 h(x/3)) with lower and upper bounds, `claim_C4`); `U01C5_*` (4-set packing: central binomial term bounds, sums over subsets of a union of disjoint blocks, the success probability analysis `gsum_eq`, `gAvg_ge` and the amplification, with the exponent 2^G ≤ 5.976); `U01C7_*` (6-set packing: binomial bounds in multiplicative form, counting of the n₁-subsets of a fixed type against a family of disjoint q-sets, the exponent computation); `U01C8_Gain` (4(√2 − 1)/√(8/3) ≥ 1.0146, hence the factor 1.0146^n over the classical bases); `U01C9_TSPBelow` (w (8/3)^{n/2} < 1.728^n for w < 1.0578^n); `U01C10_*` (the zero test over a finite field by Schwartz-Zippel, the label sieve, distinct monomials, the filter identity of the threshold test, and the abstract run theorem: zero at every point without a good term, and nonzero on at least half of the points with one); `U01C11_*` (Boolean and reversible circuits on bit strings over X, CNOT and CCNOT, compute, copy and uncompute with at most 4s + w gates, the round cost at most (j+1)(G_f + 6b), `round_cost`, `total_cost_le`, `iteration_gates`); `U01C12_*` (start-vertex cancellation for the k-path sieve in characteristic two by the reversal of a path, for k ≥ 2 vertices, with a two-vertex instance for non-vacuity). Open in Lean: the state-vector semantics of the Hadamard layers and of the amplitude analysis, the determinant link between the sieve value and the coefficient extraction for the set-packing claims, lemmas 6, 7, 9 and 10 for general (p, q) with odd n and the labelled cycle cover sum for Hamiltonicity, the counting derivation of the probability P for 3-set packing, and gate-level models of the full algorithms with qubit counts and the absence of quantum random access memory.

**Not machine-checked:** BBHT, the link between the arc count of the n-cycle (`arcsInside`, `hamP`) and the label count n/2 + m of the algorithm, including the orientation convention (special vertex, V₁ against V₂), the reductions of [1] and [2] (including that a run is admissible with probability P and that the sum is nonzero with probability at least 1/2), odd n and the cases of k not divisible by 6 for k-path, the choice of the minimizing parameter (an upper bound at one parameter value suffices), the reversible implementation, the rest of the TSP threshold test (that c is nonzero exactly when an admissible tour of weight at most W exists), and the set packing exponents, which are numerical.

## Numerical check

- `sim/check_sieve.py` enumerates the counts behind P for Hamiltonicity and k-path, reproduces the classical constants of [1] and [2], computes the new ones, and checks that unbalanced splits do not help.
- `sim/check_small_sieves.py` runs the four sieves over GF(2^k) on small inputs and asserts the following.
  - Hamiltonicity: the walk sum of [1, Section 4] agrees with the sum over paths, and there are no false positives.
  - Graphs made of two disjoint cycles: the sum vanishes, and it does not vanish when the mirror property of [1] is removed.
  - The marked fraction on the 6-cycle is at least P/2.
  - TSP: the threshold test decides the weight bound.
  - k-path: no false positives, with false positives when the palindrome filter of [2] is removed, and the cancellation over all start vertices.
  - Packing of 3-sets: no false positives, including families with prepackings but no packing.

  Sizes: n ≤ 10, k ≤ 6, q = 3.

Modules `lean/U01CM_*` (Lean: cost model with named primitive costs): claims C10 and C12 as budgets of the run: for a polynomial primitive allowance B, K trials and D evaluations per label subset, 42 K / √P queries, 420 B K D 2^L / √P gates, 3 B qubits and no quantum random access queries (`U01CM_Main`: `C10`, `C12`). The model is in `U01CM_Model` (a query is one invocation of the reversible predicate or a check of a measured value), the counting lemmas for the grouped contraction algorithm in `U01CM_ArbGroups`, independent tests at a common error budget in `U01CM_Generic`, the uniform split and the number of samples in `U01CM_Graph`, the types of a packing of p disjoint q-sets in `U01CM_Packing`, and satisfiable instances in `U01CM_Instances`. The primitives are named hypotheses: BBHT search iterations, checks, reflection gates and input wires (`BBHT`), reversible summand evaluation, addition, zero testing and scratch wires (`Reversible`), and counting, partition decoding and index registers (`Counting`).

Modules `lean/Units/*`: step lemmas of the amplified searches, each with its own `#print axioms` module, over the named interface of `Units/Hyp`. They give the amplification cost exponent of Hamiltonicity for every n ≥ 6 (`T02_Ham_cost_all_n`) and the minimizing parameter of its exponent (`T04_Ham_exponent_min`), the fraction of marked partition and field-value pairs (`T06_SZ_marking`), cancellation in characteristic two (`T07_Char2_cancellation`), the threshold polynomial and the binary search over the weight threshold of the TSP test (`T10_TSP_threshold`, `T11_TSP_binsearch`), the amplification cost exponent of k-path for every k ≥ 6 (`T15_Kpath_cost_all_k`), the probability of the packing partition with its count of subsets (`T16_Pack_count`), and the exponents of the amplified search for set packing with q = 3, 4, 5, 6 (`T17_Pack_q3`, `T18_Pack_q4`, `T19_Pack_q5`, `T20_Pack_q6`, with the entropy and type-class bounds in `T17*` and `T18*`), together with the numerical constants of the README (`T21_Constants`).

Modules `lean/U01Y_*` (Lean: cost model with named primitive costs; the primitives are summand evaluation, addition, zero testing, partition decoding, interpolation, reflection, input wires, work wires and counters): the circuit-model statements of C1, C2, C3 and C11. `U01Y_Generic` and `U01Y_Layers` give the real amplitudes of a binary register, the Walsh transform from single-wire layers and the two amplitudes of a search state. `U01Y_Search` gives the average success of a search with a lower bound on the marked fraction and the query bound, `U01Y_Run` the K independent trials and the single reversible run (`U01Y_Run.C11`: no false acceptance, acceptance at least 1 − δ/2 when a solution exists, query count, width and size of the run), `U01Y_Tours` undirected Hamiltonicity with balanced splits and three trials (`U01Y_Tours.C1`) and the minimum tour weight by one-sided threshold tests without a table of field values (`U01Y_Tours.C2`), and `U01Y_Paths` undirected k-paths with the start vertex in the register (`U01Y_Paths.C3`). Each theorem combines the decision statement with the query bound and the cost bound of the circuit. The hypotheses are named: the search guarantee of [3] (`BBHT`), the coefficient identity of [1, Lemma 9 and Section 5] (`TourSieve`), the threshold search (`ThresholdSearch`) and the primitive costs (`Costs`); the polynomial-time evaluation of the sieve summands of [1, Lemma 11] enters only through `Costs`, and the statements for Hamiltonicity are for n ≥ 6. `U01Y_Main` gives instances in which the hypotheses hold (`C1_nonvacuity`, `C2_nonvacuity`, `C3_nonvacuity`, `C11_nonvacuity`), and `no_tour` and `empty_search` show that the decisions can fail on an empty graph and an empty marked set.

## References

[1] A. Björklund. Determinant sums for undirected Hamiltonicity. SIAM J. Comput. 43(1), 2014. arXiv:1008.0541.

[2] A. Björklund, T. Husfeldt, P. Kaski, M. Koivisto. Narrow sieves for parameterized paths and packings. J. Comput. Syst. Sci. 87, 2017. arXiv:1007.1161.

[3] M. Boyer, G. Brassard, P. Høyer, A. Tapp. Tight bounds on quantum searching. Fortschr. Phys. 46, 1998. arXiv:quant-ph/9605034.

[4] A. Ambainis, K. Balodis, J. Iraids, M. Kokainis, K. Prūsis, J. Vihrovs. Quantum speedups for exponential-time dynamic programming algorithms. SODA 2019. arXiv:1807.05209.

[5] S. Caroppo, J. Vihrovs, D. Zajakina, A. Zajakins. Quantum time-space tradeoffs for exponential dynamic programming. arXiv:2604.02233.

[6] X. Bai, Y. Shang, H. Lin. Quantum divide-and-conquer for the traveling salesman problem: surpassing the 2^n barrier. arXiv:2606.07322.

## Use of AI

Claude Opus 5.5 (Anthropic) was used throughout this research: to explore approaches, to develop and check proofs, to write the simulation scripts and the Lean formalization, and to draft the text.
