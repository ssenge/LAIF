# Gate counts for quantum factoring with the logarithmic exponent 1/2

2026-12-13

A recent preprint [1] claims a deterministic multitape Turing machine that multiplies two n-bit integers in time n(1 + log n)^{1/2+o(1)} with O(n) tape cells. This folder transfers that claim to circuits. At the granularity of records the construction is oblivious: the positions of the records and the order of the operations on them depend only on n, never on the operand bits. Hence n-bit multiplication has Boolean circuits of size n(log n)^{1/2+o(1)} with fan-in and fan-out bounded, and reversible circuits of the same size up to a constant factor. Inserted into the period-finding circuits, this gives quantum factoring circuits with n²(log n)^{1/2+o(1)} gates for the algorithm of [5] and n^{3/2}(log n)^{1/2+o(1)} gates per run for the algorithm of [3], against n² log n and n^{3/2} log n with the O(n log n) multiplication of [2]. All results here assume that the construction of [1, Sections 2 to 6] is correct.

## Results

| Quantity | Previous best bound | This folder (assuming the construction of [1]) |
|---|---|---|
| Boolean circuits for n-bit multiplication, fan-in 2 | O(n log n·4^{log* n}), as stated in [7]; O(n log n) on multitape machines [2] | **n(log n)^{1/2+o(1)}** gates, fan-out bounded (Theorem 1) |
| Reversible circuits for n-bit multiplication | O(n log n·4^{log* n}), implied by [7] | **n(log n)^{1/2+o(1)}** gates and ancillas (Corollary 2) |
| Factoring by period finding [5], gates | Õ(n²) [3]; O(n² log n·4^{log* n}), implied by [7] | **n²(log n)^{1/2+o(1)}** (Corollary 3) |
| Factoring with √n + 4 independent runs [3], gates per run | O(n^{3/2} log n) [3, Theorem 1.1] | **n^{3/2}(log n)^{1/2+o(1)}** (Corollary 3) |
| Coding gap in undirected multiple-unicast networks | (log n)^c for a small constant c > 0 [9, 10] | **(log n)^{1/2−o(1)}**, with maximum degree O(1) (Corollary 4) |

## Setting

Integers are given in binary. A Boolean circuit has gates of fan-in at most 2; its size is the number of gates. A reversible circuit uses NOT, CNOT and Toffoli gates on input, output and ancilla bits, with ancillas starting and ending in 0. A quantum circuit is counted in one- and two-qubit gates and Toffoli gates. A multitape Turing machine is oblivious if, for every n, the position of every head at every step is the same for all inputs of length n.

## Theorems

**Theorem 1.** Assume that the construction of [1, Sections 2 to 6] is correct. Then the product of two n-bit integers is computed by Boolean circuits of size n(log n)^{1/2+o(1)} in which every gate has fan-in at most 2 and fan-out at most 2.

**Corollary 2.** Under the same assumption there are reversible circuits with n(log n)^{1/2+o(1)} gates and ancillas that map |x, y, 0⟩ to |x, y, xy⟩, and for a fixed n-bit modulus N and a fixed a coprime to N, controlled circuits of the same size that map |c, y, 0⟩ to |c, a^c·y mod N, 0⟩ for y < N.

**Corollary 3.** Under the same assumption, the quantum circuit of [5] that factors an n-bit integer has n²(log n)^{1/2+o(1)} gates, and each of the √n + 4 runs of the quantum circuit of [3] has n^{3/2}(log n)^{1/2+o(1)} gates, with the same success guarantee as in [3] (under its number-theoretic assumption).

**Corollary 4.** Under the same assumption there are undirected multiple-unicast networks with n source-sink pairs, unit capacities and maximum degree O(1), in which network coding achieves rate 1 while every fractional multicommodity flow has rate at most (log n)^{−1/2+o(1)}. The constructions of [9, 10] give gaps (log n)^c for a small constant c > 0; in every undirected network the gap is O(log n), since the coding rate is at most the sparsest-cut value.

## Proof of Theorem 1

An oblivious machine with time T and a constant number of tapes gives a circuit of size O(T) [8]: unroll the computation, keep one block of wires per step for the state and the symbols under the heads, and connect each cell's value to the next step that visits that cell, which is known in advance; address and counter tracks are fixed by n and are hardwired. Every value is read once and rewritten once, and copy gates reduce the fan-out to 2 at most doubling the size. The same unrolling works at the granularity of records: if the positions of the records and the sequence of operations on them depend only on n, and every operation on a record of O(k) bits is replaced by a circuit of size O(k log k log log k), the circuit has size O(T·log k log log k).

Take the program of [1] for one fixed template j (Theorem 5.1 and Section 6.2 of [1]), without the universal schedule and without the interpreter, which are not needed for a circuit family. In each part below the movements of records are fixed by n and by the template parameters, and the data are only rewritten in place.

* Stream operations, interchange and transposition [1, Sections 2 and 3]: shifts, rotations and scalings are controlled by address fields, counters are address counters, the labels, rectangles, batch width and radix are fixed before the recursion starts, and records are moved by address permutations that "require no information about their contents" [1, Section 3]. The sign masks of the spectral conversion and the exceptional streams of the parity repair are fixed by addresses and frequencies, not by data [1, Section 2.4].
* Carry repair and switching networks [1, Lemmas 3.1 and 3.3]: the exceptional set, the destination ranks and the switch settings are computed from address keys.
* Walsh transforms on selected address bits [1, Lemma 4.1]: scalars are parities of address columns, and all words have fixed width O(k) with integer and fractional widths fixed in advance, k = ⌈log₂ 4⌈n/⌈log₂ n⌉⌉⌉; rounding is to a fixed grid.
* Packing, Chinese remaindering and the short transforms [1, Sections 5.1 to 5.3, Lemma 5.2]: primes, layouts, schedules and phase tables depend only on k; rotations are controlled by address digits.
* Rounding and carries [1, Section 5.4]: the final carry has O(k) bits; propagating it over the full width every time costs a constant factor.
* Operations inside a record (products of O(k)-bit words with the multiplier of [2], additions, signed fixed-point steps and rounding) are not specified at the level of head movements in [1], and their duration may depend on the data. In the circuit each of them is replaced by a circuit of size O(k log k log log k), for instance from [4]; since each takes at least k steps on the tape, this changes the total by a factor O(log k log log k) = (log n)^{o(1)}.
* For template j the program takes O_j(n(1 + log n)^{θ_j}) steps with θ_j = 1/2 + 1/(j + 2) at every sufficiently large n [1, Section 6.3]. For each n take the template whose circuit is smallest; letting j grow slowly with n gives n(log n)^{1/2+o(1)}. □

## Proof of Corollaries 2 and 3

Corollary 2. A Boolean circuit of size s with fan-in 2 becomes a reversible circuit with O(s) gates and s ancillas: compute every gate into a fresh ancilla with O(1) NOT, CNOT and Toffoli gates, copy the outputs with CNOT gates, and reverse the computation [6]. For modular multiplication, reduce xy modulo N with a constant number of multiplications by a precomputed approximation of 2^{2n}/N and a constant number of corrections, all of size O(s). For the controlled map, compute ay mod N into a temporary register, write it or y into a second register according to c with O(n) Toffoli gates, and clear the temporary register by reversing its computation; this gives |c, y, a^c·y mod N⟩ with O(s) gates. Swap the two registers and clear the old value y in the same way with a^{−1} mod N in place of a.

Corollary 3. The circuit of [5] uses O(n) controlled modular multiplications by fixed constants and an approximate quantum Fourier transform with O(n log n) gates, so Corollary 2 gives n²(log n)^{1/2+o(1)} gates. For [3], the circuit size is O(log D·(d log³ d + d log log D + n log n) + d·poly(log d)) [3, equation (6)] with M(k) = O(k log k) inserted for the products, where d = √n and log D = Θ(√n). The term n log n is the squaring and multiplication of an n-bit register e modulo N, and the term d log³ d comes from the recursion T(d) = 2T(d/2) + M(d log d) for the products of the small primes. With M(k) = k(log k)^{1/2+o(1)} the first becomes n(log n)^{1/2+o(1)}, the second d(log d)^{5/2+o(1)}, and the total is n^{3/2}(log n)^{1/2+o(1)}. The probability analysis of [3] does not depend on how the products are computed. □

Corollary 4. Shifting an n-bit string x by a given amount ℓ is multiplication by 2^ℓ, and 2^ℓ is produced from ℓ by a circuit of linear size, so Theorem 1 gives a circuit C for the shift function with fan-in and fan-out at most a constant c and size s = n(log n)^{1/2+o(1)}. As in [7, Section 4], fix a shift ℓ₀ for which at least n/2 of the pairs (x_j, y_{j+ℓ₀−1}) lie at distance at least (1/2)·log_{2c} n in the undirected graph of C, which exists since at most √n vertices lie within that distance of any vertex. With ℓ₀ hardwired, C with unit capacities is a network code of rate 1 for the n pairs. A multicommodity flow of rate r in the undirected graph sends r units along each pair, so the number of edges is at least r·(n/2)·(1/2)·log_{2c} n, while it is at most c·s. Hence r ≤ 4c·s/(n·log_{2c} n) = (log n)^{−1/2+o(1)}. □

## Scope

The results are conditional on the construction of [1, Sections 2 to 6]. Its obliviousness at the granularity of records is checked against the description in [1], part by part as listed above; the error analysis, the template existence proofs and the repair program of the companion Fourier paper cited there are taken as stated. The rate of the o(1) term is not explicit, since the templates of [1] are found by enumeration with existence proofs. Qubit counts are not optimized: the reversible circuits use as many ancillas as gates, and for [3] the intermediate values of the repeated squaring are kept, since squaring modulo N is not invertible.

## Lean

`lean/` (Lean 4.36.0-rc1, Mathlib revision pinned in `lean/lakefile.toml`; only `propext`, `Classical.choice` and `Quot.sound`, listed in `lean/axioms.txt`). Circuits are a concrete model (`ShorB`: lists of instructions with a size and an evaluation function); the cited results enter as named hypotheses, each a `def ... : Prop` and an argument of the theorem.

- `Assumption1` (`ShorB`): the construction of [1, Sections 2 to 6] in the following form, a model of oblivious record programs in which the permutations of the registers cost nothing; up to (log n)^{o(1)} factors this is the size statement of Theorem 1 itself, so the content of `theorem1` is the unrolling into a circuit of fan-in and fan-out 2 with the size count. The form is: for every ε > 0 and all large n an admissible program with record width k ≤ c₀ log n, whose operations are circuits of size at most c₀ k log k log log k, computes n-bit multiplication in total time at most C n (log n)^{1/2+ε}.
- `theorem1`: under `Assumption1`, for every ε > 0 there are K and N such that for n ≥ N there is a circuit of fan-in and fan-out at most 2 computing the n-bit product with at most K n (log n)^{1/2+ε} gates (`circuit_of_oblivious` is the unrolling, `size_le` the size count; `circuit_of_HvdH` is the same statement for an oblivious multiplier of time n log n).
- `ShorA` (not used by `ShorB` to `ShorE`): `ObliviousSimulation` is the classical simulation of an oblivious machine by a circuit [8] as a hypothesis, with `oblivious_circuit_family_size`, `size_from_running_time`, `fanout_two_size` for the size count.
- `ShorC`: `Thm1Cost` (the size bound of Theorem 1, as a hypothesis on a size function `M`; it is not derived from `ShorB.theorem1` in Lean), `BennettRev` ([6]), `ModMulStep`, `ShorCircuitCost` ([5]) and `RegevCircuitCost` ([3, equation (6)]) are the hypotheses. `cor2_arith`: arithmetic on abstract size functions: under `BennettRev` and `ModMulStep`, reversible multiplication and controlled modular multiplication have n (log n)^{e+o(1)} gates and ancillas (the construction of the reversible circuits is not modelled); `cor3_arith_shor`: n² (log n)^{e+o(1)} gates for the circuit of [5]; `cor3_arith_regev`: n^{3/2} (log n)^{e+o(1)} gates per run for [3]. The lemmas `Bnd.add`, `Bnd.mul_rpow`, `polylog_le`, `term_small_products` handle the o(1) terms.
- `ShorD`: `cor4_network_gap`: from a family of networks with maximum degree at most c, coding rate 1 and flow rate at most 4c · size/(n log_{2c} n) (`CodingGapReduction`, [7, 9, 10]) and size n (log n)^{1/2+o(1)}, the flow rate is at most (log n)^{−1/2+o(1)} and the gap is at least (log n)^{1/2−ε} for large n.
- `ShorE`: the graph part of Corollary 4: the ball bound in a graph of maximum degree 2c, the existence of a shift for which at least n/2 pairs lie at distance at least (1/2) log_{2c} n (`exists_far_shift_sqrt`), the flow bound r (n/2) d ≤ #edges for fractional multicommodity flows of unit capacity (`flow_edge_bound`), #edges ≤ c · size, and `cor4_reduction`: `CodingGapReduction` for the family of networks built from circuits with fan-in and fan-out at most c, from `CircuitIsNetworkCode` alone; the maximum degree is that of the directed graph (in-degree and out-degree separately, at most 2c for the undirected degree), and the cyclic shift has n outputs where [7] uses a non-cyclic shift with 2n outputs. Non-vacuity: `flow_bound_attained`, `flow_bound_fails_without_distance`, `exists_far_shift_content`, `exists_far_shift_fails_without_ball`, `circuitFamily_content`.
- Non-vacuity: `ObliviousSimulation_content`, `admissible_content`, `unroll_content`, `theorem1_content` (the conclusion fails for a circuit of size 0), `cor2_content`, `cor3_shor_content`, `cor3_regev_content` (`not_bnd_rpow`: the bounds are not trivial), `instFam_sizeBound`, `not_sizeBound_bad`, `cor4_content`.

- `ShorG`: the size bound `Thm1Cost` of `ShorC` derived from `Assumption1` (`thm1Cost_of_assumption1`, `thm1Cost_of_oblivious`), so that Corollary 2 (`cor2_from_assumption1`), Corollary 3 for Shor and Regev (`cor3_shor_from_assumption1`, `cor3_regev_from_assumption1`) and Corollary 4 (`cor4_from_assumption1`) follow from `Assumption1` and the other cited hypotheses; the shift-as-multiplication bound of Corollary 4 is the hypothesis `ShiftFromMul`, and the graph circuits of `ShorE` are not translated to the instruction-list circuits of `ShorB`. Non-vacuity: `shiftFromMul_content`, `thm1Cost_not_trivial` (failure of the bound for x^2); no explicit oblivious multiplier for all n is constructed, so `Assumption1` itself is not instantiated.

**Assuming:** `Assumption1` (the construction of [1]), `Thm1Cost`, `BennettRev` [6], `ModMulStep`, `ShorCircuitCost` ([5]) and `RegevCircuitCost` ([3]) for the circuit structure of [5] and [3], `SizeBound`, `CodingGapReduction` ([7, 9, 10]) and `CircuitIsNetworkCode` ([7, Section 4], with network coding as in [9, 10]): the circuit with the chosen shift hard-wired and unit capacities is a network code of rate 1 for the pairs. `ShorF` adds the undirected degree bound `undirected_degree_le` (at most 2c), the non-cyclic shift with 2n outputs (`shiftPair2`), and a bit-level semantics of network codes `IsRate1Code` with `CircuitIsNetworkCodeSem` and `cor4_reduction_sem`; non-vacuity `matchCircuit_code`, `matchCircuit_not_code`, `emptyFamily_not_code`. The statement `CircuitIsNetworkCode` of `ShorE` remains a property of a free field without a model of network codes (the empty family satisfies it). `ObliviousSimulation` [8] enters only the unused module `ShorA`. **Not formalized:** these results themselves.

## References

[1] OpenAI. The logarithmic exponent of integer multiplication on tapes. OpenAI Math Release preprint, 24 Nov 2026.
[2] D. Harvey, J. van der Hoeven. Integer multiplication in time O(n log n). Ann. of Math. 193 (2021), 563-617.
[3] O. Regev. An efficient quantum factoring algorithm. arXiv:2308.06572.
[4] A. Schönhage, V. Strassen. Schnelle Multiplikation großer Zahlen. Computing 7 (1971), 281-292.
[5] P. W. Shor. Polynomial-time algorithms for prime factorization and discrete logarithms on a quantum computer. SIAM J. Comput. 26 (1997), 1484-1509.
[6] C. H. Bennett. Logical reversibility of computation. IBM J. Res. Dev. 17 (1973), 525-532.
[7] P. Afshani, C. B. Freksen, L. Kamma, K. G. Larsen. Lower bounds for multiplication via network coding. ICALP 2019, arXiv:1902.10935.
[8] N. Pippenger, M. J. Fischer. Relations among complexity measures. J. ACM 26 (1979), 361-381.
[9] M. Braverman, Z. He. The multiple unicast conjecture is false. arXiv:2610.10108.
[10] X. Zhang, B. Li, Z. Li. Network coding can beat routing in undirected multiple-unicast networks. arXiv:2610.09367.

## Use of AI

The results and proofs in this folder were developed with Claude Opus 5.5 (Anthropic).
