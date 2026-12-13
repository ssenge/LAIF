# Gate counts for quantum factoring with the logarithmic exponent 1/2

2026-12-13

A recent preprint [1] claims a deterministic multitape Turing machine that multiplies two n-bit integers in time n(1 + log n)^{1/2+o(1)} with O(n) tape cells. This folder transfers that claim to circuits. The machine is oblivious: its head movements depend only on n, never on the operand bits. Hence n-bit multiplication has Boolean circuits of size n(log n)^{1/2+o(1)} with fan-in and fan-out bounded, and reversible circuits of the same size up to a constant factor. Inserted into the period-finding circuits, this gives quantum factoring circuits with n²(log n)^{1/2+o(1)} gates for the algorithm of [5] and n^{3/2}(log n)^{1/2+o(1)} gates per run for the algorithm of [3], against n² log n and n^{3/2} log n with the O(n log n) multiplication of [2]. All results here assume Theorem 1.1 of [1].

## Results

| Quantity | Previous best bound | This folder (assuming Theorem 1.1 of [1]) |
|---|---|---|
| Boolean circuits for n-bit multiplication, fan-in 2 | O(n log n) bit operations [2] | **n(log n)^{1/2+o(1)}** gates, fan-out bounded (Theorem 1) |
| Reversible circuits for n-bit multiplication | O(n log n), implied by [2] | **n(log n)^{1/2+o(1)}** gates and ancillas (Corollary 2) |
| Factoring by period finding [5], gates | O(n² log n), implied by [2] (see [3]) | **n²(log n)^{1/2+o(1)}** (Corollary 3) |
| Factoring with √n + 4 independent runs [3], gates per run | O(n^{3/2} log n) [3, Theorem 1.1] | **n^{3/2}(log n)^{1/2+o(1)}** (Corollary 3) |

## Setting

Integers are given in binary. A Boolean circuit has gates of fan-in at most 2; its size is the number of gates. A reversible circuit uses NOT, CNOT and Toffoli gates on input, output and ancilla bits, with ancillas starting and ending in 0. A quantum circuit is counted in one- and two-qubit gates and Toffoli gates. A multitape Turing machine is oblivious if, for every n, the position of every head at every step is the same for all inputs of length n.

## Theorems

**Theorem 1.** Assume Theorem 1.1 of [1]. Then the product of two n-bit integers is computed by Boolean circuits of size n(log n)^{1/2+o(1)} in which every gate has fan-in at most 2 and fan-out at most 2.

**Corollary 2.** Under the same assumption there are reversible circuits with n(log n)^{1/2+o(1)} gates and ancillas that map |x, y, 0⟩ to |x, y, xy⟩, and for a fixed n-bit modulus N and a fixed a coprime to N, controlled circuits of the same size that map |c, y, 0⟩ to |c, a^c·y mod N, 0⟩ for y < N.

**Corollary 3.** Under the same assumption, the quantum circuit of [5] that factors an n-bit integer has n²(log n)^{1/2+o(1)} gates, and each of the √n + 4 runs of the quantum circuit of [3] has n^{3/2}(log n)^{1/2+o(1)} gates, with the same success guarantee as in [3] (under its number-theoretic assumption).

## Proof of Theorem 1

An oblivious machine with time T and a constant number of tapes gives a circuit of size O(T): unroll the computation, keep one block of wires per step for the state and the symbols under the heads, and connect each cell's value to the next step that visits that cell, which is known in advance. Every value is read once and rewritten once, so fan-in and fan-out are bounded.

The machine of [1] is assembled as follows; in each part the head movements are fixed by n and by the template parameters, and the data are only rewritten in place.

* Stream operations, interchange and transposition [1, Sections 2 and 3]: shifts, rotations and scalings are controlled by address fields, counters are address counters, the labels, rectangles, batch width and radix are fixed before the recursion starts, and records are moved by address permutations that "require no information about their contents" [1, Section 3]. The sign masks of the spectral conversion and the exceptional streams of the parity repair are fixed by addresses and frequencies, not by data [1, Section 2.4].
* Carry repair and switching networks [1, Lemmas 3.1 and 3.3]: the exceptional set, the destination ranks and the switch settings are computed from address keys.
* Walsh transforms on selected address bits [1, Lemma 4.1]: scalars are parities of address columns, and all words have fixed width O(k) with integer and fractional widths fixed in advance, k = ⌈log₂ 4⌈n/⌈log₂ n⌉⌉⌉; rounding is to a fixed grid.
* Packing, Chinese remaindering and the short transforms [1, Sections 5.1 to 5.3, Lemma 5.2]: primes, layouts, schedules and phase tables depend only on k; rotations are controlled by address digits.
* Rounding and carries [1, Section 5.4]: the final carry has O(k) bits; propagating it over the full width every time costs a constant factor.
* Products of O(k)-bit words inside a record use the multiplier of [2] on tapes. In the circuit each of them is replaced by any circuit of size O(k log k log log k), for instance from [4]; since each such product takes at least k steps on the tape, this changes the total by a factor O(log k log log k) = (log n)^{o(1)}.
* The universal schedule [1, Section 6.3] runs fixed templates j with chunk counts r; whether an attempt completes within its marked region depends only on n. For a circuit family no schedule is needed: for each n take the circuit of the attempt (j, r) with the least size. Each fixed attempt takes O_{j,r}(n(1 + log n)^{θ_j}) steps with θ_j = 1/2 + 1/(j + 2) [1, Section 6.3], and letting j grow slowly with n gives n(log n)^{1/2+o(1)}. □

## Proof of Corollaries 2 and 3

Corollary 2. A Boolean circuit of size s with fan-in 2 becomes a reversible circuit with O(s) gates and s ancillas: compute every gate into a fresh ancilla with a Toffoli gate and NOT gates, copy the outputs with CNOT gates, and reverse the computation [6]. For modular multiplication, reduce xy modulo N with a constant number of multiplications by a precomputed approximation of 2^{2n}/N and a constant number of corrections, all of size O(s). For the controlled map, compute ay mod N into a temporary register, write it or y into a second register according to c with O(n) Toffoli gates, and clear the temporary register by reversing its computation; this gives |c, y, a^c·y mod N⟩ with O(s) gates. Swap the two registers and clear the old value y in the same way with a^{−1} mod N in place of a.

Corollary 3. The circuit of [5] uses O(n) controlled modular multiplications by fixed constants and a quantum Fourier transform with O(n log n) gates, so Corollary 2 gives n²(log n)^{1/2+o(1)} gates. For [3], the circuit size is O(log D·(d log³ d + d log log D + n log n) + d·poly(log d)) [3, equation (6)] with M(k) = O(k log k) inserted for the products, where d = √n and log D = Θ(√n). The term n log n is the squaring and multiplication of an n-bit register e modulo N, and the term d log³ d comes from the recursion T(d) = 2T(d/2) + M(d log d) for the products of the small primes. With M(k) = k(log k)^{1/2+o(1)} the first becomes n(log n)^{1/2+o(1)}, the second d(log d)^{5/2+o(1)}, and the total is n^{3/2}(log n)^{1/2+o(1)}. The probability analysis of [3] does not depend on how the products are computed. □

## Scope

The results are conditional on Theorem 1.1 of [1]. The obliviousness of the machine is checked against the description in [1], part by part as listed above; the error analysis and the template existence proofs of [1] are taken as stated. The rate of the o(1) term is not explicit, since the templates of [1] are found by enumeration with existence proofs. Qubit counts are not optimized: the reversible circuits use as many ancillas as gates.

## References

[1] OpenAI. The logarithmic exponent of integer multiplication on tapes. OpenAI Math Release preprint, 24 Nov 2026.
[2] D. Harvey, J. van der Hoeven. Integer multiplication in time O(n log n). Ann. of Math. 193 (2021), 563-617.
[3] O. Regev. An efficient quantum factoring algorithm. arXiv:2308.06572.
[4] A. Schönhage, V. Strassen. Schnelle Multiplikation großer Zahlen. Computing 7 (1971), 281-292.
[5] P. W. Shor. Polynomial-time algorithms for prime factorization and discrete logarithms on a quantum computer. SIAM J. Comput. 26 (1997), 1484-1509.
[6] C. H. Bennett. Logical reversibility of computation. IBM J. Res. Dev. 17 (1973), 525-532.

## Use of AI

The results and proofs in this folder were developed with Claude Opus 5.5 (Anthropic).
