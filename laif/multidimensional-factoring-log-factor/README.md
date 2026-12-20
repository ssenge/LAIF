# Multidimensional quantum factoring and discrete logarithms: one logarithmic factor less

Written 23 Nov 2026.

**Setting.** As in [1]: N ≤ 2^n, d = ⌈√(log N)⌉, and the multidimensional factoring algorithm [2], in its space-efficient form [3] and its discrete logarithm form [4], calls a quantum circuit O(√n) times. The circuit computes products of powers of d small primes b_1, …, b_d modulo N, and the classical part needs the lattice

L = {(e_1, …, e_d, f_1, …, f_r) ∈ Z^{d+r} : b_1^{e_1} ⋯ b_d^{e_d} x_1^{f_1} ⋯ x_r^{f_r} ≡ 1 (mod N)}

to have a basis of short vectors. In [1] this is proved unconditionally for random primes b_i ≤ d^{10d}, which have O(d log d) bits.

| | Problem | Previous best bound | This folder | Status |
|---|---|---|---|---|
| Thm 1 | Factoring and discrete logarithms modulo N ≤ 2^n, quantum circuit with O(√n) calls | O(n^{3/2} log³ n) gates and O(n log³ n) qubits [1, Thms 1.1 and 1.2], with O(n log² n) qubits stated in [1, Remark 1.3]; O(n^{3/2} log n) gates and O(n log n) qubits under the number-theoretic conjecture of [2, 3, 4] | O(n^{3/2} log² n) gates and O(n log² n) qubits | Lean, assuming the zero-free half plane Re s > 1/2 for the L-functions of all characters (claimed in [5], assumed here as an open hypothesis), [1, Prop. 3.9, Thm 3.18, Lemmas 4.1 and 4.2] and [3] as hypotheses; the inequalities of Lemma 1 also checked by script |

That the hypothesis on the zeros would remove a logarithmic factor is noted in [1, Section 1.4 (1)]. Here the proof is given: with that hypothesis, random primes up to X = e^{21d}, of O(d) bits, suffice for the short basis of [1, Thm 3.18], and all other steps of [1] stay as they are.

## The second-moment bound

For a character χ modulo N and H ≥ 1 let F_{χ,H}(b) = ∏_{i ≤ d} Σ_{|h| ≤ H} χ^h(b_i), as in [1, Definition 3.6].

**Lemma 1.** Let X = e^{21d}, let b_1, …, b_d be independent and uniform among the primes up to X not dividing N, and let H ≥ e^{10d}. Assume that L(s, ψ) has no zero with Re s > 1/2 for every non-principal character ψ modulo N, primitive or not. (This is claimed in [5] and assumed here; for an imprimitive ψ it also follows from the primitive case, since the two L-functions differ by finitely many Euler factors, whose zeros lie on Re s = 0.) Then, for d large enough,

Σ_{χ : ord(χ) ≥ e^{10d}} E[|F_{χ,H}(b)|²]^{1/2} ≤ d^{−2d} H^d.

*Proof.* By [1, Prop. 3.9] with α = 1/2, every non-principal ψ satisfies |Σ_{p ≤ X} ψ(p)| ≤ A π(X) X^{−1/2} log³(NX) for an absolute constant A. Since ψ(p) = 0 for p dividing N, at most log₂ N ≤ 2d² primes divide N, and π(X) ≥ 4d² for large d, this gives |E ψ(b_1)| ≤ 2A (d² + 21d)³ e^{−10.5d} ≤ e^{−10d} for d large. As in the proof of [1, Lemma 3.11],

E[|F_{χ,H}(b)|²] ≤ (2H + 1)^d (Σ_{|h| ≤ 2H} |E χ^h(b_1)|)^d.

If ord(χ) ≥ e^{10d}, at most 4H e^{−10d} + 1 of the h with |h| ≤ 2H make χ^h principal, and each of the other at most 4H + 1 terms is at most e^{−10d}. So the inner sum is at most 10 H e^{−10d}, and E[|F_{χ,H}(b)|²] ≤ 30^d e^{−10d²} H^{2d}. There are fewer than N ≤ e^{d²} characters, so the sum in the claim is at most e^{d²} 30^{d/2} e^{−5d²} H^d ≤ d^{−2d} H^d. ∎

Lemma 1 is stronger than the bound that [1, Prop. 3.14] gives for X = d^{10d} through the zero-density estimate and the exceptional characters of [1, Lemmas 3.11 to 3.13]: it sums over all characters of large order, not only over those trivial on the subgroup used there. With the hypothesis no character is exceptional, and the union bound over all characters suffices.

## Theorem 1, the proof

**Short basis.** The proof of [1, Thm 3.18] uses the primes b_i only through [1, Prop. 3.14]; the main term [1, Lemmas 3.7 and 3.8], the auxiliary lattice L_M with M ≤ e^{10d} [1, Lemma 3.4] and the geometry of numbers [1, Lemmas 3.16 and 3.17] hold for all b_i in (Z/NZ)^×. With Lemma 1 in place of [1, Prop. 3.14], the lattice L has a basis of vectors of ℓ₂ norm at most e^{42(d+r)} with probability 1 − O(d^{−d}), for random primes b_i ≤ e^{21d}.

**Sampling.** A uniform integer up to X is a prime not dividing N with probability at least c/log X = c/(21d), so d⁴ samples contain d such primes with probability 1 − O(1/N), as in [1, Lemma 4.3].

**Cost.** The only step of the circuit of [3, 4] that depends on the size of the b_i is the product ∏ b_i^{t_i} with t_i ∈ {0, 1} [1, Section 4.2]. For d numbers of m bits it takes O(m d log d · log(md)) operations [1, Lemma 4.1], and a reversible circuit of the same order of gates and qubits. With m = O(d) this is O(d² log² d) = O(n log² n), in place of O(d² log³ d) for m = O(d log d) in [1]. The circuit of [3] then has O(d(n log n + n log² n)) = O(n^{3/2} log² n) gates, and the qubit count is O(n log n) plus the O(n log² n) of the product, with the plain conversion of [1, Lemma 4.2] from classical to quantum circuits. The classical parts, the extra uniform element x for factoring [1, Lemma 4.5] and the discrete logarithm reduction [1, Section 4.2] are unchanged. ∎

The remaining logarithmic factor is the gap between primes of O(d) bits and the primes of O(log d) bits assumed in [2, 3, 4]. A related question, how many small primes with exponents 0 or 1 generate (Z/qZ)^× for almost all q, is studied in [6]. In Lemma 1 the bound on each character must beat the number of characters, about e^{d²}, which needs log X of order d; the case X = d^{O(1)} stays open.

## Scripts

`sim/check_bounds.py` checks the two inequalities of Lemma 1 numerically (the character bound from some d on for several values of A, and the union over e^{d²} characters for 2 ≤ d < 5000), and compares the product cost m d log d log(md) for m = log₂(d^{10d}) and m = log₂(e^{21d}); the ratio divided by log₂ d stays near a constant.

```
python sim/check_bounds.py
A=1: 2A (d^2+21d)^3 e^(-10.5d) <= e^(-10d) for all checked d >= 51
A=10: 2A (d^2+21d)^3 e^(-10.5d) <= e^(-10d) for all checked d >= 57
A=1000: 2A (d^2+21d)^3 e^(-10.5d) <= e^(-10d) for all checked d >= 68
A=1e+06: 2A (d^2+21d)^3 e^(-10.5d) <= e^(-10d) for all checked d >= 84
e^{d^2} 30^{d/2} e^{-5d^2} <= d^{-2d} for 2 <= d < 5000
n=1024: product cost old/new divided by log2 d = 0.35
n=4096: product cost old/new divided by log2 d = 0.35
n=16384: product cost old/new divided by log2 d = 0.35
n=65536: product cost old/new divided by log2 d = 0.35
```

## Lean

`lean/` (Lean 4.36.0-rc1, Mathlib revision pinned in `lean/lakefile.toml`; only `propext`, `Classical.choice` and `Quot.sound`, listed in `lean/axioms.txt`) proves Theorem 1 from the cited results, which enter as named hypotheses, each a `def ... : Prop` and an argument of the theorem:

- `GRH_Dirichlet`: no zeros of L(s, χ) with Re s > 1/2 for every non-principal Dirichlet character χ (GRH for Dirichlet L-functions, proved in Lean in [5] as `LFunction_ne_zero_of_half_lt_re`, of which this is the case χ ≠ 1; assumed here as a named hypothesis).
- `CharSumBound`: the bound |Σ_{p ≤ X} ψ(p)| ≤ A π(X) X^{−1/2} log³(NX) for non-principal ψ modulo N whose L-function has no zero with Re s > 1/2 [1, Prop. 3.9].
- `ShortBasisFromMoments`: [1, Thm 3.18] in the form used above: if the second-moment bound of Lemma 1 holds for the distribution of b, then the lattice L has a basis of norm at most e^{42(d+r)} with probability 1 − O(d^{−d}). For moduli N < e^{10d} the conclusion holds with no moment hypothesis (`U04Q.shortBasis_small_modulus`), so the hypothesis is needed only for e^{10d} ≤ N ≤ e^{d²}. It is proved from the cited lemmas of [1] by `shortBasisFromMoments_of_cited`, so that `theorem1` can be applied with the five hypotheses `Lemma34`, `Lemma37`, `Lemma38`, `Lemma316` and `Lemma317` ([1, Lemmas 3.4, 3.7, 3.8, 3.16, 3.17], stated for all tuples of units modulo N) in place of `ShortBasisFromMoments`. The original statements of [1, Prop. 3.14] and [1, Thm 3.18] are `Prop314` and `Thm318` in `MultiFactorSBHyp`.
- `ProductCostBound` ([1, Lemma 4.1]) and `CircuitCostBound` ([3] with [1, Lemma 4.2]): the operation count of the product of d numbers of m bits and the gate and qubit counts of the circuit. `ProductCostBound` is stated for all m and d ≥ 2, so it also constrains m = 0 (`U04Q.productCostBound_zero`: it forces T 0 d = 0). The restatement `U04Q.ProductCostBound2` asks for the bound for m ≥ 2 and d ≥ 2, the range of [1, Lemma 4.1], and is the form used by `U04Q.cost_theorem2`.

- `MulCircuitCited` and `ModCircuitCited`: cited result in the convention time = circuit size. Multiplication of two x-bit integers, and division with remainder, with circuits of size O(x log x) [7, Thm 1.1] (Newton division on top of fast multiplication).

Cost model. The cost model follows [1, Lemmas 4.1 and 4.2]: the operation count O(x log x) of multiplication [7, Thm 1.1], proved for multitape Turing machines, is taken as circuit size. With a general conversion of a multitape machine to circuits, all gate and qubit counts here and in [1] gain one logarithmic factor, so the saving of one logarithmic factor over [1] is unchanged.

What is proved:

- `first_moment_bound`, `second_moment_bound`, `lemma1`: under `GRH_Dirichlet` and `CharSumBound`, for all large d, every N ≤ e^{d²} and every H ≥ e^{10d}, the sum over the characters of order at least e^{10d} of E[|F_{χ,H}(b)|²]^{1/2} is at most d^{−2d} H^d, for d independent uniform primes up to ⌊e^{21d}⌋ not dividing N. The arithmetic of the two inequalities is `char_bound_arith` and `union_arith`.
- `pi_lower`: π(⌊e^{21d}⌋) ≥ 4d², and `sampling_step`: for d ≥ 1680 and N ≤ e^{d²}, the probability that d⁴ uniform integers up to ⌊e^{21d}⌋ contain fewer than d primes not dividing N is at most 1/N. `bits_le`: these primes have at most 31d bits.
- `cost_arithmetic`, `cost_theorem`: with d = ⌈√n⌉ and m ≤ 31d, m d log d log(md) ≤ 2000 n log² n, and the circuit has O(n^{3/2} log² n) gates and O(n log² n) qubits (the arithmetic of the cost, for gate and qubit counts given as abstract functions; the cost statement for the circuit is `U04CM_Main.theorem1`).
- `theorem1`: the four statements together (random primes give a short basis with probability 1 − O(d^{−d}); the sampling step; the bit length; the cost as arithmetic on abstract gate and qubit counts, with the explicit stage sums in `U04CM_Main.theorem1`).
- `MultiFactorShortBasis`, `MultiFactorSB*`: the derivation of `ShortBasisFromMoments` from the cited lemmas of [1] (the second-moment step, the L2 triangle inequality and Chebyshev's inequality, the choice of the two box sizes H₀ and H₁ and the norm bound e^{42(d+r)}). Non-vacuity: `shortBasis_instance`, `no_short_basis`, `shortBasis_needs_moments`.
- Non-vacuity: `cost_arithmetic_content`, `char_bound_arith_content`, `union_arith_content`, `lemma1_content` and `theorem1_content` (the two cost hypotheses hold for T = m d log d log(md) and the matching G and Q).

Modules `U04L1_Lemma1`, `U04T1_Circuit`, `U04T1_Params`, `U04T1_Product`, `U04T1_Cost` (with `U04L1_Axioms`, `U04T1_Axioms`): `U04L1_lemma1` restates Lemma 1 in its final form (the same X = ⌊e^{21d}⌋, N ≤ e^{d²}, H ≥ e^{10d}, characters of order at least e^{10d}, and an existential d₀) under `GRH_Dirichlet` and `CharSumBound`, with `U04L1_conditions_satisfiable` for its side conditions. For Theorem 1 the cost is counted through an explicit circuit model: Boolean circuits with an evaluation semantics (free wiring, unary and binary gates of the full binary basis, constants, sequential and parallel composition, size = number of gates and constants, numbers read least significant bit first); the product circuit computing ∏ a_i^{t_i} mod N for bits t_i and classical constants a_i of at most w bits, by a balanced tree of multiplications followed by one division with remainder (`prodTree_val`, `prodTree_size_le`, `prodMod_val`, `prodMod_size`, `product_circuit`), with the multiplication and division circuits of size O(x log x) as the named hypotheses `MulCircuitCited` and `ModCircuitCited` (cited result in the convention time = circuit size, see the cost model paragraph below); the parameter arithmetic for d = ⌈√n⌉ with k ∈ {1, 2} extra elements (`Params.sqrt_bounds`, `Params.x_bounds`); and the gate and qubit counts of the sampling circuit built on the product circuit (`sampler_cost`), where the cost of the quantum sampling circuit in terms of the size of the product circuit is a cited result.

**Assuming:** the hypotheses above. **Not formalized:** the explicit formula behind [1, Prop. 3.9], the proofs of the cited lemmas of [1], and the circuits of [3, 4]; the cost clause of `theorem1` counts gates and qubits through `CircuitCostBound`, not through a circuit model, and the cost claim of Theorem 1 is `U04CM_Main.theorem1`, which bounds the explicit stage sums `gates` and `qubits` from the named primitive costs. The gate and qubit bounds are proved from `ProductCostBound` and `CircuitCostBound` for functions that satisfy them; `CircuitCostBound` is stated for all n, d ≥ 2 and m (the use in the proof has d = ⌈√n⌉). The dependent form of the short basis statement, with x_1, …, x_r depending on b as in [1, Thm 3.18], is `ShortBasisFromMomentsDep` in `MultiFactorFix1`: it is derived from the cited lemmas (`shortBasisDep_of_cited`), it implies `ShortBasisFromMoments` (`shortBasisFromMoments_of_dep`), and `theorem1_dep` is Theorem 1 with it; `CircuitCostBound` is restricted to d = ⌈√n⌉ in `circuitCostBoundSqrt_of_all` and `cost_theorem_sqrt`. Non-vacuity of the moment lemmas is shown for small cases (`lemma1_content`, `shortBasis_instance`) and, with moduli N > 1, by `shortBasisDep_instance`, `lemma1_content_N2`, `lemma1_content_small`, `second_moment_content_N2` and `shortBasisDep_needs_moments`; the cost hypotheses hold for T = m d log d log(md) (`circuitCostBoundSqrt_content`, `cost_needs_hypothesis`).

Modules `lean/U04CM_*` (Lean: cost model with named primitive costs): the gate and qubit counts of the circuit of Theorem 1 as sums over the stages (`U04CM_Product`: one leaf per selection bit, with the cost of the multiplications at each height; `U04CM_Sampler`: the oracle loop with two updates and one conjugated operation with its inverse; `U04CM_Main`: the total). The primitives are named hypotheses: multiplication and division with remainder [1, Lemma 4.1] and [3, Lemma 5.5], reversible conversion [1, Lemma 4.2] and [3, Lemma A.1], modular multiplication [3, Corollary 1.2], oracle initialization and loop operations [3, Lemmas 4.1, 5.1, 5.2, 5.4], and sampling precision, state preparation and Fourier transforms [4, Lemma 3].

Modules `lean/U04Q_Lattice`, `lean/U04Q_Cost`, `lean/U04Q_Main` (Lean, with `lean/U04QAxioms.lean`): a short basis for small moduli from the Hermite normal form, and the cost statement for m ≥ 2. `U04Q_Lattice`: `exists_short_basis_of_contains` (every additive subgroup L of ℤⁿ that contains M·ℤⁿ, M ≥ 1, is generated by n vectors of L with every coordinate of absolute value at most M, by induction on n over the first coordinate), `smul_totient_mem_relLat` (φ(N)·v lies in the relation lattice of any tuple of units modulo N, by Euler's theorem), `exp_sqrt_le_exp` (e^{10d} √(d + r) ≤ e^{42(d + r)}) and `dirichlet_orderOf_dvd_six` (every Dirichlet character modulo 7 has order dividing 6). `U04Q_Main`: `shortBasis_small_modulus`, unconditionally for every d ≥ 1, r, every modulus N < e^{10d} and every b and x, the lattice `InRel N d r b x` has a generating set of d + r vectors of Euclidean norm at most e^{42(d + r)}: the basis of `exists_short_basis_of_contains` with M = φ(N) ≤ N has coordinates at most φ(N), hence norm at most φ(N) √(d + r) ≤ e^{10d} √(d + r). This shows that the moment hypothesis of `ShortBasisFromMoments` is only needed for e^{10d} ≤ N ≤ e^{d²}. Non-vacuity and range: `shortBasis_instance_7` (N = 7, d = 2, r = 1, b = (3, 5), x = (3): all side conditions of `ShortBasisFromMoments` hold, the sum over characters of large order is empty since every character modulo 7 has order dividing 6, and the set of tuples with a short basis has full cardinality by `shortBasis_small_modulus`); `no_short_basis_range` (for d ≥ 45, a modulus for which `InRel N d 1 (fun _ => 1) x` has no basis of norm at most e^{42(d + 1)} satisfies N ≥ e^{10d}); `shortBasis_needs_range` (for every d ≥ 45 there is N with e^{10d} ≤ N ≤ e^{d²} and x such that this lattice has no such basis, so the range N < e^{10d} cannot be extended to N ≤ e^{d²} without a further hypothesis). `U04Q_Cost` and `U04Q_Main`: `ProductCostBound2` is [1, Lemma 4.1] restricted to m ≥ 2 and d ≥ 2, `productCostBound_zero` shows that the form of `ProductCostBound` for all m forces T 0 d = 0, and `productCostBound2_not_sq` shows that the cost (m d)² does not satisfy `ProductCostBound2`. `cost_theorem2`: from `ProductCostBound2` and `CircuitCostBound`, for n ≥ 4, d = ⌈√n⌉ and 2 ≤ m ≤ 31d, the circuit has at most C n^{3/2} log² n gates and at most C n log² n qubits. Non-vacuity: `cost_theorem2_content` (T m d = m d log d log(md), G n d m = d (n log n + T m d) and Q n d m = n log n + T m d satisfy both hypotheses, and the parameter range is inhabited by n = 4, d = 2, m = 2). All of these use only `propext`, `Classical.choice` and `Quot.sound`.

Modules `lean/U04T1_*`: the probabilistic steps of Theorem 1 over finite groups of units and lattices: characters and their kernels (`U04T1_Count`, `U04T1_Perp`), the joint weight of cosets and measurement outcomes (`U04T1_Inner`), independent runs (`U04T1_Runs`), the short basis theorem with its parameters (`U04T1_SB`, `U04T1_SB1`, `U04T1_SBCount`, `U04T1_SBMain`, `U04T1_SBThm`), the exponential form of the sampling step (`U04T1_SamplingExp`, `U04T1_SamplingLaw`), the cell index and the numeric facts used (`U04T1_Geom`, `U04T1_Facts`), the read-off of a vector from a basis list (`U04T1_Read`), the prime range of the pipeline (`U04T1_Pipe`) and the model (`U04T1_Model`).

## Use of AI

Claude Opus 5.5 (Anthropic) was used throughout this research: to explore approaches, to develop and check proofs, to write the check scripts, and to draft the text.

## References

1. C. Pilatte. Unconditional correctness of recent quantum algorithms for factoring and computing discrete logarithms. arXiv:2404.16450, 2024.
2. O. Regev. An efficient quantum factoring algorithm. arXiv:2308.06572, 2023.
3. S. Ragavan, V. Vaikuntanathan. Space-efficient and noise-robust quantum factoring. arXiv:2310.00899, 2023.
4. M. Ekerå, J. Gärtner. Extending Regev's factoring algorithm to compute discrete logarithms. arXiv:2311.05545, 2023.
5. A Lean proof of the Riemann hypothesis and of the hypothesis for Dirichlet L-functions, November 2026. https://leanprover-community.github.io/blog/posts/riemann-hypothesis/ (theorem list: https://math.mit.edu/~drew/grh/). Lean library: https://github.com/Deicyde/riemann-hypothesis
6. On the generation of multiplicative groups by small primes. arXiv:2609.25393, 2026.
7. D. Harvey, J. van der Hoeven. Integer multiplication in time O(n log n). Annals of Mathematics 193 (2021).
