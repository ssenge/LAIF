# Partial quantum search: an upper bound on the saved queries for every algorithm

2 Dec 2026

## Setting

A database of N = Kb items is split into K blocks of b items. One item x is marked, and the task is to name the block of x with as few oracle queries as possible. Finding x itself needs about (π/4)√N queries, and naming only its block saves a multiple of √b. The best known algorithm [1, 2] uses (π/4)√N − c_GRK(K)√b + o(√b) queries, where c_GRK(K) = η_K − α_K with tan(2η_K/√K) = √(3K − 4)/(K − 2) and cos 2α_K = (K − 2)/(2(K − 1)): c_GRK = 0.3253, 0.3370, 0.3398, 0.3418 for K = 2, 3, 4, 8, and √3/2 − π/6 = 0.3424 as K → ∞ [2, Eq. (21)]. In [1] it is shown that every algorithm with error O(N^{−1/4}) needs at least (π/4)(1 − 1/√K)√N − o(√N) queries, so the saving is at most (π/4)√b + o(√N). In the large-block limit, the algorithm of [1, 2] is optimal among algorithms built from global and local Grover steps [3].

Here the algorithm is arbitrary: any number of workspace qubits, adaptive unitaries, intermediate measurements, and a phase, bit or controlled oracle, with a number of queries T fixed in advance. The answer must be exact (zero error), except in Theorem 1 (b), which allows error δ on every input.

## Results

| Quantity | Previous best bound | This folder |
|---|---|---|
| Saved queries (π/4)√N − T of partial search, every K | at most (π/4)√b + o(√N) for error O(N^{−1/4}) [1] | at most c_0(K)√b + O(1) for exact algorithms and c_0(K)√b + O(√(δN)) for error δ, c_0(K) = (√K/2) arcsin(1/√K) ≤ 0.5554 (Theorem 1) |
| Saved queries of exact algorithms, K = 2, 3, 4, 8 | at most (π/4)√b + o(√N), implied by [1] | at most c_K√b + (√K/2) b^{1/4}√(1 + b^{−1/2}) for every b, c_K = 0.3368, 0.3529, 0.3449, 0.3666 (Theorem 3); the algorithm of [1, 2] saves c_GRK√b + o(√b) |

For K = 4, every exact algorithm saves at most 0.3449√b + O(b^{1/4}) queries, and the algorithm of [1, 2] saves 0.3398√b.

## Notation

Write Ψ = N^{−1/2} Σ_x |x⟩ ⊗ ψ_x for the joint state after t queries, where ψ_x is the state of the algorithm on input x. The oracle for x is O_x = 1 − 2E_x with mutually orthogonal projectors E_x (this covers phase, bit and controlled oracles with any workspace; measurements are deferred). The group S_b ≀ S_K of permutations that respect the blocks splits C^N into three isotypic parts with projectors Π_1 = J/N (the uniform vector), Π_2 = B − J/N (block-constant, sum zero) and Π_3 = 1 − B, of dimensions d_1 = 1, d_2 = K − 1, d_3 = N − K; here B averages over each block. Set p = ‖Π_1Ψ‖, s = ‖Π_2Ψ‖/√(K − 1) and r = ‖Π_3Ψ‖, so p² + (K − 1)s² + r² = 1. The algorithm need not be symmetric.

**Lemma A (one query).** A query maps Ψ to Ψ' = Ψ − 2ΠΨ with Π = Σ_x |x⟩⟨x| ⊗ E_x. Let h = ‖ΠΨ‖². Then
(a) ‖Π_jΠΨ‖² = (d_j/N) h for j = 1, 2, 3;
(b) √h ≤ g(p, s, r) := (p + (K − 1)s)/√N + √(1 − K/N) r, at Ψ and at Ψ';
(c) |p' − p| ≤ 2√(h/N) and |s' − s| ≤ 2√(h/N).
Unitaries of the algorithm act on the workspace only and leave p, s, r unchanged.

*Proof.* Since E_xE_y = 0 for x ≠ y, ΠΠ_jΠ = Σ_x (Π_j)_{xx} |x⟩⟨x| ⊗ E_x = (d_j/N)Π, which gives (a). Then h = ⟨Ψ, ΠΨ⟩ = Σ_j ⟨Π_jΨ, Π_jΠΨ⟩ ≤ Σ_j ‖Π_jΨ‖ √(d_j h/N), which is (b); since ΠΨ' = −ΠΨ, (b) holds at Ψ' too. Part (c) follows from Π_jΨ' = Π_jΨ − 2Π_jΠΨ and the triangle inequality. ∎

**Lemma B (start and end).** At the start p = 1 and s = 0. If the algorithm names the block exactly, then s = p at the end.

*Proof.* At the start all ψ_x are equal. At the end ψ_x ⊥ ψ_y for x, y in different blocks, so the Gram matrix M of the ψ_x is block diagonal. With S_k the sum of the entries of block k of M, ‖Π_1Ψ‖² = Σ_k S_k/N² and ‖(Π_1 + Π_2)Ψ‖² = K Σ_k S_k/N², so (K − 1)s² = (K − 1)p². ∎

**Theorem 1 (every N and K).** (a) Every exact partial-search algorithm makes T ≥ arccos(1/√K) / (2 arcsin(1/√N)) queries. So T ≥ (π/4)√N − c_0(K)√b − O(1) with c_0(K) = (√K/2) arcsin(1/√K): 0.5554 for K = 2, 0.5236 for K = 4, and c_0(K) → 1/2 as K → ∞. (b) An algorithm that names the block with error at most δ on every input makes T ≥ arccos(√(1/K + 2√δ)) / (2 arcsin(1/√N)) queries (for 1/K + 2√δ ≤ 1).

*Proof.* Write p = cos w and sin θ = 1/√N. By Cauchy-Schwarz, g ≤ sin θ cos w + cos θ sin w = sin(w + θ), so by Lemma A, p' ≥ cos w − 2 sin θ sin(w + θ) = cos(w + 2θ): one query increases w by at most 2θ. At the end, Lemma B gives K p² = p² + (K − 1)s² ≤ 1, so w ≥ arccos(1/√K), starting from w = 0. For (b), the final states of inputs in different blocks are told apart with error at most 2δ, so |⟨ψ_x, ψ_y⟩| ≤ 2√δ; splitting ‖Π_1Ψ‖² = N^{−2} Σ_{x,y} ⟨ψ_x, ψ_y⟩ into pairs in the same block (at most N²/K) and in different blocks gives p² ≤ 1/K + 2√δ at the end. ∎

For K = N this is the familiar bound for exact search of one marked item.

**Continuum problem.** Call a path (p(τ), s(τ)) with 0 ≤ s ≤ p admissible if |p'|, |s'| ≤ 2√(1 − p² − (K − 1)s²). Let V_K(p_0) be the least time in which an admissible path from (p_0, 0) reaches the line s = p, and V_K = V_K(1). The global Grover step moves along s = 0 and shows V_K ≤ arccos(p_0)/2 + V_K(p_0). The algorithm of [1, 2] corresponds to an admissible path of time τ_GRK = π/4 − c_GRK(K)/√K, so V_K ≤ τ_GRK.

**Theorem 2 (every N = Kb).** Every exact partial-search algorithm makes T ≥ √N V_K − (√N/2)√(e + e²) queries, e = b^{−1/2}. Equivalently T ≥ (π/4)√N − c√b − (√K/2) b^{1/4} √(1 + b^{−1/2}) for every c with V_K ≥ π/4 − c/√K.

*Proof.* With r = √(1 − p² − (K − 1)s²), g is a concave function of (p, s), and with e = b^{−1/2}, g ≤ e√(1 − r²) + r ≤ √(r² + e + e²) = √(ρ² − p² − (K − 1)s²), where ρ² = 1 + e + e². Interpolate (p_t, s_t) linearly between queries, with τ = t/√N. By Lemma A (b) at both ends of a step and concavity, the interpolated path satisfies |p'|, |s'| ≤ 2√(ρ² − p² − (K − 1)s²). Dividing p and s by ρ gives an admissible path from (1/ρ, 0) that reaches s = p by time T/√N (Lemma B). So T/√N ≥ V_K(1/ρ) ≥ V_K − arccos(1/ρ)/2 ≥ V_K − √(ρ² − 1)/2. ∎

**Theorem 3 (computer-assisted).** V_K ≥ 0.547270, 0.581704, 0.612969, 0.655794 for K = 2, 3, 4, 8. Hence every exact algorithm makes T ≥ (π/4)√N − c_K√b − (√K/2) b^{1/4} √(1 + b^{−1/2}) queries for every b, with c_K = 0.3368, 0.3529, 0.3449, 0.3666.

*Proof.* Let W be continuous and piecewise linear on a triangulation of {0 ≤ s ≤ p ≤ 1} whose edges include the line s = p, with W ≤ 0 on s = p and, on every triangle T, (|W_p| + |W_s|) · 2√(R_max(T)) ≤ 1, where R_max(T) = 1 − p_min² − (K − 1)s_min² bounds 1 − p² − (K − 1)s² on T. Along every admissible path, dW/dτ ≥ −1, so the path needs time at least W(1, 0). The program `sim/lpcal.py` maximizes W(1, 0) by a linear program on a rational mesh (uniform with width 1/n, refined near p = 1), shrinks the solution slightly and checks every constraint in exact rational arithmetic. The mesh is n = 100 for K = 2, 3, 8 and n = 400 for K = 4. Then c_K = √K (π/4 − V_K), rounded up; the lower bounds on V_K are rounded down. ∎

**Numerical observation.** The value V_K equals τ_GRK to within the mesh error for every K tested, and a calibration built from the global-local-global path satisfies the required gradient bound on 40 × 40 grids for K = 2, 3, 4, 5, 6, 8, 16, 64 to a relative violation of at most 6·10⁻⁷ (`sim/calib.py`). The optimum of the symmetric semidefinite program of exact partial search (`sim/scan.py`) gives savings constants 0.3255 (K = 2), 0.3399 (K = 4), 0.3421 (K = 8), 0.3427 (K = 32) at N up to 4·10⁶, against c_GRK = 0.3253, 0.3398, 0.3418, 0.3424.

## Scope

- Theorems 1 and 2 have written proofs; `sim/lemma_a.py` checks Lemma A on random instances with workspace. Theorem 3 rests on an exact rational check of a linear-programming certificate, for K = 2, 3, 4, 8 only.
- Theorems 2 and 3 are for exact (zero-error) algorithms; for algorithms with error, Theorem 1 (b) applies. Fractional-phase queries and query counts that depend on the input are not covered.
- That the constant of [1, 2] is optimal for every algorithm, c\*(K) = c_GRK(K), is supported numerically only.
- The error term of Theorems 2 and 3 grows like b^{1/4}; Theorem 1 has an O(1) error.

## Files

- `sim/lemma_a.py`: Lemma A on 300 random instances.
- `sim/bound.py`: the bounds of Theorems 1 and 2 against the exact optimum of the symmetric program and against the algorithm of [1, 2].
- `sim/lpcal.py K n [grade]`: the certificate of Theorem 3 (`lpcal.py 4 400 800` takes about 20 minutes and 2 GB; `lpcal.py 2 100 200` a few seconds).
- `sim/calib.py K [grid]`: the numerical calibration check.
- `sim/psym.py`, `sim/scan.py`: the symmetry-reduced semidefinite program of exact partial search and its savings constant.

## References

1. L. K. Grover, J. Radhakrishnan. Is partial quantum search of a database any easier? arXiv:quant-ph/0407122 (2004).
2. Y.-B. Jiang, X.-H. Wang, K. Zhang, V. Korepin. Asymptotic bounds on quantum partial search algorithm and its applications to parallel search. arXiv:2603.01462 (2026).
3. K. Zhang, K.-Y. Chen, X.-H. Wang, V. Korepin. Asymptotic optimality of Grover-Radhakrishnan-Korepin algorithm. arXiv:2604.15886 (2026).

## Use of AI

The programs, the certificates, the proofs and this text were developed with Claude Opus 5.5.
