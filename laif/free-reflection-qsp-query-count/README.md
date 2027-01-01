# Free-reflection quantum signal processing: the exact query cost of a degree-d polynomial is d + 1

_1 January 2027_

Free-reflection quantum signal processing [1] block-encodes noncommutative polynomials P(X_1, ..., X_N) in reflections (Hermitian unitaries) X_j, with queries to SELECT(X) = Σ_j |j⟩⟨j| ⊗ X_j or its controlled version and all other gates independent of X. A polynomial of reduced degree d can be block-encoded exactly with subnormalization 1 if and only if its universal norm sup_X ‖P(X)‖ is at most 1, and then 2d queries suffice, while d queries are necessary [1, Theorem 1.1 and Corollary 1.2]. The cost of the worst case is therefore between d and 2d. This folder determines it exactly: it is d + 1.

## Results

Let Q*(d) be the largest minimal number of queries of an exact block encoding of a universally contractive polynomial of degree d in N ≥ 2 reflections (complex coefficients). Then **Q*(d) = d + 1** for every d ≥ 1, so Q*(1) = 2, Q*(2) = 3 and Q*(3) = 4.

| | Statement | Status |
|---|---|---|
| Theorem A | For every d ≥ 1 and N ≥ 2, Q*(d) ≥ d + 1. The witness is P = R_d ⋯ R_1 with R_k = exp(iθ_k X_{s_k}) = cos θ_k + i sin θ_k X_{s_k}, adjacent letters s_k ≠ s_{k+1}, sin θ_k ≠ 0 and cos θ_d ≠ 0, for example θ_k = π/4. | Proof.paper |
| Theorem B | Every such product, for any angles, is implemented exactly by a circuit with d + 1 queries to the controlled SELECT and a logical ancilla register of dimension 3. | Proof.paper; exact numerics |
| Theorem C | Every universally contractive polynomial of degree d is block-encoded exactly by a circuit with at most d + 1 queries to the controlled SELECT. This uses the layer factorization of the completion in [1, Lemma 3.4 and Theorem 3.5] as input. | Proof.paper, relying on [1, Lemma 3.4, Theorem 3.5]; exact numerics |
| Consequence | Q*(d) = d + 1 for every d ≥ 1 and N ≥ 2. The bound of [1] leaves the range [d, 2d]; the extra d − 1 queries of the general construction are not needed, and the value d + 1 is attained by products of rotations. For real coefficients linear forms cost one query. | Proof.paper |

For some polynomials the cost is smaller than d + 1, for example a linear form with real coefficients needs one query.

## Proof of Theorem A

The circuit is U_q D_q U_{q−1} ⋯ D_1 U_0 on an ancilla register and the system, with U_t independent of X and D_t = Σ_c |c⟩⟨c| ⊗ x_{σ_t(c)}, x_0 = 1 (controlled SELECT). A circuit block-encodes P if the ⟨0|-to-|0⟩ block equals P(X) for every reflection tuple on every finite-dimensional space. Reduced words are a basis of the free algebra and are separated by finite-dimensional reflection tuples (the group Z₂^{*N} is residually finite), so the identity holds in the algebra.

**Lemma A.** Let P be unitary-valued. Every q-query block encoding of P has q ≥ 1 + min_{j ∈ {0, …, N}} deg(x_j P).

Proof. Since P(X) is unitary, the image of |0⟩ ⊗ ψ under the circuit has no junk, so it equals |0⟩ ⊗ P ψ. Put v = U_q^* |0⟩. Then the state before the last query has components v_c x_{σ_q(c)} P in the free algebra, and by the query-degree bound [1, Lemma 2.10] its degree is at most q − 1. A component with v_c ≠ 0 exists. □

**Theorem A.** For the polynomial above, min_j deg(x_j P) = d, so q ≥ d + 1.

Proof. The top word x_{s_d} ⋯ x_{s_1} has coefficient iᵈ ∏ sin θ_k ≠ 0, so j = 0 gives d. For j ∉ {0, s_d} the word x_j x_{s_d} ⋯ x_{s_1} is reduced of length d + 1 and arises only from the top word, so deg(x_j P) = d + 1. For j = s_d, x_{s_d} P = (cos θ_d x_{s_d} + i sin θ_d) P_{d−1}, and the word x_{s_d} x_{s_{d−1}} ⋯ x_{s_1} of length d is reduced, has coefficient cos θ_d · i^{d−1} ∏_{k<d} sin θ_k ≠ 0 and arises only from the top word of P_{d−1}; so the degree is d. If cos θ_d = 0 the last degree drops to d − 1 and the argument needs the hypothesis. □

The invariant is the degree of the single-letter translates x_j P, which the last query has to create from a fixed vector v. It is not a norm, and no semidefinite program is used. For d = 1 it gives Q*(1) ≥ 2 for (1 + iX)/√2 = exp(iπX/4), whose universal norm is 1 while its coefficient ℓ1 norm is √2, so one query (which gives ℓ1 norm at most 1) does not suffice.

## Proof of Theorem B

Write P_k = R_k ⋯ R_1, c_k = cos θ_k, s'_k = sin θ_k. Use the ancilla basis e_0, e_1, e_2 and the letters σ_t = (0, s_t, s_{t−1}) for 2 ≤ t ≤ d, σ_1 = (0, s_1, 0), σ_{d+1} = (0, s_d, s_d). The state F_k after the query t = k + 1 carried from the top has the form

F_k = a_k ⊗ P_k + b_k ⊗ x_{s_k} P_k, with a_k ⊥ b_k and |a_k|² = |b_k|² = 1/2.

At the top take v = (e_0 + e_1)/√2 and U_{d+1} with U_{d+1} v = e_0; then D_{d+1}(v ⊗ P) = F_d. For the step k → k − 1 use P_k = (c_k + i s'_k x_{s_k}) P_{k−1} and x_{s_k}² = 1: F_k = γ_0 ⊗ P_{k−1} + γ_1 ⊗ x_{s_k} P_{k−1} with γ_0 = c_k a_k + i s'_k b_k and γ_1 = i s'_k a_k + c_k b_k. From a_k ⊥ b_k and |a_k| = |b_k| one gets ⟨γ_0, γ_1⟩ = i c_k s'_k (|a_k|² − |b_k|²) = 0 and |γ_0|² = |γ_1|² = 1/2, so a unitary U_k can send the normalized γ_0, γ_1 to e_2, e_1, and the query D_k with letters s_{k−1} on e_2 and s_k on e_1 restores the invariant at level k − 1. After the last step F_{d+1} = |0⟩ ⊗ P. The extra query of the general bound [1] is saved because the compute step of layer k and the uncompute step of layer k + 1 are merged: the state carried between layers is the pair (P_k, x_{s_k} P_k) in two orthogonal ancilla directions.

`sim/construct.py` implements the circuit and checks, for 60 random instances with N = 2, 3, 4 and d ≤ 8 on random reflections of dimension 4, a block error of at most 2.5e-15 with exactly d + 1 queries, and the degree facts deg(x_j P) ≥ d for all j.

## Proof of Theorem C

Input from [1] (Theorem 1.1, Lemma 3.4, Theorem 3.5), used as stated: P = ⟨0|Ψ for a formal isometry Ψ of degree d that factors as Ψ = U_ℓ Λ_ℓ U_{ℓ−1} ⋯ U_1 Λ_1 U_0 J with ℓ ≤ d, unitaries U_k on an m-dimensional ancilla space independent of X, and multiplexed rotations Λ_k = Σ_c |c⟩⟨c| ⊗ (cos θ_{k,c} + i sin θ_{k,c} x_{σ_k(c)}) = cos_k + i sin_k D_k, where D_k = Σ_c |c⟩⟨c| ⊗ x_{σ_k(c)} is one query and D_k² = 1. Write ψ_0 = U_0 J|0⟩ and ψ_k = U_k Λ_k ψ_{k−1}.

Add a branch qubit b. The circuit carries the pair (ψ, D_k ψ), with ψ = ψ_{k−1}, in the two branches, each with weight 1/√2.

1. **Creation.** A Hadamard on b and one query with letter 0 on the branch b = 0 and letter σ_1(c) on b = 1 give (|0⟩ψ_0 + |1⟩D_1 ψ_0)/√2.
2. **Rotation (no query).** The c-controlled matrix [[cos θ, i sin θ], [i sin θ, cos θ]] on b maps (ψ, D_k ψ) to (Λ_k ψ, D_k Λ_k ψ), since D_k² = 1.
3. **Hand-over (one query).** Apply U_k on branch 0 and obtain (ψ_k, D_k U_k^* ψ_k). One query with letters σ_{k+1}(c) on b = 0 and σ_k(c) on b = 1 gives (D_{k+1} ψ_k, Λ_k ψ_{k−1}) because x² = 1; then U_k on branch 1 and a swap of the branches yield (ψ_k, D_{k+1} ψ_k), the invariant for k + 1. The single query uncomputes the old partner and computes the new one, which is where the factor two of the general construction is saved.
4. **End.** After step 2 for k = ℓ apply U_ℓ on branch 0, one query with letter 0 on b = 0 and σ_ℓ(c) on b = 1, U_ℓ on branch 1, and a Hadamard on b; the result is |0⟩ ⊗ ψ_ℓ, whose ⟨0| block is P.

The number of queries is 1 + (ℓ − 1) + 1 = ℓ + 1 ≤ d + 1. `sim/shift_circuit.py` builds random layered isometries and checks the circuit, with block error at most 2e-15 over 600 instances with N up to 4, ℓ up to 6 and ancilla dimension up to 7.

## Scope and limits

- Exact block encoding with subnormalization 1, in the model of [1] with the controlled SELECT. In the uncontrolled model the lower bound is unchanged.
- The lower bound holds for unitary-valued polynomials, including every product of rotations; the upper bound takes the layer factorization of [1] (Lemma 3.4, Theorem 3.5) and the free-product completion behind it as input. Approximate block encodings and subnormalization above 1 are not covered.
- The uncontrolled SELECT model is not covered by Theorems B and C.
- Not formalized in Lean.

## References

[1] M. Gao, Z. Ji. Free-reflection quantum signal processing. arXiv:2612.21570, 2026.
