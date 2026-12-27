# The W state needs exactly 2n − 3 CNOT gates

2026-12-27

Setting. Exact preparation of the n-qubit W state W_n = (|10…0⟩ + |01…0⟩ + … + |0…01⟩)/√n from |0…0⟩, up to a global phase, with arbitrary single-qubit gates (free), CNOT gates between any two qubits, and no ancilla qubits and no measurements. The cost is the number of CNOT gates. The same model is used in [dicke-state-cnot-counts](../dicke-state-cnot-counts/).

## Results

| n | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|
| lower bound ⌈(15n − 3)/14⌉ [5] | 3 | 5 | 6 | 7 | 8 |
| exact count 2n − 3 (this note) | 3 | 5 | 7 | 9 | 11 |

**Theorem 1 (lower bound).** For every n ≥ 2, preparing W_n needs at least 2n − 3 CNOT gates.

**Theorem 2 (upper bound).** For every n ≥ 3, W_n is prepared with 2n − 3 CNOT gates, using neighbouring qubits only. Hence the exact count is 2n − 3, on all-to-all connectivity and on a line. The count 2n − 3 for W states is stated in [2]; the circuit below is given for completeness. Logarithmic-depth and linear-depth W-state circuits with more gates are in [4].

Theorem 1 also holds for every two-qubit gate of the form (A ⊗ B) diag(1, 1, 1, t) (C ⊗ D) with single-qubit A, B, C, D (every controlled-U gate is of this form), because the proof uses only that such a gate is a 2 × 2 matrix on one edge of a network (Section 2).

Previous best bounds: ⌈(15n − 3)/14⌉ for every W-like state, hence for W_n [5]; Ω(n) for Dicke states in general [6]; the count 2n − 3 [2], with 3, 5, 9, 12 CNOT gates for n = 3, …, 6 in the experiments of [3]; the conjecture that 2N − 3 is optimal, from numerical synthesis for N = 4, 6, 8 [1].

## 1. The circuit (Theorem 2)

Qubits q_0, …, q_{n−1}. Apply R_y(α) to q_0 with sin(α/2) = 1/√n, then CNOT(q_0 → q_1) and X on q_1. For i = 1, …, n − 2 apply R_y(φ_i/2) to q_{i+1}, CNOT(q_i → q_{i+1}), R_y(−φ_i/2) to q_{i+1}, CNOT(q_{i+1} → q_i), with sin(φ_i/2) = 1/√(n − i). The count is 1 + 2(n − 2) = 2n − 3.

After the first three gates the state is (|10⟩ + √(n − 1) |01⟩)/√n on (q_0, q_1). Round i acts on (q_i, q_{i+1}) with q_{i+1} still in |0⟩: it leaves |00⟩ fixed, and on |10⟩ it gives R_y(−φ_i/2) X R_y(φ_i/2)|0⟩ = cos(φ_i/2)|1⟩ + sin(φ_i/2)|0⟩ on q_{i+1}, and the last CNOT turns the pair into cos(φ_i/2)|01⟩ + sin(φ_i/2)|10⟩. The excitation therefore stays on q_i with squared weight (n − i)/n · 1/(n − i) = 1/n and moves on with weight (n − i − 1)/n. After round n − 2 every qubit carries weight 1/n. `sim/w_chain.py` checks n = 3, …, 7 with exact algebraic numbers.

## 2. Proof of Theorem 1

**Networks.** A network is a connected multigraph G. Every vertex v carries a binary variable x_v and a weight vector w_v ∈ ℂ², every edge uv a 2 × 2 matrix M_{uv}(x_u, x_v), and each of n output legs j sits on a vertex a(j) with a 2 × 2 matrix L_j(y_j, x_{a(j)}). The network defines T(y) = Σ_x ∏_v w_v(x_v) ∏_e M_e ∏_j L_j. Write b(G) = |E| − |V| + 1 for the cycle rank.

**From circuits to networks.** CNOT = (1 ⊗ H) CZ (1 ⊗ H) and CZ = diag(1, 1, 1, −1) is a diagonal gate, i.e. one edge between two binary variables. Give each end of each CNOT its own variable (2C variables for C gates) and join consecutive variables on a qubit line by an edge that carries the single-qubit gate; |0⟩ becomes the weight of the first variable of a line, and the last gate the matrix of the leg. A line without a CNOT would be a product factor, which W_n does not have. The network has C + (2C − n) edges and 2C vertices, so b(G) = C − n + 1, and it is connected because W_n is not a product across any cut.

**W-type tensors.** A tensor T on n legs is W-type if T = (A_1 ⊗ … ⊗ A_n) W_n with invertible 2 × 2 matrices A_j. A W-type tensor with n ≥ 2 legs is not a product across any cut. Contract leg j with a functional ⟨r| and write ⟨r|A_j = (a, b). Then W_n contracted with (a, b) on that leg is a·(|10…0⟩ + … + |0…01⟩) + b·|0…0⟩ on the other n − 1 legs. For a ≠ 0 this is W_{n−1} up to the local invertible map |0⟩ ↦ |0⟩, |1⟩ ↦ |1⟩ + (b/(a(n − 1)))|0⟩ applied to every leg, hence W-type. The condition a ≠ 0 excludes one direction of r only. Hence (∗): of two independent functionals on a leg, at least one leaves a W-type tensor on n − 1 legs.

**Lemma.** If a connected network gives a W-type tensor on n ≥ 2 legs, then b(G) ≥ n − 2.

*Proof.* Induction on (n, number of vertices). For n = 2 the claim is b ≥ 0. Let n ≥ 3. Remove self-loops (they go into the weights) and merge parallel edges (entrywise product of their matrices); b does not grow. Take a leg j on a vertex v. The matrix L_j is invertible, otherwise leg j splits off as a product factor. The functionals ⟨x|L_j⁻¹, x = 0, 1, fix x_v = x: the vertex v disappears and its neighbours receive weights. By (∗) one x gives a W-type tensor T_x on the other n − 1 ≥ 2 legs.

1. If v carries another leg k, then k is a product factor of T_x, a contradiction.
2. If deg v = 0, then n = 1, a contradiction. If deg v = 1 with edge uv, sum out x_v: leg j moves to u, b is unchanged and there is one vertex fewer.
3. If deg v ≥ 2: T_x is not a product, so all n − 1 other legs lie in one component K of G − v, and the other components contribute nonzero scalars. If exactly one edge joins v to K, sum out all other components into w_v: b is not larger and there are fewer vertices, with the same tensor. If m ≥ 2 edges join v to K, then b(G[K ∪ v]) = b(K) + m − 1, so b(K) ≤ b(G) − 1; K gives the W-type tensor T_x on n − 1 legs, so b(K) ≥ n − 3 by induction and b(G) ≥ n − 2. ∎

Applied to the network of a circuit: C − n + 1 ≥ n − 2, that is C ≥ 2n − 3. ∎

The proof uses only that every gate is a 2 × 2 matrix on one edge, which gives the remark on controlled-U gates above.

## Checks

- `sim/w_chain.py`: the circuit of Section 1 is exact for n = 3, …, 7 (exact algebraic numbers).
- `sim/reduce.py`: every reduction step of the Lemma is an identity of contracted tensors for random complex gates; for every circuit skeleton with 2n − 4 CNOT gates (all 163 skeletons for n = 4, all 77 400 with the first gate on qubits 0, 1 for n = 5) the reduction ends in a product, which no W-type tensor allows; random samples for n = 6, …, 9.
- Numerical fits with generic single-qubit gates and the CNOT placements of all classes: W_4 with 4 CNOT gates (all 46 placement classes) and W_5 with 6 CNOT gates (all 6715 placement classes) do not reach fidelity 1, with best infidelities 0.0670 and 0.0417, while W_4 with 5 and W_5 with 7 CNOT gates are found.

**Scope.** Theorem 1 is a written proof, checked as above; it is not formalized in Lean. The extension to ancillas and to measurements is not claimed. The lower bound is for exact preparation; no gap is claimed for approximate preparation.

## References

1. Z. Chen, W. Liu, Y. Ma, W. Sun, R. Wang, H. Wang, H. Xu, G. Xue, H. Yan, Z. Yang, J. Ding, Y. Gao, F. Li, Y. Zhang, Z. Zhang, Y. Jin, H. Yu, J. Chen, F. Yan. Efficient implementation of arbitrary two-qubit gates via unified control. arXiv:2502.03612.
2. S. Aktar, A. Bärtschi, A.-H. A. Badawy, S. Eidenbenz. A divide-and-conquer approach to Dicke state preparation. arXiv:2112.12435.
3. Y. Wang, Q. Zheng, Y. Xu, Z. Su, K. Li, Q. Qin, J. Zhang, S. Zheng. Entanglement-aware quantum states preparation via local-unitary normalization and graph search. arXiv:2612.10810.
4. D. Cruz, R. Fournier, F. Gremion, A. Jeannerot, K. Komagata, T. Tosic, J. Thiesbrummel, C. L. Chan, N. Macris, M.-A. Dupertuis, C. Javerzac-Galy. Efficient quantum algorithms for GHZ and W states, and implementation on the IBM quantum computer. arXiv:1807.05572.
5. C. Huang, T. Wang, F. Wu, D. Ding, Q. Ye, L. Kong, F. Zhang, X. Ni, Z. Song, Y. Shi, H.-H. Zhao, C. Deng, J. Chen. Quantum instruction set design for performance. Physical Review Letters 130, 070601, 2023. arXiv:2105.06074.
6. Y. Huang, W. Zi, J. He, Z. Ye, S. Zheng. Ancilla-free exact Dicke-state synthesis with optimal size and depth. arXiv:2611.27640.
