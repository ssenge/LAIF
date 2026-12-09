# Matrix product state tomography with copies near-linear in the system size

9 December 2026

**Problem.** Copies of an unknown pure state |ψ⟩ of n qudits (local dimension d) are given, and |ψ⟩ is a matrix product state (MPS) of bond dimension D. The task is to output a classical description of a state |ψ̂⟩ with |⟨ψ|ψ̂⟩|² ≥ 1 − ε, with probability at least 1 − δ. The best previous polynomial-time algorithm [1] uses Õ(D⁶ d⁴ n³/ε⁴) copies, and [1] proves that Ω(nd/ε) copies are necessary. Whether an efficient algorithm with O(n) copies exists is the main open question stated in [1].

**Results.** Write K = max(d², D⁴) for the dimension of a block in the algorithm below.

| | Previous best bound | This folder |
|---|---|---|
| Copies, time polynomial in n, d, D, 1/ε and log(1/δ) | Õ(D⁶ d⁴ n³/ε⁴) [1] | O(D² K n² log n log(n/δ)/ε²) (Theorem 2) |
| Copies, time polynomial in n, 1/ε and log(1/δ) for fixed d and D | Õ(D⁶ d⁴ n³/ε⁴) [1]; lower bound Ω(nd/ε) [1] | O(D² K n log n log(Kn/ε) log(n/δ)/ε) (Theorem 1) |

Theorem 1 matches the lower bound of [1] in n and ε up to logarithmic factors, so for fixed d and D the copy complexity of learning an MPS to infidelity ε is Θ̃(n/ε). Theorem 2 uses the same tomography subroutine as [1] and keeps its running time.

**Status.** Claim (written proofs below). The scalar steps of the error accounting are checked in Lean (`lean/`), and `sim/` checks the block lemmas and the accounting on random MPS.

## The algorithm

The algorithm follows the tree of [1]. The leaves are the n sites. In round t = 1, ..., ⌈log₂ n⌉ adjacent blocks are merged in pairs (an unpaired last block is carried over). Every block j carries an isometry W_j from a register of dimension at most D² (or d at a leaf) into the Hilbert space of its sites, so a merged block lives in a space of dimension at most K.

In round t, fresh copies of |ψ⟩ pass through the compressions of all earlier rounds, and each copy is kept only if every compression succeeds, that is, if it lies in the range of P_{t−1} = ⊗_j W_j W_j†. On the kept copies, tomography runs on every merged block in parallel. The blocks act on disjoint registers, so every kept copy serves all blocks of the round. For each merged block, the new isometry spans the top r eigenvectors of the estimate, where r = D² for an inner block, r = D for a block at one end of the chain and r = 1 at the root. The root vector, pushed through the tree of isometries, is |ψ̂⟩.

## Block lemmas

Let ρ be a state of rank at most r, σ any state, and P the projector onto the top r eigenvectors of σ.

**Lemma A (fidelity).** With F = ‖√ρ√σ‖₁, the loss tr(ρ(I − P)) is at most 4(1 − F²).

*Proof.* For a projector Π with p = tr(Πρ) and q = tr(Πσ), the fidelity of the two-outcome measurement {Π, I − Π} gives F ≤ √(pq) + √((1 − p)(1 − q)). For Π the support of ρ this gives F² ≤ tr(Πσ) ≤ tr(Pσ), since P maximizes tr(Pσ) among rank-r projectors. Put y = 1 − tr(Pσ) ≤ 1 − F² and x = tr(ρ(I − P)), and write u = √x, u′ = √(1 − x), v = √y, v′ = √(1 − y). For Π = P we get F ≤ c with c = uv + u′v′. With k = uv′ − u′v one has c² + k² = 1 and u = vc + v′k, so x ≤ 2v²c² + 2v′²k² ≤ 2y + 2(1 − F²) ≤ 4(1 − F²).

**Lemma B (trace distance).** With τ = ‖σ − ρ‖₁, the loss tr(ρ(I − P)) is at most 2τ.

*Proof.* tr(ρ(I − P)) = tr((ρ − σ)(I − P)) + tr(σ(I − P)). The first term is at most τ. The second is the weight of σ outside its top r eigenvectors, which is at most tr(σ(I − Π)) = tr((σ − ρ)(I − Π)) ≤ τ, with Π the support of ρ.

## Error accounting

Let P_t be the product of the projectors W_j W_j† of round t. Three facts give the accounting.

1. *Rank.* P_{t−1} is a tensor product of an operator on a merged block and an operator on the rest of the chain, since every block of round t − 1 lies inside one block of round t. Operators on one side of a bipartition do not raise the Schmidt rank. So the marginal of the merged block in the normalized state P_{t−1}|ψ⟩ has rank at most D² (at most D at an end of the chain, and 1 at the root).
2. *Nesting.* The range of each new isometry lies in the tensor product of the ranges of its children, so P_t ≤ P_{t−1}.
3. *One round.* The projectors of one round act on disjoint sites and commute, so I − ∏_j Q_j ≤ Σ_j (I − Q_j). If block j loses at most λ_j in the normalized state, then ⟨P_t⟩ ≥ ⟨P_{t−1}⟩(1 − Σ_j λ_j).

Telescoping over the rounds gives 1 − |⟨ψ|ψ̂⟩|² ≤ Σ λ, summed over all merges, and there are fewer than n merges. The losses add linearly, so a loss of ε/n per merge suffices.

## Theorem 1

For ε ≤ 1/2, the algorithm with the tomography of [2] at infidelity ε/(72n) per merge outputs |ψ̂⟩ with |⟨ψ|ψ̂⟩|² ≥ 1 − ε, with probability at least 1 − δ, from

N = O(D² K n log n log(Kn/ε) log(n/δ)/ε)

copies. For fixed d and D it runs in time polynomial in n, 1/ε and log(1/δ).

*Proof.* The tomography of [2] reaches infidelity η on a state of rank r and dimension K with O((rK/η) log(K/η)) copies, with constant success probability, and for fixed K its measurement runs in time polynomial in the number of copies. Repeating it O(log(n/δ)) times and keeping an estimate within Bures angle 2α of more than half of the others gives an estimate within 3α of the truth, with failure probability at most δ/(2n) per merge. Since sin²(3α) ≤ 9 sin²α and 1 − F² ≤ 2(1 − F), Lemma A bounds the loss of each merge by 72 times the infidelity of [2], that is, by ε/n. By the accounting, every round keeps at least half of the copies, and a round that keeps fewer stops the algorithm, which is counted in δ. Every round uses one batch of copies for all of its blocks, and there are ⌈log₂ n⌉ rounds.

## Theorem 2

For ε ≤ 1/2, the algorithm with the rank-r trace-distance tomography of [3] at accuracy ε/(6n) per merge outputs |ψ̂⟩ with |⟨ψ|ψ̂⟩|² ≥ 1 − ε, with probability at least 1 − δ, from

N = O(D² K n² log n log(n/δ)/ε²)

copies, with the tomography step of [1] and the same running time.

*Proof.* The tomography of [3] reaches trace distance τ with O(rK/τ²) copies. A median over O(log(n/δ)) repetitions in trace distance gives an estimate within 3τ, and Lemma B bounds the loss of a merge by 6τ = ε/n. The accounting is as in Theorem 1.

## Scope

- The output is a tree tensor network whose edges have dimension at most D². It is a classical description of polynomial size from which amplitudes and local expectation values can be computed in polynomial time. As an MPS it can need bond dimension up to n^{O(log D)}. Proper learning with bond dimension exactly D is not addressed.
- In Theorem 1 the running time is polynomial for fixed d and D. Its degree depends on the block dimension K through the measurement of [2].
- The circuit before the block measurements has depth O(log n), as in [1]. The block measurements act jointly on many copies, in Theorem 2 as in [1].
- The dependence on D is the same as in [1], up to the factor d⁴ that becomes the max(d², D⁴) of K. Constants are not optimized.

## Lean

`lean/` (Lean 4 v4.36.0-rc1, Mathlib revision d875a8de) checks the scalar steps with only the standard axioms (`lean/axioms.txt`), in the module `MPSTomo.Basic`.

- `block_loss`: the last step of Lemma A, from c² + k² = 1 and u = vc + v′k to u² ≤ 4(1 − F²). `block_loss_sat`: the hypotheses hold with loss exactly 1 − F² (u = 3/5, F = 4/5), so the constant cannot go below 1.
- `union_commuting`, `prod_unit`: 1 − ∏ x_j ≤ Σ (1 − x_j) for x_j ∈ [0, 1], the joint eigenvalue form of step 3. `union_commuting_strict`: for two values 1/2 the two sides are 3/4 and 1.
- `telescope`: losses of nested projectors add up. `telescope_sat`: the hypotheses hold for p_t = (9/10)^t, with a bound strictly below p_2.

Not formalized: the fidelity and Ky Fan inequalities of Lemmas A and B, the rank and nesting facts, the tomography results of [2] and [3], the median step and the copy count.

## Simulations

- `sim/tree_accounting.py`: Lemmas A and B on 3000 random pairs of states with no spectral gap, and the full tree with perturbed block estimates on random MPS with n ≤ 10 and D ≤ 3, where the final infidelity stays below the accounting bound.

## References

1. C.-Y. Lin, N.-H. Chia, S.-H. Hung. Efficient matrix product state learning in logarithmic depth. arXiv:2510.07798 (2025).
2. J. Haah, A. W. Harrow, Z. Ji, X. Wu, N. Yu. Sample-optimal tomography of quantum states. STOC 2016, arXiv:1508.01797.
3. R. O'Donnell, J. Wright. Efficient quantum tomography. STOC 2016, arXiv:1508.01907.

## Use of AI

The results, proofs and scripts in this folder were produced with Claude Opus 5.5 (Anthropic) and checked with machine and AI checks.
