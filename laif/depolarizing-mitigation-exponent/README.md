# One-copy error mitigation of local depolarizing noise: the optimal exponent

9 Dec 2026

An unbiased error-mitigation protocol estimates tr(Aψ) for an ideal state ψ from noisy copies, and its cost is governed by the spread of its estimator: by Hoeffding's inequality (spread/δ)² log(2/η) samples suffice for accuracy δ with probability 1 − η, and the spread is the measure of cost used in [1]. For one layer of local depolarizing noise on n qubits, probabilistic error cancellation has spread γⁿ with γ = (1 + ε/2)/(1 − ε) [1, 3, 4]. In [1, Theorem 1] the spread is bounded below by a maximum over pairs of states, and for local depolarizing noise [1, Theorem 3] makes it explicit as (1 − ε)⁻¹/√(2n ln 2) for one layer. Here that maximum is shown to be the exact optimum of one-copy protocols, and it is evaluated: it grows as γⁿ when ε < 0.2888, so probabilistic error cancellation has the optimal exponent even against protocols whose measurement is tailored to the observable.

## Setting

The device outputs D^{⊗n}(ψ) with D(ρ) = (1 − ε)ρ + εI/2 on each qubit, for an arbitrary n-qubit state ψ. A one-copy protocol (a (1, 1)-protocol in the framework of [1]) receives an observable A with −I/2 ≤ A ≤ I/2, measures one copy of D^{⊗n}(ψ) with a POVM {M_i} that may depend on A, and outputs a value e_A(i). It is unbiased if Σ_i e_A(i) tr(M_i D^{⊗n}(ψ)) = tr(Aψ) for every ψ. Its maximum spread is

Δe_max = max over A of (max_i e_A(i) − min_i e_A(i)).

Probabilistic error cancellation fits this class: its Pauli corrections act after the noise and before the measurement. Write q = 1 − ε, γ = (1 + ε/2)/q, and

S_n = max over orthogonal pure states ψ, φ of ‖(D⁻¹)^{⊗n}(ψ − φ)‖₁ / 2.

## Results

| Quantity | Previous best bound | This folder |
|---|---|---|
| Optimal maximum spread of an unbiased one-copy protocol, n qubits, one layer of local depolarizing noise | at least the maximum over pairs of states of [1, Theorem 1], explicitly (1 − ε)⁻¹/√(2n ln 2) [1, Theorem 3]; at most γⁿ by probabilistic error cancellation [1, 3, 4] | exactly S_n, the maximum of [1, Theorem 1], which is attained (Proposition 1); **Θ(γⁿ) for ε < ε\* = 0.28883**, so lim S_n^{1/n} = γ (Theorem 2); S_n ≥ q⁻ⁿ for every n and S_3 ≥ (3 − q²)/(2q³) |

**Proposition 1.** Every unbiased one-copy protocol has Δe_max ≥ S_n, and measuring (D⁻¹)^{⊗n}(A) in its eigenbasis attains Δe_max = S_n. The value S_n equals the maximum of D_tr(ρ, σ)/D_tr(D^{⊗n}(ρ), D^{⊗n}(σ)) over states, so the lower bound is [1, Theorem 1] for one copy and zero bias, and Proposition 1 shows that it is attained.

*Proof.* Put O_A = Σ_i e_A(i) M_i. Unbiasedness for every ψ means tr(O_A D^{⊗n}(ψ)) = tr(Aψ), and since D is self-adjoint and invertible, O_A = (D⁻¹)^{⊗n}(A). From Σ_i M_i = I and M_i ≥ 0, (min_i e_A(i)) I ≤ O_A ≤ (max_i e_A(i)) I, so the spread of e_A is at least the eigenvalue spread of O_A, with equality for the eigenbasis measurement. The eigenvalue spread of O_A is the maximum of tr(O_A(ρ − σ)) = tr(A (D⁻¹)^{⊗n}(ρ − σ)) over states ρ, σ, and the maximum over −I/2 ≤ A ≤ I/2 of this is ‖(D⁻¹)^{⊗n}(ρ − σ)‖₁/2. The function is convex in ρ − σ, so it is maximal at orthogonal pure states. Finally, every traceless Hermitian X is a multiple of D^{⊗n}(ρ − σ) for some states ρ, σ, so S_n = sup over traceless X of ‖(D⁻¹)^{⊗n}X‖₁/‖X‖₁, which is the maximum in [1, Theorem 1]. ∎

For n = 1 this gives 1/(1 − ε), attained by measuring (A − (ε/2) tr(A) I)/(1 − ε), a rescaled and shifted A; for a single d-dimensional depolarizing channel the same measurement with ε/d in place of ε/2 attains the value 1/(1 − ε) of [1, Eq. (13)]. The pair (GHZ⁺, GHZ⁻) gives S_n ≥ (1 − ε)⁻ⁿ for every n, since their difference has only Pauli components of weight n.

**Theorem 2.** Let p = 3ε/(2(2 + ε)), and for a stabilizer state ρ on m qubits let P(ρ) be the probability that a random Pauli error E, with independent factors equal to I with probability 1 − p and to X, Y, Z with probability p/3 each, is the most likely Pauli with its syndrome. Then for every n,

γ^{n−1} (2P(ρ) − 1)/q ≤ S_n ≤ γⁿ

for every stabilizer state ρ on n − 1 qubits. If h(p) + p log₂3 < 1, that is ε < ε\* = 0.28883..., there are stabilizer states with P(ρ) → 1, so S_n = Θ(γⁿ) and lim S_n^{1/n} = (1 + ε/2)/(1 − ε).

*Proof.* Upper bound: (D⁻¹)^{⊗n} = Σ_E c_E E(·)E† over Pauli strings E, with c_I = (1 + 3/q)/4 and c_X = c_Y = c_Z = (1 − 1/q)/4 on each qubit, and Σ_E |c_E| = γⁿ; each term maps a difference of two states to an operator of trace norm at most 2. Lower bound: take ψ = ρ ⊗ |0⟩⟨0| and φ = ρ ⊗ |1⟩⟨1|. Then (D⁻¹)^{⊗n}(ψ − φ) = (D⁻¹)^{⊗(n−1)}(ρ) ⊗ Z/q, so S_n ≥ ‖(D⁻¹)^{⊗(n−1)}(ρ)‖₁/q. For a stabilizer state ρ, EρE† depends only on the syndrome s of E, and these states are orthogonal for different s, so the eigenvalues of (D⁻¹)^{⊗m}(ρ) are λ_s = Σ_{E with syndrome s} c_E = γ^m Σ_{E with syndrome s} Pr(E)(−1)^{|E|}, where |E| is the weight. Keeping the most likely element E\*_s of each syndrome class with its sign and bounding the rest by their probability, |λ_s| ≥ γ^m (2 Pr(E\*_s) − Pr(s)), and summing over s gives ‖(D⁻¹)^{⊗m}(ρ)‖₁ ≥ γ^m (2P(ρ) − 1). For a uniformly random stabilizer state, a fixed non-identity Pauli lies in the stabilizer group with probability (2^m − 1)/(4^m − 1) < 2^{−m}, and E is misidentified only if some F ≠ E with Pr(F) ≥ Pr(E) has the same syndrome, that is EF lies in the group. For E in the typical set, Pr(E) ≥ 2^{−m(H + δ)} with H = h(p) + p log₂3, there are at most 2^{m(H + δ)} such F, so the average failure probability is at most 2^{−m(1 − H − δ)} plus the probability of the atypical set, which tends to 0 when H < 1 [5]. ∎

**Numerical observations.** Local search over orthogonal pure pairs (`sim/spread2.py`) gives S_1 = 1/q, S_2 = 1/q², S_3 = (3 − q²)/(2q³), where the value for n = 3 is attained by a Bell pair on two qubits with the third qubit flipped (checked in `sim/checks.py`), and values that agree with (7 − 3q²)/(4q⁴) and (9 − 5q²)/(4q⁵) for n = 4, 5 at ε = 0.01, 0.1, 0.3. Among states, the largest per-qubit rate ‖(D⁻¹)^{⊗m}(ρ)‖₁^{1/m} found is attained by a Bell pair for m = 2, a GHZ state for m = 3 and a state with stabilizer weight enumerator 1 + 45z⁴ + 18z⁶ for m = 6 (`sim/ralt.py`); random stabilizer states (`sim/randstab.py`) reach 1.02491 q⁻¹ at ε = 0.05 and 1.04906 q⁻¹ at ε = 0.1 for m = 16, against γq = 1.025 and 1.05.

## Scope

- Proposition 1 and Theorem 2 have written proofs and are not formalized in Lean; `sim/checks.py` checks the Pauli decomposition, unbiasedness, the value of S_3 from the Bell construction, the threshold, and, with `sim/coset.py`, the eigenvalue identity and the inequality ‖(D⁻¹)^{⊗m}(ρ)‖₁ ≥ γ^m(2P(ρ) − 1) on random stabilizer states by enumeration of all Pauli strings.
- The class is one copy and one experiment per round ((1, 1)-protocols of [1]), with one layer of local depolarizing noise directly before the measurement and the worst case over states and observables. Protocols that use several copies jointly or several noise levels, noise between gates, and a fixed observable are not covered. The cost measure is the estimator spread; bounds on the variance are in [2].
- For ε ≥ ε\* the exponent is not determined; for ε = 0.3 random stabilizer states with m = 16 reach a per-qubit rate of 1.1246 q⁻¹, against γq = 1.15.

## Files

- `sim/checks.py`: the assertions listed in Scope.
- `sim/coset.py`: the syndrome-class identity and the bound 2P(ρ) − 1, by enumeration.
- `sim/randstab.py`: per-qubit rates of random stabilizer states via a Walsh-Hadamard transform over the stabilizer group.
- `sim/stab.py`: the same rates for GHZ, cluster and code states.
- `sim/spread2.py`, `sim/ralt.py`: local search for S_n and for ‖(D⁻¹)^{⊗m}‖₁→₁.

## References

1. R. Takagi, S. Endo, S. Minagawa, M. Gu. Fundamental limits of quantum error mitigation. npj Quantum Information 8, 114 (2022), arXiv:2109.04457.
2. K. Tsubouchi, T. Sagawa, N. Yoshioka. Universal cost bound of quantum error mitigation based on quantum estimation theory. arXiv:2208.09385.
3. K. Temme, S. Bravyi, J. M. Gambetta. Error mitigation for short-depth quantum circuits. arXiv:1612.02058.
4. S. Endo, S. C. Benjamin, Y. Li. Practical quantum error mitigation for near-future applications. arXiv:1712.09271.
5. C. H. Bennett, D. P. DiVincenzo, J. A. Smolin, W. K. Wootters. Mixed state entanglement and quantum error correction. arXiv:quant-ph/9604024.

## Use of AI

The programs, the proofs and this text were developed with Claude Opus 5.5.
