# One-copy error mitigation of local depolarizing noise: the optimal exponent

9 Dec 2026

An unbiased error-mitigation protocol estimates tr(Aψ) for an ideal state ψ from noisy copies, and its cost is governed by the spread of its estimator: by Hoeffding's inequality (spread/δ)² log(2/η) samples suffice for accuracy δ with probability 1 − η, and the spread is the measure of cost used in [1]. For one layer of local depolarizing noise on n qubits, probabilistic error cancellation has spread γⁿ with γ = (1 + ε/2)/(1 − ε) [1, 3, 4]. In [1, Theorem 1] the spread is bounded below by a maximum over pairs of states, and for local depolarizing noise [1, Theorem 3] makes it explicit as (1 − ε)⁻¹/√(2n ln 2) for one layer. Here that maximum is shown to be the exact optimum of one-copy protocols, and it is evaluated: it grows as γⁿ when ε < 0.2888, so probabilistic error cancellation has the optimal exponent even against protocols whose measurement is tailored to the observable. For circuits of L layers, [1, Theorem 3] gives (1 − ε)^{−L}/√(2n ln 2), and [1] remarks that growth exponential in the number of gates nL can be expected in many practical cases; for layers drawn from a unitary 2-design, the sample count of every unbiased estimator grows on average exponentially in n and L [2, Theorem 2], of order (1 + 2ε)^{nL} up to the constant in [2, Eq. (8)]. Here the worst case over circuits of L layers is shown to grow as γ^{nL}, for fixed L as n → ∞, whenever L (h(p) + p log₂3) < 1, for instance for every depth L ≤ 13 at ε = 0.01.

## Setting

The device outputs D^{⊗n}(ψ) with D(ρ) = (1 − ε)ρ + εI/2 on each qubit, for an arbitrary n-qubit state ψ. A one-copy protocol (a (1, 1)-protocol in the framework of [1]) receives an observable A with −I/2 ≤ A ≤ I/2, measures one copy of D^{⊗n}(ψ) with a POVM {M_i} that may depend on A, and outputs a value e_A(i). It is unbiased if Σ_i e_A(i) tr(M_i D^{⊗n}(ψ)) = tr(Aψ) for every ψ. Its maximum spread is

Δe_max = max over A of (max_i e_A(i) − min_i e_A(i)).

Probabilistic error cancellation fits this class: its Pauli corrections act after the noise and before the measurement. Write q = 1 − ε, γ = (1 + ε/2)/q, and

S_n = max over orthogonal pure states ψ, φ of ‖(D⁻¹)^{⊗n}(ψ − φ)‖₁ / 2.

**Layered circuits.** For unitary layers U_1, …, U_L on n qubits, each followed by D^{⊗n}, the device outputs 𝒩(ψ) = D^{⊗n}(U_L ⋯ D^{⊗n}(U_1 ψ U_1†) ⋯ U_L†) for an arbitrary input state ψ, and the target is tr(A UψU†) with U = U_L ⋯ U_1. Unbiasedness and the maximum spread are defined as above; L = 1 and U_1 = I is the setting above. Write S(U_1, …, U_L) for the optimal maximum spread.

## Results

| Quantity | Previous best bound | This folder |
|---|---|---|
| Optimal maximum spread of an unbiased one-copy protocol, n qubits, one layer of local depolarizing noise | at least the maximum over pairs of states of [1, Theorem 1], explicitly (1 − ε)⁻¹/√(2n ln 2) [1, Theorem 3]; at most γⁿ by probabilistic error cancellation [1, 3, 4] | exactly S_n, the maximum of [1, Theorem 1], which is attained (Proposition 1); **Θ(γⁿ) for ε < ε\* = 0.28883**, so lim S_n^{1/n} = γ (Theorem 2); S_n ≥ q⁻ⁿ for every n and S_3 ≥ (3 − q²)/(2q³) |
| Optimal maximum spread of an unbiased one-copy protocol, worst case over n-qubit circuits of L unitary layers, each followed by local depolarizing noise | at least (1 − ε)^{−L}/√(2n ln 2) [1, Theorem 3]; for layers from a unitary 2-design, on average a sample count of order (1 + 2ε)^{nL}, so a spread of order (1 + 2ε)^{nL/2}, implied by [2, Eq. (8)]; at most γ^{nL} by probabilistic error cancellation [3, 4] | **Θ(γ^{nL}) for fixed L with L (h(p) + p log₂3) < 1**, for example every L ≤ 13 at ε = 0.01 and every L ≤ 99 at ε = 0.001 (Theorem 3); at most 2^{(n−1)/2} q^{−nL} for every L, so the optimal rate is below γ for L ≥ 70 at ε = 0.01 and tends to q⁻¹ (Proposition 4) |

**Proposition 1.** Every unbiased one-copy protocol has Δe_max ≥ S_n, and measuring (D⁻¹)^{⊗n}(A) in its eigenbasis attains Δe_max = S_n. The value S_n equals the maximum of D_tr(ρ, σ)/D_tr(D^{⊗n}(ρ), D^{⊗n}(σ)) over states, so the lower bound is [1, Theorem 1] for one copy and zero bias, and Proposition 1 shows that it is attained.

*Proof.* Put O_A = Σ_i e_A(i) M_i. Unbiasedness for every ψ means tr(O_A D^{⊗n}(ψ)) = tr(Aψ), and since D is self-adjoint and invertible, O_A = (D⁻¹)^{⊗n}(A). From Σ_i M_i = I and M_i ≥ 0, (min_i e_A(i)) I ≤ O_A ≤ (max_i e_A(i)) I, so the spread of e_A is at least the eigenvalue spread of O_A, with equality for the eigenbasis measurement. The eigenvalue spread of O_A is the maximum of tr(O_A(ρ − σ)) = tr(A (D⁻¹)^{⊗n}(ρ − σ)) over states ρ, σ, and the maximum over −I/2 ≤ A ≤ I/2 of this is ‖(D⁻¹)^{⊗n}(ρ − σ)‖₁/2. The function is convex in ρ − σ, so it is maximal at orthogonal pure states. Finally, every traceless Hermitian X is a multiple of D^{⊗n}(ρ − σ) for some states ρ, σ, so S_n = sup over traceless X of ‖(D⁻¹)^{⊗n}X‖₁/‖X‖₁, which is the maximum in [1, Theorem 1]. ∎

For n = 1 this gives 1/(1 − ε), attained by measuring (A − (ε/2) tr(A) I)/(1 − ε), a rescaled and shifted A; for a single d-dimensional depolarizing channel the same measurement with ε/d in place of ε/2 attains the value 1/(1 − ε) of [1, Eq. (13)]. The pair (GHZ⁺, GHZ⁻) gives S_n ≥ (1 − ε)⁻ⁿ for every n, since their difference has only Pauli components of weight n.

**Theorem 2.** Let p = 3ε/(2(2 + ε)), and for a stabilizer state ρ on m qubits let P(ρ) be the probability that a random Pauli error E, with independent factors equal to I with probability 1 − p and to X, Y, Z with probability p/3 each, is the most likely Pauli with its syndrome. Then for every n,

γ^{n−1} (2P(ρ) − 1)/q ≤ S_n ≤ γⁿ

for every stabilizer state ρ on n − 1 qubits. If h(p) + p log₂3 < 1, that is ε < ε\* = 0.28883..., there are stabilizer states with P(ρ) → 1, so S_n = Θ(γⁿ) and lim S_n^{1/n} = (1 + ε/2)/(1 − ε).

*Proof.* Upper bound: (D⁻¹)^{⊗n} = Σ_E c_E E(·)E† over Pauli strings E, with c_I = (1 + 3/q)/4 and c_X = c_Y = c_Z = (1 − 1/q)/4 on each qubit, and Σ_E |c_E| = γⁿ; each term maps a difference of two states to an operator of trace norm at most 2. Lower bound: take ψ = ρ ⊗ |0⟩⟨0| and φ = ρ ⊗ |1⟩⟨1|. Then (D⁻¹)^{⊗n}(ψ − φ) = (D⁻¹)^{⊗(n−1)}(ρ) ⊗ Z/q, so S_n ≥ ‖(D⁻¹)^{⊗(n−1)}(ρ)‖₁/q. For a stabilizer state ρ, EρE† depends only on the syndrome s of E, and these states are orthogonal for different s, so the eigenvalues of (D⁻¹)^{⊗m}(ρ) are λ_s = Σ_{E with syndrome s} c_E = γ^m Σ_{E with syndrome s} Pr(E)(−1)^{|E|}, where |E| is the weight. Keeping the most likely element E\*_s of each syndrome class with its sign and bounding the rest by their probability, |λ_s| ≥ γ^m (2 Pr(E\*_s) − Pr(s)), and summing over s gives ‖(D⁻¹)^{⊗m}(ρ)‖₁ ≥ γ^m (2P(ρ) − 1). For a uniformly random stabilizer state, a fixed non-identity Pauli lies in the stabilizer group with probability (2^m − 1)/(4^m − 1) < 2^{−m}, and E is misidentified only if some F ≠ E with Pr(F) ≥ Pr(E) has the same syndrome, that is EF lies in the group. For E in the typical set, Pr(E) ≥ 2^{−m(H + δ)} with H = h(p) + p log₂3, there are at most 2^{m(H + δ)} such F, so the average failure probability is at most 2^{−m(1 − H − δ)} plus the probability of the atypical set, which tends to 0 when H < 1 [5]. ∎

The proof of Proposition 1 uses only that the noisy map is invertible, so for layered circuits S(U_1, …, U_L) = max over orthogonal pure ψ, φ of ‖𝒩⁻¹(ψ − φ)‖₁/2, attained by measuring (𝒩⁻¹)†(U†AU) in its eigenbasis.

**Theorem 3.** Let H = h(p) + p log₂3 with p as in Theorem 2. Every circuit of L layers on n qubits has S(U_1, …, U_L) ≤ γ^{nL}. If L H < 1, there are Clifford layers with S(U_1, …, U_L) ≥ γ^{(n−1)L}(1 − o(1))/q^L as n → ∞. Hence for fixed L the maximum of S over circuits of L layers is Θ(γ^{nL}), and its (nL)-th root tends to γ.

*Proof.* Upper bound: 𝒩⁻¹ is the composition of the unitary channels of U_l⁻¹ and L copies of (D⁻¹)^{⊗n}; expanding each copy as in Theorem 2 writes 𝒩⁻¹ as a combination of unitary channels with coefficient sum γ^{nL}. Lower bound: let the layers act on the first m = n − 1 qubits and take ψ − φ = ρ ⊗ Z for a stabilizer state ρ. Then ‖𝒩⁻¹(ρ ⊗ Z)‖₁ = ‖M(ρ)‖₁ · 2/q^L with M = 𝒦 ∘ 𝒲_1 ∘ 𝒦 ∘ ⋯ ∘ 𝒲_{L−1} ∘ 𝒦, where 𝒦 = (D⁻¹)^{⊗m} and 𝒲_l is conjugation by the Clifford W_l = U_{l+1}†. Expanding every 𝒦 gives a sum over histories h = (E_1, …, E_L) of Pauli strings with coefficient c_{E_1} ⋯ c_{E_L} = γ^{mL} Pr(h)(−1)^{|h|}, where Pr(h) is the product of the per-qubit probabilities of Theorem 2 and |h| the total weight. Moving the Cliffords to the right, the term of h is F_h ρ_W F_h† with ρ_W = WρW†, W = W_1 ⋯ W_{L−1}, and the Pauli string F_h = E_1 · V_1(E_2) · V_2(E_3) ⋯ V_{L−1}(E_L), where V_j(E) = (W_1 ⋯ W_j) E (W_1 ⋯ W_j)†. As in Theorem 2, the eigenvalue of M(ρ) on the syndrome s of the stabilizer state ρ_W is γ^{mL} times the signed probability of the histories h with F_h of syndrome s, so ‖M(ρ)‖₁ ≥ γ^{mL}(2P − 1), where P is the probability that a random history is the most likely one in its syndrome class, with one fixed representative per class in case of ties. Now take W_1, …, W_{L−1} uniformly random Cliffords and ρ a uniformly random stabilizer state, all independent; then ρ_W is uniformly random and independent of the W_l. For histories h ≠ h', let k be the first layer with E_k ≠ E'_k. Up to a phase, F_h F_{h'}† = V_{k−1}(E_k E'_k · W_k(R)), where R is a Pauli string fixed by W_{k+1}, …, W_{L−1} and the later errors (R = I if k = L). If R = I this is a non-identity Pauli string determined by the W_l, hence independent of ρ_W; otherwise W_k(R) is uniform over the 4^m − 1 non-identity strings, so the product is uniform over the 4^m − 1 strings other than V_{k−1}(E_k E'_k), a set that may contain I. In both cases the probability that it lies in the stabilizer group of ρ_W, that is that h and h' have the same syndrome, is at most 2^m/(4^m − 1) ≤ (4/3) 2^{−m}. Histories with Pr(h) ≥ 2^{−mL(H + δ)} carry probability 1 − o(1), and each has at most 2^{mL(H + δ)} competitors h' with Pr(h') ≥ Pr(h), so the expected failure probability 1 − P is at most o(1) + (4/3) 2^{−m(1 − L(H + δ))}, which tends to 0 for δ < 1/L − H. ∎

**Proposition 4.** Every circuit of L layers on n qubits has S(U_1, …, U_L) ≤ 2^{(n−1)/2} q^{−nL}, and identity layers give S ≥ q^{−nL}. Hence the per-qubit-layer rate lim_n (max S)^{1/(nL)} lies between q⁻¹ and 2^{1/(2L)} q⁻¹ for every L, tends to q⁻¹ as L → ∞, and is below γ once 2^{1/(2L)} < 1 + ε/2, that is for L > ln 2/(2 ln(1 + ε/2)): beyond this depth the eigenbasis measurement of Proposition 1 has an exponentially smaller spread than probabilistic error cancellation.

*Proof.* In the Pauli basis (D⁻¹)^{⊗n} multiplies the component of a Pauli string of weight w by q^{−w} ≤ q^{−n}, and conjugation by a unitary preserves the Hilbert-Schmidt norm, so ‖𝒩⁻¹X‖₂ ≤ q^{−nL}‖X‖₂. With ‖Y‖₁ ≤ 2^{n/2}‖Y‖₂ and ‖ψ − φ‖₂ = √2 for orthogonal pure states this gives the upper bound. For the lower bound, (GHZ⁺ − GHZ⁻) has only Pauli components of weight n, so with identity layers 𝒩⁻¹ multiplies it by q^{−nL}. ∎

**Corollary 5.** Split the L layers into consecutive blocks of k_1, …, k_B layers, with identity layers inside a block and Clifford layers between blocks, and put ε_k = 1 − q^k. If Σ_b H(ε_{k_b}) < 1, where H(ε) = h(p) + p log₂3 with p = 3ε/(2(2 + ε)), then the maximum of S over circuits of L layers is at least Π_b γ(ε_{k_b})^{n−1}(1 − o(1))/q^L, with γ(ε) = (1 + ε/2)/(1 − ε).

*Proof.* A block of k noise layers with identity layers in between is one layer of local depolarizing noise of rate ε_k, so the block circuit is a circuit of B layers with layer-dependent noise. The proof of Theorem 3 goes through with layer-dependent error distributions: the coefficient sum of layer b is γ(ε_{k_b})^m, and the typical set of histories has probability 1 − o(1) and size at most 2^{m(Σ_b H(ε_{k_b}) + δ)}. ∎

Maximizing over partitions (`sim/window.py`) gives, at ε = 0.01, per-qubit-layer rates 1.004979 q⁻¹, 1.004727 q⁻¹, 1.004143 q⁻¹ and 1.004009 q⁻¹ at L = 14, 20, 30 and 33, against γq = 1.005 and the lower bound q⁻¹ of Proposition 4. At ε = 0.01 probabilistic error cancellation has the optimal exponent for every L ≤ 13 (Theorem 3) and not for L ≥ 70 (Proposition 4); at ε = 0.001 the two depths are 99 and 694. The depth bound 1/H is 13.28 at ε = 0.01, 37.6 at ε = 0.003 and 99.5 at ε = 0.001; it grows like 1/(p log₂(1/p)) as ε → 0.

**Proposition 6 (amplitude damping).** For one layer of amplitude damping A_g on each qubit (Kraus operators diag(1, √(1 − g)) and √g |0⟩⟨1|, 0 < g < 1), the optimal maximum spread of an unbiased one-copy protocol satisfies

((1 + g)/(1 − g))^{n−1}/(1 − g) ≤ S_n ≤ ((1 + g)/(1 − g))ⁿ

for every n, so it is Θ(((1 + g)/(1 − g))ⁿ) at every damping rate, and probabilistic error cancellation with the decomposition below has the optimal exponent.

*Proof.* Proposition 1 holds for every invertible noise map. Upper bound: A_g⁻¹ = (1/(1 − g)) 𝒫 − (g/(1 − g)) ℛ, where 𝒫 is the phase-damping channel that multiplies the off-diagonal entries by √(1 − g) and ℛ(ρ) = tr(ρ)|0⟩⟨0| is the reset channel; both sides fix the diagonal map z ↦ (z − g)/(1 − g) of the Bloch component and scale the transverse components by 1/√(1 − g). The coefficient sum is (1 + g)/(1 − g) per qubit. Lower bound: A_g⁻¹(|1⟩⟨1|) = (1/(1 − g))|1⟩⟨1| − (g/(1 − g))|0⟩⟨0| has trace norm (1 + g)/(1 − g), and A_g⁻¹(Z) = Z/(1 − g); the pair ψ = |1…1⟩|0⟩, φ = |1…1⟩|1⟩ gives the stated value. ∎

Unlike local depolarizing noise, here a product state attains the exponent.

**Numerical observations.** Local search over orthogonal pure pairs (`sim/spread2.py`) gives S_1 = 1/q, S_2 = 1/q², S_3 = (3 − q²)/(2q³), where the value for n = 3 is attained by a Bell pair on two qubits with the third qubit flipped (checked in `sim/checks.py`), and values that agree with (7 − 3q²)/(4q⁴) and (9 − 5q²)/(4q⁵) for n = 4, 5 at ε = 0.01, 0.1, 0.3. Among states, the largest per-qubit rate ‖(D⁻¹)^{⊗m}(ρ)‖₁^{1/m} found is attained by a Bell pair for m = 2, a GHZ state for m = 3 and a state with stabilizer weight enumerator 1 + 45z⁴ + 18z⁶ for m = 6 (`sim/ralt.py`); random stabilizer states (`sim/randstab.py`) reach 1.02491 q⁻¹ at ε = 0.05 and 1.04906 q⁻¹ at ε = 0.1 for m = 16, against γq = 1.025 and 1.05. For L layers (`sim/layered.py`, random Clifford layers and random stabilizer inputs), the per-qubit-layer rate ‖M(ρ)‖₁^{1/(mL)} for m = 16 is 1.00990 q⁻¹ at ε = 0.02, L = 2 and 1.02330 q⁻¹ at ε = 0.05, L = 2, against γq = 1.01 and 1.025, and it increases with m in both cases.

## Scope

- Proposition 1, Theorems 2 and 3, Proposition 4, Corollary 5 and Proposition 6 have written proofs, with their coefficient and counting steps checked in Lean (next item); `sim/checks.py` checks the Pauli decomposition, unbiasedness, the value of S_3 from the Bell construction, the threshold, and, with `sim/coset.py`, the eigenvalue identity and the inequality ‖(D⁻¹)^{⊗m}(ρ)‖₁ ≥ γ^m(2P(ρ) − 1) on random stabilizer states by enumeration of all Pauli strings; `sim/layered.py` checks the eigenvalue formula for two layers against a dense computation, and `sim/deep.py` checks both bounds of Proposition 4 for three qubits and up to four random layers.
- Lean (`lean/`, library `MitigationExponent`, standard axioms only, see `lean/axioms.txt`) checks the coefficient and counting steps: the action of the decomposition of D⁻¹ on the Pauli basis and (1/q)^{w(σ)} on n-qubit strings (`string_action`), the coefficient sum γⁿ (`string_abs_sum`), p = 3|c_X|/γ (`perr_eq`), the factor bound of Proposition 4 with equality at full weight (`hs_factor_le`, `ghz_factor`), the class inequality behind 2P − 1 (`class_bound`, `syndrome_bound`), the counting and union bound of the random-coding step (`card_heavy_le`, `union_bound`), and the collision bounds 2^m/(4^m − 1) ≤ (4/3)2^{−m} and the average over a Clifford orbit (`collision_le`, `avg_member_le`), and for Proposition 6 the Bloch-coordinate form of the decomposition of A_g⁻¹ (`ad_decomp_z`, `ad_decomp_x`), the value (1 + g)/(1 − g) (`ad_excited_norm`) and the ratio of the two bounds (`ad_bounds_ratio`), with `ad_norm_gt` showing that this value exceeds the Pauli scale 1/(1 − g) for every 0 < g < 1, the single-qubit coefficients c_I = (1 + 3/q)/4 and c_X = (1 − 1/q)/4 of the decomposition with q = 1 − ε: c_I + 3c_X = 1 (`coeff_identity`), c_I − c_X = 1/q (`coeff_pauli`), c_I > 0 (`cI_pos`), c_X ≤ 0 for 0 < q ≤ 1 (`cX_nonpos`), the action on the Pauli basis, with value 1 on the identity and 1/q on X, Y, Z (`coeff_action`), and the sums |c_I| + 3|c_X| = γ and Σ_a |c_a| = γ (`abs_coeff_sum`, `abs_coeff_four`), with `hyp_satisfiable` exhibiting ε = 1/10 as an instance of their hypotheses; `cX_neg` shows that c_X < 0 for every 0 < ε < 1, so the signs in the class sums are not vacuous. Not formalized: Proposition 1 and the operator-level steps (unbiasedness, trace norms, stabilizer states, Clifford averages, typicality).
- The class is one copy and one experiment per round ((1, 1)-protocols of [1]), with local depolarizing noise after each of L unitary layers (one layer directly before the measurement in Theorem 2), and the worst case over input states, circuits and observables. Protocols that use several copies jointly or several noise levels, and a fixed circuit or a fixed observable are not covered. The cost measure is the estimator spread; bounds on the variance are in [2].
- For L layers with 1/H ≤ L ≤ ln 2/(2 ln(1 + ε/2)) it is not determined whether the rate is γ. For ε ≥ ε\* and one layer it is not determined either; for ε = 0.3 random stabilizer states with m = 16 reach a per-qubit rate of 1.1246 q⁻¹, against γq = 1.15.

## Files

- `lean/`: the Lean library `MitigationExponent`.

- `sim/checks.py`: the assertions listed in Scope.
- `sim/coset.py`: the syndrome-class identity and the bound 2P(ρ) − 1, by enumeration.
- `sim/randstab.py`: per-qubit rates of random stabilizer states via a Walsh-Hadamard transform over the stabilizer group.
- `sim/stab.py`: the same rates for GHZ, cluster and code states.
- `sim/layered.py`: per-qubit-layer rates for L layers with random Clifford layers, and a dense check of the eigenvalue formula (`python layered.py 0`).
- `sim/deep.py`: dense checks of Proposition 4.
- `sim/ad.py`, `sim/adcheck.py`: the decomposition and the bounds of Proposition 6, checked against dense values for n ≤ 4.
- `sim/window.py`: the best block partition of Corollary 5 by dynamic programming.
- `sim/spread2.py`, `sim/ralt.py`: local search for S_n and for ‖(D⁻¹)^{⊗m}‖₁→₁.

## References

1. R. Takagi, S. Endo, S. Minagawa, M. Gu. Fundamental limits of quantum error mitigation. npj Quantum Information 8, 114 (2022), arXiv:2109.04457.
2. K. Tsubouchi, T. Sagawa, N. Yoshioka. Universal cost bound of quantum error mitigation based on quantum estimation theory. arXiv:2208.09385.
3. K. Temme, S. Bravyi, J. M. Gambetta. Error mitigation for short-depth quantum circuits. arXiv:1612.02058.
4. S. Endo, S. C. Benjamin, Y. Li. Practical quantum error mitigation for near-future applications. arXiv:1712.09271.
5. C. H. Bennett, D. P. DiVincenzo, J. A. Smolin, W. K. Wootters. Mixed state entanglement and quantum error correction. arXiv:quant-ph/9604024.

## Use of AI

The programs, the proofs and this text were developed with Claude Opus 5.5.
