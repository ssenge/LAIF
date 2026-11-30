# Copy lower bounds for sample-based linear systems

2026-11-30

In a sample-based quantum algorithm the operator is not given as a circuit or a block encoding but as copies of a quantum state σ. Density matrix exponentiation turns copies of σ into the evolution e^{−iσt}, with Θ(t²/ε) copies [1], and such evolutions are the input of quantum linear system solvers and of the Krylov-sampling solver of [2]. This folder gives lower bounds on the number of copies of σ that any protocol needs to prepare the solution state σ^{−1}|b⟩ of the linear system σx = b.

## Setting

K(d, λ_min, λ_max) is the set of density matrices on C^d with all eigenvalues in [λ_min, λ_max], and κ = λ_max/λ_min. The vector |b⟩ is known. A protocol is any quantum channel T from n copies, (C^d)^{⊗n}, to C^d, including joint measurements, adaptive steps and any workspace. Its error is

  δ = sup over σ in K of 1 − ⟨x_σ| T(σ^{⊗n}) |x_σ⟩,  x_σ = σ^{−1}b / ‖σ^{−1}b‖.

## Results

| Quantity | Previous best bound | This folder |
|---|---|---|
| Copies needed to prepare σ^{−1}\|b⟩ to infidelity δ, any dimension d ≥ 2 | to our knowledge, no lower bound stated | **n ≥ 0.0154/(λ_min δ)** (Corollary 2) |
| The same when the class admits κ + 1 ≤ d′ ≤ d below | | **n ≥ 0.0102·λ_max/(λ_min² δ)** (Corollary 3) |

**Theorem 1.** Let κ ≥ 3, and let 2 ≤ d′ ≤ d be an integer with (d − 1)λ_min + λ_max ≤ 1 ≤ (d′ − 1)λ_min + (d − d′ + 1)λ_max. Write w = (d′ − 1)λ_min + λ_max and C₀ = 8192/132651 ≈ 0.06176.
(i) If nw ≥ (64/9)(d′ − 1)(κ − 2), every n-copy protocol has error δ ≥ C₀(d′ − 1)(κ − 2)/(nw).
(ii) Every protocol with error δ ≤ 0.0075 uses

  n ≥ C₀ (d′ − 1)(κ − 2) / ((d′ − 1 + κ) λ_min δ)

copies.

**Corollary 2 (any d).** For d′ = 2 the hypothesis says only that λ_min and λ_max both occur in the class. Then n ≥ C₀(κ − 2)/((κ + 1)λ_min δ) ≥ (C₀/4)/(λ_min δ) ≥ 0.0154/(λ_min δ) for δ ≤ 0.0075 and κ ≥ 3.

**Corollary 3.** Since ab/(a + b) ≥ min(a, b)/2, Theorem 1 gives n ≥ (C₀/2) min(d′ − 1, κ)(1 − 2/κ)/(λ_min δ). If some admissible d′ has d′ − 1 ≥ κ, then n ≥ (C₀/2)(λ_max − 2λ_min)/(λ_min² δ) ≥ (C₀/6)λ_max/(λ_min² δ). For example, λ_max = 1/2 and d − 1 = 1/(2λ_min) with d′ = d give n ≥ (C₀/4)(1 − 4λ_min)/(λ_min² δ).

**Proposition 4 (qubits, every n).** For d = d′ = 2, λ = λ_min = 1/(1 + κ) and κ ≥ 3, every n-copy protocol has

  δ ≥ max over ε > 0 of (min(a², 1)/(1 + a²)) (1 − √(1 − BC(ε)^{2n})),  a = (κ − 1)ε/(1 + κε²),

with BC(ε) the Bhattacharyya coefficient of the two densities q_u, q_{u′} of the proof below (an explicit one-dimensional integral). For the real rotation family σ_θ = R(θ) diag(1 − λ, λ) R(θ)ᵀ with b = |0⟩, the exact optimum over all protocols, a semidefinite program after the Schur-Weyl reduction, lies above both bounds:

| κ | n | Exact optimum | Proposition 4 | Theorem 1(i) |
|---|---|---|---|---|
| 4 | 16 | 0.0750 | 0.0220 | 0.0077 |
| 4 | 24 | 0.0570 | 0.0154 | 0.0051 |
| 4 | 40 | 0.0405 | 0.0096 | 0.0031 |
| 4 | 56 | 0.0320 | 0.0070 | 0.0022 |
| 9 | 16 | 0.1480 | 0.0645 | |
| 9 | 40 | 0.0790 | 0.0303 | |

## Proof

**Lemma 1 (a classical experiment).** Let σ_s = E_{z∼Q_s} ω_z for a fixed family of states ω_z and probability measures Q_s on one space. For every n-copy channel T, T(σ_s^{⊗n}) = E_{z∼Q_s^{⊗n}} ρ(z) with ρ(z_1, ..., z_n) = T(ω_{z_1} ⊗ ··· ⊗ ω_{z_n}). This is multilinearity and the linearity of T. Since the loss L(s, ρ) = 1 − ⟨x_s|ρ|x_s⟩ is linear in ρ, the error of T on σ_s is the risk of the state-valued decision rule ρ(·) in the classical experiment {Q_s^{⊗n}}, so classical minimax bounds apply to every quantum protocol. Mixedness enters here, and the purity of the target enters through L: one output cannot be close to two different pure targets.

**The family.** Put λ′ = 1/(d′ − 1 + κ) and μ′ = κλ′. For ε > 0 and s ∈ {±1}^{d′−1} let u_s ∝ e_1 + ε Σ_{k=2}^{d′} s_k e_k be a unit vector, σ′_s = λ′I + (μ′ − λ′)|u_s⟩⟨u_s| on span(e_1, ..., e_{d′}), and σ_s = wσ′_s ⊕ ((1 − w)/(d − d′))I on the remaining coordinates, with b = e_1. Its eigenvalues are λ_max once, λ_min (d′ − 1) times and (1 − w)/(d − d′), which lies in [λ_min, λ_max] exactly by the hypothesis, and the trace is 1. The target is x_s ∝ e_1 − a Σ_k s_k e_k with a = (κ − 1)ε/(1 + κ(d′ − 1)ε²).

**Loss split.** The vectors v_k(s_k) ∝ a s_k e_1 + e_k, k = 2, ..., d′, are orthogonal to x_s, and their Gram matrix has largest eigenvalue 1, so 1 − |x_s⟩⟨x_s| ≥ Σ_k |v_k⟩⟨v_k| and L(s, ρ) ≥ Σ_k ℓ_k(s_k, ρ), where ℓ_k depends on s only through s_k and ℓ_k(+, ρ) + ℓ_k(−, ρ) ≥ 2c_0²a²ρ_{11}, c_0² = 1/(1 + (d′ − 1)a²). With A = (d′ − 1)a² ≤ 1/16, an output with ρ_{11} ≤ 1/2 has fidelity at most 1/2 + √A/(1 + A) to every target (Cauchy-Schwarz on the e_1 component), so its loss is at least 1/4. Replacing ℓ_k by 1/(4(d′ − 1)) on such outputs keeps L ≥ Σ_k ℓ̃_k and gives ℓ̃_k(+, ρ) + ℓ̃_k(−, ρ) ≥ c_0²a² for every ρ.

**The ensemble.** Let p = (κ − 1)/2 ≥ 1 and let q_u be the density proportional to |⟨u, z⟩|^{2p} on the real unit sphere of R^{d′}. A Gaussian computation gives E_{q_u}|z⟩⟨z| = λ′I + (μ′ − λ′)|u⟩⟨u|, so σ_s is the mixture of the pure states |z⟩⟨z|, z ∼ q_{u_s}, with weight w, and of the fixed state on the remaining coordinates. For unit vectors at angle ψ, with t = sin²(ψ/2),

  BC(q_u, q_{u′}) = ∫_0^π |cos²f − t|^p df / ∫_0^π cos^{2p} f df ≥ 1 − (I/2) t,  I = (κ − 1)²/(κ − 2),

by convexity of t ↦ |c − t|^p for p ≥ 1. Neighbours s, s′ (one coordinate apart) have t ≤ ε², so the n-fold experiments satisfy TV(Q_s^{⊗n}, Q_{s′}^{⊗n}) ≤ √(nwI)·ε.

**Assouad step.** Take ε = 2/(3√(nwI)). Under the condition of (i), A ≤ 1/16 and a ≥ (16/17)(κ − 1)ε. Averaging over s and pairing neighbours in each coordinate,

  δ ≥ (d′ − 1)(c_0²a²/2)(1 − √(nwI)ε) = (d′ − 1)c_0²a²/6 ≥ (8/51)(1024/2601)(d′ − 1)(κ − 2)/(nw),

which is (i). For (ii), discarding copies turns a protocol into one with more copies and the same error, and at the smallest admissible n of (i) the bound already exceeds 0.0075. Proposition 4 is Le Cam's two-point bound for the two targets of the qubit family, with L(+, ρ) + L(−, ρ) ≥ 1 − |⟨x_+|x_−⟩|. ∎

## Scope

- The bounds hold for every protocol on n copies, with joint operations and any workspace, and for every d. Theorem 1 needs κ ≥ 3 and, in form (ii), δ ≤ 0.0075; Proposition 4 holds for every n. The constants are not optimized: on the qubit family the exact optimum lies about 5 to 15 times above Theorem 1.
- The hard family uses b = e_1, a fixed vector. The bounds are lower bounds only; no matching upper bound is stated here.
- The condition d ≥ κ + 1 is necessary for Corollary 3 but not sufficient: some admissible d′ with d′ − 1 ≥ κ must exist.
- The proof is written out above (Claim). The identities of the family, the moments of the ensemble, the Bhattacharyya bound and every constant are checked numerically and in exact fractions, and the exact optimum for the qubit family and for the two-point qubit family comes from semidefinite programs in double precision. Not formalized in Lean.

## Files

- `sim/lb_check.py`: asserts for the family (spectrum, trace, target, the operator inequality of the loss split) for d up to 6, for the moments of the ensemble, for the Bhattacharyya bound, for the constants of Theorem 1, and for the comparison with the exact qubit optimum.
- `sim/check_family.py`: exact-fraction constants, the family with d′ < d, Lemma 1 on a random two-copy channel, the exact optimum on the two-point qubit family against Proposition 4 and Theorem 1(i), and the trivial protocol that outputs e_1.
- `sim/qubit_sdp.py`: the exact optimal n-copy protocol for the real qubit family (`qubit_sdp.py n λ [grid]`).

## References

1. B. Go, H. Kwon, S. Park, D. Patel, M. M. Wilde, Sample-based Hamiltonian and Lindbladian simulation: non-asymptotic analysis of sample complexity, arXiv:2412.02134 (2024).
2. B. Park, K. Jeong, D. Ahn, Sample-based quantum linear solver and bounds on Krylov-state sampling, arXiv:2610.23138 (2026).

## Use of AI

The proofs, the scripts and this text were developed with Claude Opus 5.5.
