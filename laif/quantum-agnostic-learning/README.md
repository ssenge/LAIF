# Agnostic learning with a state-preparation unitary and its inverse

Written 11 Dec 2026.

**Setting.** A distribution D on X × {0, 1} and a concept class C of functions X → {0, 1} are given. As in [2, 3], the learner gets a unitary U with U|0⟩ = Σ_{x,y} √D(x, y) |x, y⟩ and may apply U and U†; the cost is the number of applications. An agnostic (ε, δ)-learner outputs, with probability at least 1 − δ, a hypothesis h with err(h) ≤ min_{c ∈ C} err(c) + ε, where err(h) = P_{(x,y)~D}[h(x) ≠ y]. With classical examples, with copies of U|0⟩ and with U alone, Θ((d + log(1/δ))/ε²) is necessary and sufficient for a class of VC dimension d [3]. For realizable learning, U and U† give Õ((d + log(1/δ))/√ε) [2]. Whether U and U† also improve the 1/ε² of agnostic learning is open problem 9 of [1] and is stated as open in [3].

| | Problem | Previous best bound | This folder | Status |
|---|---|---|---|---|
| Thm 1 | agnostic learning of unions of at most s intervals of a totally ordered X (thresholds and rays for s = 1) with U, U† | O((s + log(1/δ))/ε²) with classical examples [3] | O((s/ε)(log^{3/2}(s/ε) √log(s/(εδ)) + log(s/(εδ))) + log²(s/(εδ))) | Claim; simulated; selection, budget and dyadic count in Lean |
| Thm 2 | agnostic learning of any class of VC dimension d with U, U† | | Ω(d/ε) for constant δ and ε ≤ c, so Thm 1 is tight up to logarithmic factors | Assuming FracPhase; bit count in Lean |
| Thm 3 | the same, any class of VC dimension d | O((d + log(1/δ))/ε²) [3] | O_d(ε^{−2 + 2/(d+2)} polylog(1/(εδ))) | Claim; balance of the two costs in Lean |

So for unions of s intervals the agnostic query complexity with U and U† is s/ε up to logarithmic factors, a quadratic improvement in ε over classical examples, and for every fixed VC dimension the exponent of 1/ε is below 2.

## 1. Tools

**Multiple expectation values [4, Theorem 37].** Let ρ have a state-preparation unitary for a purification, of dimension d′, and let E_1, ..., E_m be Hermitian with ‖E_j‖ ≤ 1 and errors ε_j. With probability 1 − δ, all Tr(ρE_j) are estimated within ε_j using O(σ + log(log(m)/δ) log(m/δ)) applications of the unitary and its inverse, with σ = max{√(2‖Σ_j E_j²/ε_j²‖ ln(2d′/δ)), 1}.

**FracPhase [4, Lemma 51 and its footnote 10].** For x ∈ {0, 1}^d and the controlled oracle O_x: |j⟩ ↦ e^{4πiεx_j}|j⟩, recovering more than 3/4 of the bits of x with high probability needs Ω(d/ε) applications of O_x and O_x†. This statement is used as an assumption in Theorem 2.

## 2. Unions of intervals

**Theorem 1.** For every s ≥ 1, ε ∈ (0, 1) and δ ∈ (0, 1/6] there is an agnostic (ε, δ)-learner for the class of unions of at most s intervals of a totally ordered set X with O((s/ε)(log^{3/2}(s/ε) √log(s/(εδ)) + log(s/(εδ))) + log²(s/(εδ))) applications of U and U†.

*Proof.* Put ε′ = ε/(4s). Measure U|0⟩ M = O((1/ε′) log(1/(ε′δ))) times and let z_1 < ... < z_r be the distinct sample points. The cells are the singletons {z_i} and the open gaps between consecutive points, with the two end rays. Open intervals and rays have VC dimension 2, so by the ε-net theorem [5] every gap has D_X-mass at most ε′ with probability 1 − δ/2. Pad the list of cells with empty cells to L = 2^K cells, K = ⌈log₂(2r + 1)⌉, and consider the dyadic blocks B of the cells, K + 1 levels with 2^k blocks of 2^{K−k} cells each. Write μ(B) = D(B × {1}) − D(B × {0}).

Compute the cell index c(x) and copy the label into fresh registers, |x, y⟩|0⟩ ↦ |x, y⟩|c(x), y⟩, which needs no query, and let ρ be the reduced state on these two registers, of dimension d′ = 2L. Its diagonal is the distribution of (c(x), y), so for E_B = Π_B ⊗ (|1⟩⟨1| − |0⟩⟨0|) we have Tr(ρE_B) = μ(B) and ‖E_B‖ = 1. The blocks of one level partition the cells, so Σ_B E_B² = (K + 1) I. With ε_b = ε/(8s(K + 1)) for every block, the tool above estimates all μ(B) within ε_b with probability 1 − δ/2 using O(√((K + 1) ln(4L/δ))/ε_b) = O((s/ε) K^{3/2} √log(L/δ)) applications, plus the additive term.

For 0 ≤ i ≤ L, the prefix [0, i) of cells is the union of at most K + 1 dyadic blocks, one for each binary digit of i, so F̂(i), the sum of their estimates, is within (K + 1)ε_b of F(i) = μ(cells 0, ..., i − 1). Since err(h) = D(y = 1) − μ(h), a union h of at most s cell intervals [a_j, b_j) has err(h) = D(y = 1) − Σ_j (F(b_j) − F(a_j)), estimated within 2s(K + 1)ε_b. A dynamic program over the cells maximizes Σ_j (F̂(b_j) − F̂(a_j)) over at most s cell intervals in time O(Ls); output the corresponding union ĥ, which is a union of at most s intervals of X.

Let h* be optimal. Each interval of h* has two endpoints. An endpoint at a sample point is matched exactly by the singleton cells, and an endpoint inside a gap changes the mass by at most ε′ when it is moved to the gap boundary, so some union h′ of at most s cell intervals has err(h′) ≤ err(h*) + 2sε′. By the selection step, err(ĥ) ≤ err(h′) + 4s(K + 1)ε_b ≤ err(h*) + ε/2 + ε/2. ∎

## 3. Lower bound

**Theorem 2.** Assume FracPhase. There is c > 0 such that for every class C of VC dimension d and every ε ∈ (0, c], every agnostic (ε, 1/3)-learner for C with U and U† makes Ω(d/ε) applications.

*Proof.* The construction follows [4, Lemma 51]. Let z_1, ..., z_d be shattered by C, let x ∈ {0, 1}^d, and let γ ∈ (0, 1/16). Starting from (1/√(2d)) Σ_j |j⟩(e^{−iπ/4}|0⟩ + e^{iπ/4}|1⟩), apply O_x† when the last qubit is 0 and O_x when it is 1, the fixed phases e^{2πiγ} on the 0 branch and e^{−2πiγ} on the 1 branch, a Hadamard gate and an S gate on the last qubit, and map |j⟩ to |z_j⟩. This is a unitary U with U|0⟩ = Σ_{j,b} √p_{j,b} |z_j, b⟩, p_{j,1} = sin²(π/4 + 2πγ(2x_j − 1))/d, made with two calls to O_x, so U† uses two calls to O_x†. Point z_j has mass 1/d and label bias p_{j,1} − p_{j,0} = (2x_j − 1) sin(4πγ)/d. Every labelling of the z_j is in C, so the best hypothesis labels z_j by x_j, and a hypothesis that labels w of the points differently has excess risk w sin(4πγ)/d. A learner with excess at most ε = sin(4πγ)/8 therefore labels at most d/8 points differently, and its output recovers more than 3/4 of the bits of x. By FracPhase this needs Ω(d/γ) = Ω(d/ε) applications. ∎

The hard instance has ambient dimension 2d, where tomography already gives Õ(d/ε) [3, 4].

## 4. Every VC dimension

**Theorem 3.** For every class of VC dimension d there is an agnostic (ε, δ)-learner with O_d(ε^{−2 + 2/(d+2)} polylog(1/(εδ))) applications of U and U†.

*Proof sketch.* From Õ(d/r) unlabelled samples build an r-cover C_r of C in the D_X-disagreement distance, of size N ≤ (C₀ log(1/r)/r)^d, and an (ε/4)-cover C_ε. Estimate the risks of all h ∈ C_r within ε/8 with the tool above, E_h = projector onto {h(x) ≠ y} on the registers holding the pattern (h(x))_{h ∈ C_r} and y; the number of patterns is at most (eN)^{2^{d+1}} by the dual VC dimension, and ‖Σ_h E_h²‖ ≤ N, so this costs O_d(√N polylog/ε) = O_d(r^{−d/2} polylog/ε). For h ∈ C_ε let π(h) ∈ C_r be within distance r; the differences err(h) − err(π(h)) are means of variables in {−1, 0, 1} that are nonzero with probability at most r, and Bernstein's inequality estimates all of them within ε/8 from O((r/ε² + 1/ε) d log(1/(εδ))) classical examples, one application of U each. Output the h ∈ C_ε minimizing the sum of the two estimates; by the selection step its excess is at most ε/4 + 2 · ε/4 < ε. With r = ε^{2/(d+2)} both costs are ε^{−2 + 2/(d+2)} up to polylogarithmic factors and constants depending on d. ∎

## Scripts

- `sim/intervals.py` runs the learner of Theorem 1 with idealized block estimates (every μ(B) off by ε_b with a random sign) on 120 random distributions on a grid of 3000 points with heavy atoms and random label probabilities, s ≤ 3 and ε ≤ 0.1. It asserts that the prefix sums are within (K + 1)ε_b, that the output has at most s intervals and excess risk at most ε, and that the dynamic program agrees with brute force on small inputs.

## Lean

`lean/AgnosticUnitary/Steps.lean` checks the counting and arithmetic steps:

- `select_of_uniform`: estimates within a of f on a finite set, a maximizer of the estimates and some h′ with f(h′) ≥ v − b give f(ĥ) ≥ v − b − 2a.
- `budget`: 2s · ε/(4s) + 4s(K + 1) · ε/(8s(K + 1)) ≤ ε.
- `prefix_blocks`: i ≤ 2^K has at most K + 1 binary digits, so a prefix of 2^K cells is a union of at most K + 1 dyadic blocks.
- `bits_of_excess`: an excess (c/d) w ≤ c/8 gives w ≤ d/8.
- `balance`: for r = ε^{2/(d+2)}, r^{−d/2}/ε = r/ε² = ε^{−2 + 2/(d+2)}.
- Non-vacuity: `select_content` and `bits_content` show that the two conclusions fail without their hypotheses.

`lean/axioms.txt` lists the axioms of every theorem; all are standard.

Not formalized: the ε-net step, the multiple expectation value estimate [4, Theorem 37] and its use, the dynamic program, the construction of Theorem 2, and Theorem 3 beyond the balance.

## Use of AI

The results, proofs, scripts and Lean files were produced with Claude Opus 5.5.

## References

1. The Quantum Learning Menagerie (a survey on quantum learning for classical concepts). arXiv:2602.01054.
2. W. Salmon, S. Strelchuk, T. Gur. Provable advantage in quantum PAC learning. COLT 2024, arXiv:2309.10887.
3. N. Isogai, S. Yoshida, M. Murao. Advantage of sample complexity in quantum PAC learning requires inverse access to state-preparation unitaries. arXiv:2609.38403.
4. J. van Apeldoorn, A. Cornelissen, A. Gilyén, G. Nannicini. Quantum tomography using state-preparation unitaries. SODA 2023, arXiv:2207.08800.
5. D. Haussler, E. Welzl. ε-nets and simplex range queries. Discrete & Computational Geometry 2 (1987).
