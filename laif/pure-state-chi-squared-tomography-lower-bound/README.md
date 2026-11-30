# Pure-state tomography in Bures chi-squared divergence needs d^1.5/eps copies

30 November 2026

## Problem

An unknown state ρ on C^d is given as n copies ρ^{⊗n}. The learner applies any measurement to all copies together (collective, adaptive or single-copy measurements are special cases) and outputs a state σ; D_χ² is infinite when ρ is not supported on the range of σ. The loss is the Bures χ²-divergence. When σ = diag(q_1, ..., q_d),

D_χ²(ρ ‖ σ) = Σ_{i,j} 2|τ_ij|²/(q_i + q_j),  τ = ρ − σ,

and this definition extends to every full-rank σ by unitary invariance [1, Definition 2.26]. It is usually the largest of the four divergences studied in [1], and it is the accuracy used for the mutual-information tester of [1].

For states of rank at most r, [1] gives Õ(√r d^{1.5}/ε) copies with collective measurements and Õ(r^{1.5} d^{1.5}/ε) with single-copy measurements, each with success probability 0.99. The lower bound known there was the infidelity-tomography bound Ω̃(rd/ε), and [1, Section 5] asks whether Ω̃(√r d^{1.5}/ε) is the right lower bound. [1, Remark 3.17] gives a heuristic for why d^{1.5}/ε is hard to beat for pure states.

## Result

**Theorem 1.** Let d ≥ 2 and 0 < ε ≤ 1/4. Suppose an algorithm with n ≥ 1 receives ψ^{⊗n} for an unknown pure state ψ on C^d and, for every ψ, outputs σ with D_χ²(ψ ‖ σ) ≤ ε with probability at least 2/3. Then

n > (d − 1)^{1.5}/(11 ε) − d.

For d ≥ 10 the constant 11 improves to 4, and for d ≥ 100 to 2.

**Corollary 2 (expected loss).** Every algorithm on n ≥ 1 copies has sup_ψ E D_χ²(ψ ‖ σ) ≥ (1/3) min(1/4, (d − 1)^{1.5}/(11(n + d))).

**Corollary 3.** With the upper bounds of [1], the copy complexity of pure-state tomography in Bures χ²-divergence is Θ̃(d^{1.5}/ε), both with collective and with single-copy measurements. For rank at most r the lower bound is Ω̃(max(rd, d^{1.5})/ε), which matches the upper bound of [1] up to logarithms at r = 1, and with collective measurements also at r = d.

| Quantity | Previous best bound | This folder |
|---|---|---|
| Lower bound, pure states, D_χ² ≤ ε | Ω̃(d/ε), implied by infidelity tomography | n > (d − 1)^{1.5}/(11ε) − d, that is Ω(d^{1.5}/ε) (Theorem 1) |
| Upper bound, pure states | Õ(d^{1.5}/ε) [1] | same, now tight up to logarithms |

## Proof sketch

1. *Average case and rank-one outcomes.* Draw ψ from the Haar measure. Split every POVM element on the symmetric subspace into rank-one parts |φ⟩⟨φ| that keep the same output σ. The average success probability is a convex combination, over these parts, of the success probability under the posterior of ψ, whose density is proportional to |⟨φ|ψ^{⊗n}⟩|². So one pair (φ, σ) must succeed with posterior probability at least 2/3.
2. *Phase averaging.* Write φ in the occupation-number basis of σ's eigenbasis, φ = Σ_N c_N |N⟩. The loss depends on ψ = w only through p_i = |w_i|². A function of p averages the cross terms N ≠ M to zero, and every |N⟩ carries the same posterior mass. So the posterior law of p is exactly the mixture Σ_N |c_N|² Dirichlet(N + 1).
3. *Pointwise bounds.* Let k index the largest eigenvalue 1 − δ of σ, let B be the other indices, s = p(B), and P_B = Σ_{i,j∈B} p_i p_j/(q_i + q_j). Then D_χ² ≥ δ/(1 − δ) and D_χ² ≥ 2s − 3s² + δ(1 − s)² + 2P_B. For ε ≤ 1/4, success forces δ < ε, s ≤ 2/3 and 2P_B ≤ ε.
4. *Dirichlet coupling.* Write p = G/T with G_i = E_i + Γ_i, where the E_i are independent standard exponentials, Γ_i ~ Gamma(N_i), and T ~ Gamma(n + d). Jensen's inequality gives 2P_B ≥ (Σ_B E_i)³/(T² Σ_B E_i q_i). The mean of Σ_B E_i q_i is δ, the sum Σ_B E_i concentrates near d − 1, and T near n + d. Gamma tail bounds and Markov's inequality then give 2P_B > ε with probability above 1/3 whenever n + d ≤ (d − 1)^{1.5}/(11 ε).

The d^{1.5} comes from the d − 1 small eigenvalues of σ. A posterior leak of mass about d/n into the orthogonal complement costs about d³/(n² δ), and the top eigenvalue costs about δ; balancing the two gives d^{1.5}/n.

## Scripts

`sim/` (Python, NumPy and SciPy):

- `lower_bound.py` checks the phase-averaging step on posterior moments for random φ, and computes the constants from exact Gamma tails: (a, b, c) = (0.69, 2.08, 8.61) gives the constant 1/0.0939 < 11 for all d ≥ 2 and n ≥ 1.
- `prob_chain.py` checks the pointwise inequalities and the coupling bound on 20000 random instances, and estimates the success probability for several outcomes and choices of σ at n = (d − 1)^{1.5}/(11.4 ε) − d.
- `fock_bound.py` computes the expected loss for a set of occupation-number outcomes with optimized σ for small d. The product n · E D_χ²/d^{1.5} stays between about 0.5 and 2.3 there.

## Lean

`lean/` (Lean 4, Mathlib revision d875a8de) checks the deterministic core of the proof, step 3 and the inequality of step 4, with only the standard axioms (`lean/axioms.txt`). Here p are the weights of ψ in the eigenbasis of σ = diag(q), and `loss` is D_χ²(ψ ‖ σ).

- `pair_bound`: Σ_{i,j∈S} u_i u_j/(q_i + q_j) ≥ (Σ_S u)³/(2 Σ_S u_i q_i).
- `loss_ge_top`, `loss_ge_split`, `PB_ge`: the three pointwise bounds of step 3.
- `small_loss_PB`: D_χ² ≤ ε ≤ 1/4 implies δ < ε and 2P_B ≤ ε.
- `PB_ge_coupling`: the bound 2P_B ≥ (Σ_B E_i)³/(T² Σ_B E_i q_i) of step 4 from p_i ≥ E_i/T on B.
- `core`: if D_χ² ≤ ε ≤ 1/4, p_i ≥ E_i/T on B and (mε)² ≤ a³|B|³/(b²c), then Σ_B E_i < a|B|, or T > bm, or Σ_B E_i q_i > cδ. With m = n + d this says that success lies in the union of the three failure events of step 4.
- Non-vacuity: `core_hyps_sat` gives an instance (d = 2, loss at most 1/4) that satisfies every hypothesis of `core`, and `loss_gt_instance` an instance with loss above 1/4, so the hypothesis D_χ² ≤ ε is a real restriction.

Not formalized: steps 1 and 2 (rank-one outcomes and phase averaging), the Dirichlet coupling as a statement about distributions, and the Gamma tail and Markov bounds with the constants (a, b, c), which `sim/lower_bound.py` computes.

## Scope

The proof is written out in full here, and its deterministic core is formalized in Lean (see above). The bound holds for every measurement on the n copies. For 1 < r < d the lower bound Ω̃(√r d^{1.5}/ε) asked for in [1] is not covered.

## References

1. S. T. Flammia, R. O'Donnell. Quantum chi-squared tomography and mutual information testing. Quantum 8, 1381 (2024). arXiv:2305.18519.

## Use of AI

The results, proofs and scripts were developed with Claude Opus 5.5 (Anthropic).
