# Entropic uncertainty for n modes with position-momentum correlations: Gaussian states are optimal

## Problem
The entropic uncertainty relation h(x) + h(p) >= ln(πe) (units with ħ = 1) bounds how sharply position and momentum of a quantum state can both be known. Here h is the differential entropy of the measured distribution. The bound ignores correlations between x and p. How much larger must h(x) + h(p) be if such correlations are present, for one mode and for n modes? And which states are optimal?

A 2026 preprint [1] conjectures for one mode

(B) h(x) + h(p) >= ln(πe) + G(σ_xσ_p − |σ_xp|), with G(v) = ln(v + 1/(4v)) for v <= ½ and G(v) = 0 for v > ½,

where σ_x, σ_p are the standard deviations and σ_xp is the covariance. The argument of G is the smallest variance of a mixed quadrature y = (ax ± p/a)/√2.

## Previous best
- **[1]**: (B) up to an error of less than ln(5/4), for mixtures of Gaussian states exactly, and numerical tests. A note added there says that [3], if confirmed, might enable a full proof of (B). For n modes, [1] bounds every correction that depends only on the covariance matrix γ from above by the smallest Gaussian mutual information between positions and momenta over pure Gaussian states with covariance matrix γ_0 <= γ. It gives no closed form in general and leaves this for future work.
- **[2]**: the first public proof of (B) known to us (30 December 2026), by a theorem on Gaussian kernels [7]. It also states, without a full proof, that n modes with the two sets x, p and a quadratic cost work in the same way.
- **[3]**: for one mode and any number (at least three) of quadratures, the sharp lower bound for weighted sums of their entropies, with all minimisers whenever the minimum is attained (pure Gaussian states). The method is a continuous measurement (quantum-state diffusion).
- **[4]**: an n-mode inequality for linear combinations of entropies that include the von Neumann entropy. For pure states its constant is not sharp in our situation; for one mode it is short by ln(e/2), according to [3].
- **[5]**: the relation without correlations, for n modes. **[6]**: four quadratures of one mode.
- **[11]**: for n modes, the infimum of the sum of the entropies of *single* quadratures with a nonsingular commutator matrix equals its infimum over pure Gaussian states, also for states with infinite second moments. The method extends the one of [3] to n modes, entangled states included. **[12]**: one mode, positive weights, all minimisers without moment assumptions.
- **[10]**: for the entanglement of formation, the Gaussian value bounds all states with the same covariance matrix from below. The convexity step in Corollary 2a is of the same kind, for a different quantity.

## Result
All statements are for states with finite second moments.

1. **Gaussian states minimise, for n modes** (Theorem 1). Take any sets Y_1, ..., Y_k of commuting quadratures of n modes, full or partial, weights w_j >= 0, and a quadratic cost Tr QΓ with Q >= 0, where Γ is the covariance matrix. Then Σ w_j h(Y_j) + Tr QΓ is never below its infimum over pure Gaussian states. If Q > 0 the minimum exists, and all pure minimisers are Gaussian. As a consequence, the upper bound of [1] on corrections that depend only on the covariance matrix is the exact optimum for every number of modes (Corollary 2a).
2. **An n-mode uncertainty relation** (Theorem 3). For y = (Kx + SK^{−T}p)/√2, with K an invertible matrix and S a diagonal matrix of signs,
   h(x) + h(p) >= n ln(πe) + n G(N(y)), N(y) = exp(2h(y)/n)/(2πe).
   N(y) is the entropy power of the n mixed quadratures. G cannot be replaced by a larger function. If S has mixed signs, a stronger form with the single eigenvalues of the covariance matrix of y is false (Counterexample 4).
3. **One mode: more than the conjecture, and all equality cases** (Theorem 5, Corollary 7).
   (A) h(x) + h(p) >= ln(πe) + G(N(y)) for every y = (ax ± p/a)/√2.
   Since N(y) <= Var y, this contains (B), and it is strictly stronger when y is not Gaussian and N(y) < ½. Equality in (B) holds exactly for the pure Gaussian states. Equality in (A) holds exactly for the pure Gaussian states with σ_xp = 0, or with σ_p/σ_x = a² and ±σ_xp < 0.
4. **An entanglement criterion** (Theorem 8). Every separable two-mode state satisfies h(x_+) + h(p_−) >= ln(πe) + G(N(y)) with y = (ax_+ ± p_−/a)/√2, x_± = (x_1 ± x_2)/√2, p_± = (p_1 ± p_2)/√2. An explicit non-Gaussian entangled state violates this, while it passes the older entropic test for x_+ and p_− and every test based on second moments (Proposition 9). The older entropic test at other, rotated quadratures does detect that state. So the gain is modest. For Gaussian states there is none beyond the covariance criterion.

## Idea of the proof
- **Weak measurement.** Measure a quadrature very weakly. On average the state is only displaced at random, which raises entropies a little; the outcome gives information, which lowers them. If the measured quadratures are chosen according to the covariance matrix, the balance is never positive, for all commuting sets at once. The average quadratic cost does not grow either, and it stays constant only for pure Gaussian states. So a minimiser must be Gaussian. This is the discrete form of the idea in [3], which [11] had already extended to n modes for single quadratures.
- **Tangent line.** As a function of ln v, G is convex. Its tangent at ln N(y) turns the n-mode relation into a weighted sum of three entropies, and Theorem 1 reduces this to pure Gaussian states. For these, a matrix minimisation reduces n modes to n separate modes.
- **Equality.** Without a quadratic cost the first-order argument does not suffice. If a minimiser were not Gaussian, a small change of the functional would lead to a contradiction at second order.

## Scope and limits
- Finite second moments are assumed throughout. If Q is not positive definite, the infimum in result 1 can be −∞, and the statement is then empty.
- Overlap with [11]: the reduction to Gaussian states for sums of entropies of single quadratures was known, by a closely related method. Result 1 adds joint entropies of whole commuting sets, arbitrary weights and commutators (the second proof in [11] has weights only for balanced directions), and the quadratic cost. A joint entropy is at most the sum of the single entropies, so the same lower bound is a stronger statement for the joint entropies h(x), h(p). [11] does not need finite second moments; the present proof does.
- Result 3 and its equality cases also follow from [3] in about half a page. The conjecture (B) itself was proved before in [2]. For two complementary sets x, p with a quadratic cost, result 1 was stated before in [2], without a full proof; Corollary 2a uses only this case.
- Not solved: a closed form of the optimal correction in Corollary 2a for n > 1, the eigenvalue form of result 2 for equal signs, all equality cases for n > 1, and an entangled state that the new criterion detects while the older entropic test misses it at all local quadratures.
- How far the sources were read: [1] main text except parts of Section III, not the appendices; [2] in full; [3] introduction, main theorems and one corollary, not the proofs; [6] introduction and main theorem; [10] abstract only; [11] the first proof in full and the main parts of the second, [12] the summaries. The statement on [4] rests on what [3] says about it. [5], [7], [8] and [9] are cited as standard references and were not read again. Zenodo was covered only through OpenAlex.
- To our knowledge new are: result 1 for joint entropies and with the quadratic cost in this generality, its consequence for the bound of [1] (Corollary 2a), result 2, the form (A), and the criterion in 4. The program is support only and no part of a proof. Not peer reviewed.

## Files
- PROOF.md: complete proofs, relation to earlier work, open points.
- sim/check.py: numerical tests of (A), of the n-mode relation, of the counterexample, of the entangled state and of the convexity step in Corollary 2a (numpy; about five seconds).

## References

- [1] Entropic uncertainty relations incorporating position-momentum correlations. arXiv 2612.43831 (2026).
- [2] GitHub, repository NetRxn/SK_EFT_Hawking, issue 877 (30 December 2026).
- [3] Sharp entropic uncertainty inequality for several quadratures. Hexagon preprint 2612.01035v1, hexagonmath.org (2026).
- [4] The generalized strong subadditivity of the von Neumann entropy for bosonic quantum systems. J. Math. Phys. 65, 062201 (2024).
- [5] Uncertainty relations for information entropy in wave mechanics. Commun. Math. Phys. 44, 129 (1975).
- [6] Sharp entropic uncertainty relation for four quadratures. arXiv 2612.16528 (2026).
- [7] Gaussian kernels have only Gaussian maximizers. Invent. Math. 102, 179 (1990).
- [8] Peres-Horodecki separability criterion for continuous variable systems. Phys. Rev. Lett. 84, 2726 (2000).
- [9] Entropic entanglement criteria for continuous variables. Phys. Rev. Lett. 103, 160505 (2009).
- [10] Entanglement cost and classical capacity of multimode Gaussian states and channels. arXiv 2611.22915 (2026).
- [11] GitHub, repository OpenRSI-Foundation/physics-commons, issues 6569 (24 December 2026) and 9302 (26 December 2026): entropy sums of several single quadratures of n modes.
- [12] The same repository, issues 3722 (19 December 2026) and 9313 (26 December 2026): one mode, without moment assumptions, with equality cases.
