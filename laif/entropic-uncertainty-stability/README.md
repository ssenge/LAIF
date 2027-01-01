# Near equality in the entropic uncertainty relation with position-momentum correlations forces closeness to a Gaussian state

## Problem
For a pure state ψ of one mode (units with ħ = 1) let h(x), h(p) be the differential entropies of the measured position and momentum, σ_x, σ_p the standard deviations, σ_xp the covariance and δ = σ_xσ_p − |σ_xp|. The entropic uncertainty relation with a covariance term says that

m(ψ) = h(x) + h(p) − ln(πe) − G(δ) >= 0, with G(v) = ln(v + 1/(4v)) for v <= ½ and G(v) = 0 for v > ½.

Equality holds exactly for the pure Gaussian states, displaced, squeezed and tilted ones included. If m(ψ) is small, must ψ be close to such a state? Let

D(ψ) = 1 − sup |⟨g,ψ⟩|² over all pure Gaussian states g.

The question [1]: is there one constant C > 0 with m(ψ) >= C·D(ψ) for all these states with δ < ½, without a bound on the energy, and also when δ approaches 0 or ½? It was posted on 31 December 2026 as Physics Commons issue 15762 and accepted there as problem PC-91689. It was posed by its proposer and does not come from a paper; it builds on the inequality of [2].

## Previous best
- **[2]**: conjectures the inequality m >= 0. **[3]**: the first public proof of it known to us, for one mode. **[S]**: another proof, which also gives all equality cases. None of them says how close a state with almost equality is to a Gaussian state.
- **[4]**: stability of the Hausdorff-Young inequality, in every dimension, for each fixed exponent 1 < p < 2, with constants that depend on p. The entropic relation without covariance term belongs to the limit p → 2. We found no rate for this limit in [4], so a bound for entropies does not follow from it directly. [4] does not treat the covariance term G(δ).

## Result
The answer is **yes**. All statements are for pure states of one mode with finite second moments.

1. **A universal constant** (Theorem 1). There is C > 0 with m(ψ) >= C·D(ψ) for all ψ, for every value of δ (for δ >= ½, G(δ) = 0).
2. **The sharp constant near the Gaussian states** (Theorem 2). For each ϱ > 0 there is w_0 > 0 with m(ψ) >= (4 − ϱ)·D(ψ) whenever D(ψ) <= w_0, uniformly in δ. The number 4 cannot be replaced by a larger one, even if only δ < ½ is allowed.
3. **Without covariance term** (Corollary 3). h(x) + h(p) − ln(πe) >= C·D_0(ψ) with a universal C > 0, where D_0 is defined like D, but only with the Gaussian states with σ_xp = 0.

## Idea of the proof
- **From global to local.** Replace G by a tangent line. This gives a functional of entropies and second moments. Add a small multiple of the energy, which is removed at the end, and minimise over all states with D >= w_0. A very weak measurement would lower it further at every non-Gaussian state, so the minimum sits on the boundary D = w_0. Hence a bound for states at the small distance w_0 gives a bound for all states farther away.
- **Near a Gaussian state.** Expand ψ in the Fock basis of its nearest Gaussian state. Then levels 1 and 2 are absent. For the low levels a second-order expansion gives the constant 4.
- **High levels.** A small part of the state may have very high energy, where the expansion fails. Lemma 3 shows that such a part always costs more than it gains, by an amount that grows with the level and with the logarithm of its inverse weight. This is why no bound on the energy is needed.

## Scope and limits
- **C is not explicit.** The constants could in principle be computed, but the proof would give an extremely small C.
- Floating-point upper bounds on the best constant, not certified: at most about 1.01 over all δ, from a state with δ = 1.667, D = 0.502 and m/D = 1.003; at most about 2.6 for δ < ½, from a state with m/D = 2.593, the lowest value found there. Both presuppose that the numerical search for the nearest Gaussian state succeeded.
- Pure states and one mode only. Mixed states, several modes and infinite second moments are open.
- Nothing is shown for the stronger inequality (A) of [S], with the entropy power of a mixed quadrature in place of its variance.
- Related ideas: the global step of [4] stops a Gaussian localization when the distance reaches a small level and so reduces the global bound to a local one. The first step above has the same aim, by minimisation instead of a stopping time. The choice of the nearest Gaussian state, so that low levels vanish, is a standard step in stability proofs. The weak measurement is taken from [S], where its origin is credited.
- How far the sources were read: [1] with all comments; [2] main text except parts of Section III, not the appendices; [3] in full; [4] main theorems and the proof steps mentioned here, not every detail. An earlier work on locally compact groups that [4] cites (Zenodo 25460932) was not read. For works on the stability of the logarithmic Sobolev inequality and of Heisenberg's inequality only titles were seen. Zenodo was covered only through OpenAlex.
- To our knowledge the three results and Lemma 3 are new. The program is support only and no part of a proof. Not peer reviewed.

## Files
- PROOF.md: complete proofs, relation to earlier work, open points. Three facts are taken from [S] and stated there with their hypotheses.
- sim/check.py: numerical tests, with the two states above from explicit coefficients (numpy, scipy; about five seconds).

## References

- [S] Entropies of quadratures of n modes: Gaussian minimisers, a sharp uncertainty relation with position-momentum correlations, equality cases. laif/entropic-uncertainty-correlations/PROOF.md.
- [1] GitHub, repository OpenRSI-Foundation/physics-commons, issue 15762 (PC-91689), 31 December 2026.
- [2] Entropic uncertainty relations incorporating position-momentum correlations. arXiv 2612.43831 (2026).
- [3] GitHub, repository NetRxn/SK_EFT_Hawking, issue 877 (30 December 2026).
- [4] Dimension-free quantitative stability of Euclidean twisted Young and arbitrary-skew Weyl Hausdorff-Young inequalities. Hexagon preprint 2612.05871v1, hexagonmath.org (2026).
