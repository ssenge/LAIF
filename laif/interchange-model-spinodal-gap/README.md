# How slowly does the mean-field SU(d) interchange model relax at its two spinodal temperatures?

## Problem
n particles, each with d >= 3 possible internal states, interact all with all with the same strength ("mean-field"). The energy operator is

    H = -(1/n) sum_{i<j} T_ij,

where T_ij exchanges the states of particles i and j (**interchange model**; for d = 2 it is the Heisenberg ferromagnet). A heat bath at inverse temperature beta acts on each particle separately. The resulting time evolution is the **Davies generator** L, here with Metropolis rates min(1, e^{-beta·(energy change)}), jump operators and time unit as in [1]: Gell-Mann matrices on each site times (2d)^(-1/2); its rest state is the thermal state e^{-beta H}/Z.
The **spectral gap** is the smallest rate of exponential decay towards that rest state.
Two phases compete: the disordered state, where all d internal states are equally frequent, and an ordered one, where one of them dominates. Between two inverse temperatures beta_min(d) < beta < d both are locally stable, and moving from one to the other takes exponentially long.
These two end points, where one of the two states loses its stability, are the **spinodal** temperatures. How large is the gap exactly there, and in windows around them that shrink with n? The question is posed in [1, end of Section 1.3].

## Previous best
For d >= 3, [1, Theorem 1.1]:
- gap at least a constant times n^{-c1} for fixed beta < beta_min(d), and at least a constant times n^{-c2} for fixed beta > d, with unspecified powers c1, c2;
- gap = exp(-(order n)) for fixed beta strictly between beta_min(d) and d;
- nothing at beta = beta_min(d) and beta = d.

Related models:
- d = 2, one continuous transition at beta = 2: gap of order 1 above the critical temperature, 1/n below it [2], n^{-1/2} at it [3].
- Classical mean-field Potts model (spins with q >= 3 colours, single-spin updates): at the lower spinodal the mixing time (time to come close to equilibrium) is of order n^{4/3} steps, in a window of width n^{-2/3} on the high-temperature side [5, Theorem 2]. With n updates per unit of time this is the exponent 1/3.
- Classical mean-field O(n)-models (n = number of spin components, N = number of spins) [6]: for the Ising model at a fixed temperature below the critical one and **at the critical magnetic field**, where one of two wells disappears, the gap is at least a constant times N^{-1/3} [6, Theorem 1 and Proposition 4.3].
  With several components: order 1/N below the critical temperature without field, and N^{-1/2} at the critical point [6, Theorems 2 and 3].

## Result
"Order" means upper and lower bounds with constants depending only on d, beta and, in the windows, tau. All statements hold for every d >= 3.
1. **Lower spinodal, with window.** For beta = beta_min(d) + tau n^{-2/3}, tau fixed, the limit of n^{1/3} · gap exists and equals Lam_d · e(-m_d tau) > 0. Here Lam_d and m_d are explicit (formulas in PROOF.md, 0.3) and e(mu) is the lowest eigenvalue of the operator -d²/ds² + (s²+mu)²/4 - s on the line. In particular the gap at beta_min(d) is of order n^{-1/3}.
2. **Upper spinodal.** At beta = d the gap is of order 1/n. The part of the dynamics that only sees the shape of the state (see below) is faster: its gap is of order n^{-1/3}. For beta = d + tau n^{-1/3} the upper bounds (constant)/n and (constant)·n^{-1/3} still hold.
3. **Fixed temperatures outside the interval.** For beta < beta_min(d) the gap is of order 1; for beta > d it is of order 1/n. This replaces the powers c1, c2 of [1].

## Idea of the proof
By symmetry the dynamics splits into three independent parts [1]: a random walk on **Young diagrams** (lists of d ordered numbers with sum n, which here record how unequally the internal states are occupied), a part that follows the direction of the ordered state, and a part not symmetric under exchange of particles. The last one always has a gap of at least order 1 [1].
- *One inequality for the first two parts.* A test function that decreases on average along the walk (a **Lyapunov function**) bounds the decay of matrix-valued observables too, not only of functions of the diagram.
- *Local estimates.* Near a stable state the walk is compared with a dynamics of independent particles, whose gap is known exactly. The ratio of the two rest states is a Gaussian factor, up to bounded factors.
- *At beta_min(d)* the longest row of the diagram alone satisfies a one-sided drift estimate, by convexity. The question becomes one-dimensional: a drift that vanishes quadratically plus noise of variance of order 1/n. It balances at distance n^{-1/3}, which gives time n^{1/3} and the operator above.
- *At beta = d* the disordered state itself loses stability, in d-1 dimensions at once. A function built from power sums handles this point, including, for even d, a direction in which the drift vanishes to higher order.
- *The factor 1/n* at beta >= d comes from the slow rotation of the direction of the ordered state.

## Scope and limits
- **Used as input, not proved here:** three theorems of [1]: Theorem 3.2(i) (the direction part decays at least at rate 1/n), Theorem 3.2(ii) (at least order 1 for the part not symmetric under exchange), Theorem 3.7 (which state has the lowest free energy; first proved in [4]). The model, the splitting and the rates of the walk are also from [1].
- **Known mechanism.** Exponent 1/3 at a point where a well disappears, the window 2/3, and the use of an auxiliary Schrödinger operator are not new: see [5] and [6]. At tau = 0 the operator in result 1 has the same form (a quartic plus a linear term) as the limiting operator in the proof of [6, Proposition 4.3]. The 1/n law from rotations is known for the classical models [6] and for d = 2 [2].
  In [6] the bound at the critical field is one-sided and without a window or a limit; the model there is classical.
- **New here, to our knowledge:** the results for the quantum model with d >= 3 at both points and outside the interval, the exact limit with window at beta_min(d) for the full generator, the inequality for matrix-valued observables, the comparison dynamics at the ordered state, and the treatment of beta = d, where the free energy starts with a cubic term in d-1 dimensions.
- **Open:** lower bounds at beta = d + tau n^{-1/3} for tau ≠ 0; the constants for beta >= d; the crossover from 1/n to exponentially small just below d; other rates than Metropolis.
- The limit in result 1 is approached slowly; corrections of relative order n^{-1/3} are expected (heuristic, not proved). Numerically, for d = 3 the limit is still far away at n <= 2000: the free energies of the two states at beta_min(3) differ by only 0.0019 per particle, so at n = 1000 about 99 per cent of the equilibrium weight still lies near the ordered state. There n^{1/3} · gap is 0.22 and falls with n (sim/chain.py), while the rate at which the longest row leaves a window around the degenerate point, which has the same limit, rises from 0.012 at n = 1000 to 0.048 at n = 10^5 (sim/first_row.py; limit 0.062).
- At beta = d the law n^{-1/3} for the walk on diagrams rests on the proof, not on the numbers: for d = 3 the exact gap is almost constant, about 0.127, for n = 400 to 2400. The slow mode is expected to take over only near n = 3·10^4 (heuristic).
- One public record, Zenodo 24699496 ("Critical crossover of the mean-field Heisenberg Davies gap", d = 2), was deleted on 18 December 2026 (HTTP 410). It could not be read, so we cannot say whether it overlaps.
- The question is posed as open in [1], so its authors may be working on it too.
- How far the sources were read: [1] main part and the proofs of Theorem 3.2, not the proof of Theorem 3.7; [3] introduction and the section on the critical point; [6] main theorems and the part on the critical field; [7] abstract, main theorems and related work (it treats lattice models with finite range and does not cover this model); [2] abstract and main theorem; [5] abstract and Theorems 1 to 4; [4] through [1].
- The proofs are by hand. The programs only check examples in floating point. Not peer reviewed.

## Files
- PROOF.md: complete proofs, constants, open points.
- sim/full_generator.py: the full generator for d = 3, n = 2 and 3, built from its definition; checks the rates of the walk and shows the gaps of the three parts (numpy, scipy, 1 second).
- sim/chain.py: gap of the walk on diagrams from the exact sparse matrix (3 seconds).
- sim/first_row.py: d = 3, longest row alone with averaged rates, n up to 10^5, against the limit of result 1 (12 seconds).
- sim/expansions.py: checks of Corollary 7 and Lemma 11 (4 seconds).

## References
[1] On the metastability of the mean-field interchange model for local dimension >= 3. Preprint, 2026. arXiv 2610.01987.
[2] Spectral gap of the Davies generator for the mean-field Heisenberg model. Preprint, 2026. arXiv 2607.21798.
[3] The complete phase diagram of detailed-balanced Gibbs samplers for the mean-field Heisenberg model. Preprint, 2026. arXiv 2610.06818.
[4] The free energy in a class of quantum spin systems and interchange processes. J. Math. Phys. 57, 073303 (2016).
[5] Glauber dynamics for the mean-field Potts model. J. Stat. Phys. 149, 432 (2012). arXiv 1204.4503.
[6] Spectral gap in mean-field O(n)-model. Commun. Math. Phys. (2020). arXiv 1909.12241.
[7] Slowdowns from phase coexistence for quasi-local quantum Gibbs samplers. Preprint, 2026. arXiv 2612.39095.
