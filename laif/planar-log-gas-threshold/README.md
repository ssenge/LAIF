# Planar log-gas: how long does the centre of mass decide the relaxation?

## Problem
Take n >= 2 particles in the plane with density proportional to exp(-n sum |z_i|^2) prod_{i<j} |z_i - z_j|^a, a > 0. For a = 2 these are the eigenvalues of a complex Gaussian random matrix (the Ginibre gas).
How fast does the natural diffusion relax, seen through functions that do not depend on the labels of the particles? The rate is the best constant in the Poincaré inequality
Var(f) <= C E|grad f|^2 for symmetric f. The centre of mass always gives C >= 1/(2n). When is this the true value?

## Previous best
- a = 2: C = 1/(2n) for every n [1], obtained independently in [3]. 0 < a <= 2: also C = 1/(2n) for every n [2].
- The known method uses holomorphic functions and stops at a = 2: beyond it the collisions of particles enter with the wrong sign, as noted in [4], where related Poincaré inequalities are proved for a <= 2.
- a > 2: some finite C exists for each n [2], with no value. The case of general a is named as an open problem in [1] (Problem 1.15).

## Result
1. Two particles: C = 1/(4 min(1, s)) with s = (sqrt(a^2+16) - a)/2. So the centre of mass decides exactly up to a = 3, not only up to 2. In dimension d >= 2 the same holds up to a = d+1.
2. Every n: nothing special happens at a = 2. The centre of mass still decides for a <= 2 + 4/(n(n-1)^2) if n >= 5, for a <= 2.1 if n = 4, and for a <= 2.226 if n = 3.
3. Every n: for a >= 255 it never decides, whatever n is. For small n the bound 2n(n-1) is better; for n = 3 it does not decide for any a >= 3.54, and for n = 4, 5, 6 it does not decide at a = 4 (these two statements are computer-assisted: exact rational integrals, and interval arithmetic for n = 3).
4. Wherever the centre of mass fails, the best constant K in Ent(f^2) <= K E|grad f|^2 for symmetric f, Ent(g) = E[g log g] - E[g] log E[g], is also strictly larger than the centre-of-mass value 1/n, and it grows at least linearly in a for fixed n.

## Idea of the proof
The confinement is quadratic and the interaction is homogeneous, so the question reduces to the first eigenvalue of a weighted sphere.
- Staying optimal: at a = 2 the energy is a sum of two Landau Hamiltonians, one for f and one for its complex conjugate. Comparing the lowest levels of the two gives an explicit reserve in the gap,
  and changing the exponent a costs an explicit amount.
- Failing, small n: test functions built from the phase of the Vandermonde product, whose energy is known exactly for every a; for n = 3 to 6 at smaller a, symmetric holomorphic polynomials.
- Failing, all n: for large a two particles are rarely closer than a constant times sqrt(a/n). A bump of that size then sees at most one particle, and rotation invariance shows that it is
  empty for a fixed share of the time. Its fluctuations are therefore too large for the centre-of-mass constant.

## Scope and limits
- For n >= 3 the exact switch point is open; for n = 3 the interval between 2.226 and 3.54 is not decided. A numerical calculation, which is not a proof, gives about 3.07 there.
- The proved range above a = 2 shrinks with n. Whether some a > 2 works for all n is open. It is also not shown for n >= 3 that there is only one switch point.
- The number 255 is not optimised. We conjecture that the switch point tends to 4 for large n; this is based on a heuristic expansion.
- For the logarithmic Sobolev constant only lower bounds are given.
- Computer-assisted parts: n = 3 for 3.54 <= a < 12 (exact rational integrals and interval arithmetic) and n = 4, 5, 6 at a = 4 (exact expansions). The other proofs are by hand. Not peer reviewed.
- To our knowledge the results are new. A preprint "Uniform spectral gaps for logarithmic divisor gases", announced in [5], could not be located and is not compared here. [4], [5] and [6] were read in part.

## Files
- PROOF.md: complete proofs. There the weight is exp(-sum |z_i|^2), so constants are n times larger.
- sim/exact.py, sim/intervals.py: the exact values and enclosures used in the computer-assisted parts (mpmath is needed; intervals.py uses exact.py).
- sim/gapcheck.py: exact check of the level identities for n = 3, 4 (uses exact.py).
- sim/n3.py: numerical eigenvalues for n = 3, floating point (numpy and scipy are needed).
- sim/check_independent.py: a separately written check of the exact values, the enclosures and the constants, with floating-point tests of the other statements (numpy, scipy, mpmath).

## References
[1] An optimal Poincaré inequality for the complex Ginibre log-gas. arXiv 2608.19358, 2026.
[2] Uniform logarithmic Sobolev inequalities for the 2D Coulomb gas at the diffusive temperature scale. arXiv 2608.24863, 2026.
[3] Spectral gap for unlabelled Ginibre interacting Brownian motion. arXiv 2608.17437, 2026.
[4] Existence of a fluid phase for the two-dimensional one-component plasma. arXiv 2611.17174, 2026.

Related work:
[5] Spectral gaps for mean-field Coulomb gases. arXiv 2608.21215, 2026. Mainly dimension d >= 3; an appendix treats the plane at weak coupling, with a lower bound that is not explicit. The centre of mass is the standard test function for the upper bound on the gap and is used there as well.
[6] From one particle to N particles: uniform transport-information and log-Sobolev inequalities for Coulomb gases on the torus. arXiv 2610.35350, 2026. Small total charge, explicit constants that are not sharp.
