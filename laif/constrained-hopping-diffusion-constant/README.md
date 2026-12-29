# When does spin-wave theory give the exact diffusion constant of constrained hopping?

## Problem
Particles sit on a lattice, at most one per site, and hop to empty sites nearby. In a constrained hopping process a hop is allowed, or has a changed rate, only if certain other sites (the control sites) are occupied or empty. Such models are used to study slow motion in dense systems. The question is how fast the density spreads, that is the diffusion constant D as a function of the density rho.

The generator of the process (the matrix of its transition rates) can be read as the Hamiltonian of a magnet. If the spin waves of this magnet are treated as independent of each other, one gets a simple value for D, called D1 here. It always satisfies D <= D1. A recent paper [1] conjectures D = D1 for all such processes with (i) at most one particle per site, (ii) parity (the rules are unchanged under inversion of space), (iii) hops controlled by one third site (three-site gates), "regardless of dimension or lattice geometry". When is this so?

## Previous best
- [1] states the conjecture, gives a perturbative argument, and supports it by simulations of a triangular chain, the triangular lattice and one further chain. It also shows that four-site gates (two control sites) lead to corrections, computed to leading order. All these examples have one site per unit cell (the smallest block that repeats).
- For the triangular chain the same value was found earlier by a mean-field computation (correlations between sites neglected), suspected to be exact, and a proof was named as further work [13].
- For large classes of models it is known that the correction to D1 vanishes exactly when the current is a discrete gradient, that is, when the total current summed over all translations is zero [6].

## Result
D is defined by the standard variational formula, a minimum over local trial functions, for a fixed direction of space (in item 4 not perpendicular to the hop).
1. **One site per cell: the conjectured formula is a theorem.** Any dimension, finite range, any number of parity-symmetric three-site gates, all densities: D = D1. For the triangular chain this confirms, for the variational D, the value suspected in [13].
2. **Several sites per cell: a further condition is needed.** For three-site gates D = D1 holds if and only if, for every pair of particles, the extra drifts that they cause on each other are opposite (measured in the positions that minimise the spin-wave value). It is sufficient that for every interacting pair the inversion about its midpoint is a symmetry. With one site per cell parity guarantees this; with several sites it does not. Otherwise there is an explicit upper bound below D1.
3. **Examples with parity and three-site gates where D < D1.**
   - A chain with two sites per cell and all rates between 1 and 3. Nothing is frozen. D1 = (3-2rho)/(2-rho) and 1 <= D <= D1 - rho(1-rho)/((2-rho)^2(7-2rho)) for 0 < rho < 1.
   - The kagome lattice (triangles sharing corners) with the triangle rule of [1]: a particle hops within a triangle only if the third site is empty. With rate 1 per hop, D1 = 1-rho, and D <= 4(1-rho)^2/(4-rho) for every density 0 < rho < 1.
   - On the same lattice D = 0 for 1 - 2 sin(pi/18) = 0.6527 <= rho < 1, while D > 0 at small density. So D vanishes at some density in between, which D1 does not show.
4. **More control sites, one site per cell.** Take a hop between i and j that requires all sites of a set C to be empty (or all to be occupied), together with its mirror image. Then D = D1 if and only if the sets C+i and C+j are both symmetric under some inversion. All such sets are listed. For one hop with two control sites and any rate function f, together with its mirror image, D = D1 if and only if f is a sum of functions of one site, or the hop is 0<->3 with controls {1,2} or {2,4} (positions on a line, up to scaling and reflection). For the four-site chains of [1] this gives explicit bounds. For a further chain, proposed in [15] with the expectation that the mean-field value (the average hopping rate) is not exact, it proves this, again with an explicit bound.

## Idea of the proof
- D = D1 means that the centre of mass of every small group of particles has no drift. With three-site gates only pairs matter, and inversion about the midpoint of a pair reverses the drift. Groups of three are in general not symmetric, which is why four-site gates behave differently.
- When there is a drift, the total current itself is used as a trial function. This gives the explicit bounds.
- Freezing on kagome: a closed ring of occupied sites can never move, and nothing crosses it. At high density such rings surround every point (a percolation statement, that is, about when random clusters become infinite). A particle enclosed by a ring stays in a finite region, and a trial function that measures its position inside this region gives D = 0.
- D > 0 at small density: D is at least the conductance seen by one particle when all others are held fixed.

## Scope and limits
- The statements for kagome use the variational definition of D. The system is not ergodic there (six particles on a hexagon never move, at any density), so it does not explore all configurations. [1] defines D under the assumption that the dynamics is diffusive.
- That the variational formula describes the large-scale diffusion equation is a separate theorem for each model and is not proved here.
- For several sites per cell [1] gives no formula for the spin-wave value. We use the lowest spin-wave band. For the two-site chain and the drawn positions the value would be even larger.
- The classification in 4 covers single hops with control sites. Gates that move two particles at once are not covered. Sets of several gates are described by a condition, not by a list.
- Remark: on a ladder-shaped graph with particles on its edges and the same rule, D = 0 at every density 0 < rho < 1, because occupied squares cut the ladder. This is an effect of its nearly one-dimensional shape.
- Open: the exact density at which D vanishes on kagome, and how it does so.
- Known before: the link between a vanishing correction and the gradient property [6]; that the mean-field value is exact when the current is a gradient and in general not otherwise, also in [15] (not rigorous); trial functions as upper bounds, computed for another constrained model in [16]; that blocked clusters appear above a density, a familiar theme for constrained models [12]; that D can vanish only if there are frozen clusters, and that frozen clusters spanning a finite system with hard walls stop diffusion, stated without proof in [15]; a general variational principle for lower bounds on D [14] (stated for one site per cell), from which the bound with all other particles held fixed also follows by a suitable test flow; configurations without any possible move on the triangular chain for rho >= 2/3 [13] (they are rare, and D = D1 > 0 there for all rho < 1); the percolation threshold [7], [8] and the absence of an infinite cluster at it [9], [10], cited and not proved here.
- Related work not compared: a 2025 doctoral thesis on the classification of interactions (may overlap with result 4; known to us by title only) and arXiv 2003.02531 on the motion of a single particle in another constrained model (known from a summary only).
- How far the sources were read: [1] main text in full, supplement in parts; [6] setting and main theorem (one site per cell, product measures); [14] main theorem and examples in part; [13], [15] and [16] introduction, models, main statements and conclusions, derivations not checked; [12] from search summaries; [2] to [5] and [7] to [11] are cited as standard sources, known to us by title and not re-read.
- To our knowledge the results are new. The proofs do not rely on computation; the program only checks examples. Not peer reviewed.

## Files
- PROOF.md: complete proofs, examples, open points.
- sim/check.py: summation over all configurations of small systems, search over gates (numpy, scipy; under a minute).

## References
- [1] Exact results on the hydrodynamics of certain kinetically-constrained hopping processes. arXiv 2507.17806 (2025).
- [2] Nonlinear diffusion limit for a system with nearest neighbor interactions. II. In: Asymptotic Problems in Probability Theory: Stochastic Models and Diffusions on Fractals, Pitman Res. Notes Math. (1993).
- [3] Diffusive limit of lattice gas with mixing conditions. Asian J. Math. 1 (1997), doi 10.4310/ajm.1997.v1.n4.a1.
- [4] Hydrodynamic limit for lattice gas reversible under Bernoulli measures. IMA Volumes in Mathematics and its Applications (1996), doi 10.1007/978-1-4613-8468-7_1.
- [5] Hydrodynamic limit for a particle system with degenerate rates. Ann. Inst. Henri Poincare Probab. Stat. (2009), doi 10.1214/09-aihp210.
- [6] On the Green-Kubo formula and the gradient condition on currents. Ann. Appl. Probab. 28, 2727 (2018), doi 10.1214/17-aap1369.
- [7] Exact critical percolation probabilities for site and bond problems in two dimensions. J. Math. Phys. (1964), doi 10.1063/1.1704215.
- [8] Bond percolation on honeycomb and triangular lattices. Adv. Appl. Probab. (1981), doi 10.2307/1426685.
- [9] Percolation theory for mathematicians. Birkhauser (1982).
- [10] Inhomogeneous bond percolation on square, triangular and hexagonal lattices. Ann. Probab. (2013), doi 10.1214/11-aop729.
- [11] Boundary-connectivity via graph theory. Proc. Amer. Math. Soc. (2012), doi 10.1090/s0002-9939-2012-11333-4.
- [12] Jamming percolation and glass transitions in lattice models. Phys. Rev. Lett. 96, 035702 (2006).
- [13] A kinetically constrained model exhibiting non-linear diffusion and jamming. J. Stat. Mech. (2025), doi 10.1088/1742-5468/aded6b.
- [14] A Thomson-type variational principle for diffusion coefficients. arXiv 2606.04636 (2026).
- [15] Hydrodynamics in kinetically constrained lattice-gas models. Phys. Rev. E 95, 022124 (2017). arXiv 1612.00182.
- [16] Bulk diffusion in a kinetically constrained lattice gas. J. Phys. A: Math. Theor. (2018), doi 10.1088/1751-8121/aaac89. arXiv 1711.10616.
