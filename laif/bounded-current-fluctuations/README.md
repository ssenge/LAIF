# How noisy can a current be? A sharp condition for an upper bound

## Problem
Two reservoirs of particles are connected by a channel, for example a wire or a narrow pore. Particles flow from the fuller to the emptier side, and the number that has passed fluctuates. Let J be the mean current, Var the variance of the number of transferred particles per unit time, and A the driving force (the affinity: the difference of chemical potential divided by temperature).

A recent paper [1] conjectures, for one-dimensional driven transport systems, that the fluctuations are never larger than
   Var <= J coth(A/2)
and names repulsion between the particles as the origin of the bound. Equality holds when particles are simply exchanged at two constant rates. For which systems is the bound true, and does it extend from the variance to the whole distribution of the current?

## Previous best
- [1] states the conjecture and proves the variance bound for free fermions moving without collisions, and for the symmetric exclusion process (particles hopping on a chain, at most one per site) for every length and all boundary rates. Charged particles are studied numerically.
- For the exclusion chain the full current statistics is known exactly at every finite length [5]. It depends on l and the two densities only through one combined variable, om = rho_a(1-rho_b)(e^l-1) + rho_b(1-rho_a)(e^-l-1), where rho_a and rho_b are the densities of the left and right reservoir: seen to third order in [4], proved in [5], which also points to an earlier remark.

## Result
"All cumulants" below means an inequality for the generating function mu(l) = lim (1/t) log <e^(l Z_t)>, Z_t = number transferred, for every real l. It is stronger than the variance bound.
1. **Sharp condition for diffusive systems.** On large scales a diffusive system is described by its diffusivity D(rho) and its mobility sigma(rho), the strength of the current noise, where rho is the density. We assume no bulk field, that is, no force acting inside the channel, and take sigma continuously differentiable. In this class the conjectured variance bound holds for all pairs of reservoir densities **if and only if |sigma'(rho)| <= 2 D(rho) for all rho**. If the condition fails at some density inside the allowed range, the bound fails for all close pairs of densities around it. Equality occurs exactly in the two extreme cases that behave like independent particles or independent holes.
2. **All cumulants.** Under the same condition mu is at most the generating function of the constant-rate exchange with the same J and A. This is proved for the static formula (additivity principle), in which only density profiles constant in time compete. If in addition D sigma'' <= D' sigma' and the densities are bounded, it is also proved for the full space-time formula, in which the profiles may change in time.
3. **Exclusion on any network.** For the symmetric exclusion process (equal hopping rates in both directions of each edge) on any finite connected graph between two reservoirs, each with one density, with arbitrary edge rates and arbitrary coupling strengths of the sites to the two reservoirs, the bound holds for all cumulants. It is strict: mu(l) is smaller than the generating function of the constant-rate exchange in 2 whenever om is not 0, and the variance is smaller than J coth(A/2) when the densities differ. The same holds for partial exclusion, where a site can hold several particles up to a fixed number.
4. **A condition is needed.** In the symmetric inclusion process particles attract each other. There the variance is larger than J coth(A/2) on every finite connected graph, with arbitrary symmetric edge rates and arbitrary coupling strengths of the sites to the two reservoirs, whenever the two densities differ. One site is enough: with unit rates and reservoir densities r and 0 the bound is r/2, the variance r/2 + r^2/4. [1] names repulsion between the particles as the origin of its bound; here the particles attract. The condition in 1 makes "repulsive" precise for diffusive systems.
5. **Free fermions.** With reservoirs at equal temperature the bound of [1] extends to all cumulants, in one line from a known formula [11].

## Idea of the proof
- For 1: as the upper density moves, the difference of the two sides grows as long as sigma lies between two explicit values, and the condition says exactly that.
- For 2: the generating function is a maximum over density profiles. We choose a test function that reacts to the profile, step by step, using the constant-rate solution as a guide. The slope of the profile then cancels, and an exact identity shows the sign.
- For 3: for reservoirs with densities 1 and 0 the number of transferred particles is a sum of independent yes/no variables (a consequence of the theory of negative dependence [6]). So the generating function is concave in the combined variable and lies below its tangent.
- For 4: an exact formula for the variance minus the bound, written with the harmonic function of the network (at each site, the probability that a random walker starting there reaches the left reservoir first). For attracting particles no term is negative and one is positive.

## Scope and limits
- Open: the full space-time formula for all l without the extra condition in 2; all cumulants for the inclusion process; other finite chains under a microscopic form of the condition in 1; systems with a bulk field or long-range forces, such as the charged particles of [1]. The conjecture of [1] as a general statement is therefore not settled.
- Results 1 and 2 are about the large-scale formulas. That a given microscopic model follows them is a separate theorem for each model and is not proved here.
- Taken from earlier work: the variance formula and the static formula [2], the exactness of the static formula under the extra condition [3], the variance of the exclusion chain [4] and its combined variable [4], [5], the tools from negative dependence [6], [7], [8], duality [9], [10], the formula for fermions [11].
- How far the sources were read: [1] in full; [5] at the level of its theorems and main proofs; [2] to [4] and [6] to [11] are cited as standard sources and were not re-read.
- To our knowledge the results are new. The proofs do not rely on computation; the program only checks examples. Not peer reviewed.

## Files
- PROOF.md: complete proofs, examples, open points.
- sim/check.py: symbolic check of two identities, exact small systems on random graphs, examples (numpy, scipy, sympy; a few seconds).

## References
- [1] Upper bounded current fluctuations in one-dimensional driven transport systems. Phys. Rev. E (2025), doi 10.1103/rzym-ll9r. arXiv 2412.14293.
- [2] Current fluctuations in nonequilibrium diffusive systems: an additivity principle. Phys. Rev. Lett. 92, 180601 (2004).
- [3] Non equilibrium current fluctuations in stochastic lattice gases. J. Stat. Phys. 123, 237 (2006).
- [4] Current fluctuations in the one-dimensional symmetric exclusion process with open boundaries. J. Stat. Phys. 115, 717 (2004).
- [5] Exact current statistics of the open symmetric exclusion process at finite size from an inhomogeneous T-Q relation. Preprint (2026), Zenodo 25262404.
- [6] Negative dependence and the geometry of polynomials. J. Amer. Math. Soc. 22, 521 (2009).
- [7] Distributional limits for the symmetric exclusion process. Stochastic Process. Appl. 119, 1 (2009).
- [8] A limit theorem for particle current in the symmetric exclusion process. Electron. Commun. Probab. 15 (2010).
- [9] Duality and hidden symmetries in interacting particle systems. J. Stat. Phys. 135, 25 (2009).
- [10] Correlation inequalities for interacting particle systems with duality. J. Stat. Phys. (2010), doi 10.1007/s10955-010-0055-0.
- [11] Electron counting statistics and coherent states of electric current. J. Math. Phys. 37, 4845 (1996).
