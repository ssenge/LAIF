# How large can a scattering wave become?

## Problem
A particle of mass M and momentum k hits a potential V. The scattering state psi is the wave that consists of the incoming plane wave exp(ikx) of height 1 and an outgoing wave. Near a resonance (a long-lived, almost bound state) it can become very large inside the potential.

A recent paper [1] needs a bound on |psi| to estimate errors in computed cross sections. It conjectures: if |V| <= V0 and V = 0 for |x| >= R0, then |psi| <= B with a constant B that depends on V0, R0, the momentum and the mass, but on no other detail of V. The paper states that in three dimensions this is "neither proven nor refuted". The statement does not specify whether V is real or complex; an earlier lemma of the paper on bounded eigenstates is stated for real V.

We use nu = 2M V0 R0^2 (strength) and kappa = k R0 (momentum), both without units, with hbar = 1. B(kappa,nu) is the largest |psi| over all real potentials of the class.

## Previous best
- **The conjecture for real V follows from known work.** A bound of 2019 on the resolvent (the operator that gives the response of the system to a source) [2] holds uniformly for real bounded potentials of bounded support at high energy. Regarding the support as part of a larger ball turns every fixed momentum k > 0 into that case.
- The compactness method used here (from a sequence of potentials with ever larger waves one extracts a limit that cannot exist) is also known. It was used in 1986/87 to show that the smallest resonance width is attained and positive in classes of potentials [3], [4], in [4] for V >= 0.
- [1] proves the bound in one dimension and quotes one for weak potentials in the s-wave.

## Result
In three dimensions, for real V unless stated otherwise:
1. **Exact powers at low energy.** For fixed nu and k -> 0:
   - nu < pi^2/4: B stays bounded;
   - pi^2/4 <= nu < pi^2: B grows exactly like 1/k;
   - pi^2 <= nu < x_0^2: B grows exactly like 1/k^2. Here x_0 is the smallest positive root of tan x = tanh x (computed: x_0^2 = 15.418).

   "Exactly like" means between two constant multiples. The constants depend on nu and blow up when nu approaches pi^2/4 or pi^2 from below. For spherically symmetric V the power is known for every nu >= pi^2/4: it is l+1, where l is the largest number with z_l^2 <= nu, z_0 = pi/2, and z_l is the first positive zero of the spherical Bessel function j_(l-1).
2. **High-energy limit.** For fixed nu and k -> infinity, B tends to 1 + nu/pi, and to 1 + nu/2 if complex V are allowed. For each single potential the largest |psi| tends to 1. So the limit and the supremum over the class do not commute: the worst potential changes with the energy.
3. **Complex potentials.** At every k > 0 the conjecture fails for complex V once nu is large enough. It holds if nu < 2, if kappa > 2 nu, or if V only absorbs (imaginary part never positive).
4. **Unbounded potentials.** Replace the bound on |V| by a bound V0 on the L^p norm, (integral of |V|^p)^(1/p). Then a uniform bound exists for every p > 3/2, and it fails for every p <= 3/2, however small V0 is.

An explicit bound for all energies is included for completeness; a 1990 paper on resonance widths [7], which we could not read, may contain a comparable one.

## Idea of the proof
- For 1: if B grows, the rescaled waves converge to a state at energy zero. The first multipole of that state (its leading angular dependence at large distance) fixes the power, by conservation of probability. Which multipoles are possible for a given nu is an eigenvalue problem in the ball. Square wells tuned to a resonance give the matching lower bound.
- For 2: at high energy one scattering event dominates. The best real potential follows the sign of the interfering wave, and the mean of |cos| is 2/pi.
- For 3: a complex square well can emit a wave without any incoming wave.
- For 4: a potential close to 1/r^2 divided by a logarithm raises the wave at the origin as much as one likes and leaves the s-wave outside unchanged.

## Scope and limits
- Open: the exact low-energy power for all real potentials when nu >= x_0^2; the correct growth of ln B with nu for real potentials (between the powers 1/2 and 2/3 at kappa <= 1); the smallest nu at which complex potentials fail; high energies in four and more dimensions.
- PROOF.md also treats other dimensions, potentials with a tail, and lower bounds at intermediate energies.
- The proofs quote standard theorems (unique continuation, absence of positive eigenvalues). Numbers named "computed" are floating-point values and are not used in a proof.
- How far the sources were read: [1] in the sections on the conjecture; [2] theorems and set-up, not the proofs; [4] theorem level; [5] and [6] introduction and theorems, not the proofs: their resolvent bounds for potentials treat a fixed range of positive energies ([6] adds a high-frequency bound for a wave-speed operator); neither states the limits in 1 and 2; [3] only through summaries or quotations; [7] only its abstract. The works listed in OpenAlex as citing [1], [2], [3], [4] and [7] were checked by title, and a few of the closest by abstract where one was available; none of them states 1 or 2 there.
- To our knowledge the low-energy powers with their thresholds (1) and the high-energy limit (2) are new; the proof of (2) is a short application of the Born approximation. Not peer reviewed.

## Files
- PROOF.md: complete proofs, the explicit bound, open points.
- sim/check.py: numerical checks of formulas, constants and examples (numpy, scipy, mpmath; about ten seconds).

## References

- [1] Stable minimum principles for scattering states. J. Phys. A 59, 375202 (2026). arXiv 2605.17139.
- [2] Semiclassical resolvent estimates for bounded potentials. Pure Appl. Anal. 1, 1 (2019). arXiv 1803.02450.
- [3] Potentials producing maximally sharp resonances. Trans. Amer. Math. Soc. 293, 723 (1986).
- [4] Maximally resonant potentials subject to p-norm constraints. Pacific J. Math. 129, 357 (1987).
- [5] Semiclassical resolvent bound for compactly supported L-infinity potentials. J. Spectr. Theory 10, 651 (2020), arXiv 1802.09008.
- [6] Semiclassical resolvent bounds for compactly supported radial potentials. J. Funct. Anal. 284, 109835 (2023), arXiv 2112.15133.
- [7] Lower bounds for resonance widths in potential and obstacle scattering. Commun. Math. Phys. 128, 263 (1990).
