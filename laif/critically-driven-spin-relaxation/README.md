# How slowly does a critically driven collective spin relax?

## Problem
N = 2S two-level atoms that interact with light only as a group behave like one large spin of length S; S_x, S_y, S_z are the spin components. A laser drives the spin with strength w (energy H = w S_x), and the atoms emit light together. The emission is described by a **jump operator**, the operator applied to the state whenever a light quantum leaves; here it is S^(-1/2) S^-, which lowers the spin by one unit. This model of cooperative resonance fluorescence is also known as a "boundary time crystal" [8].

At the **critical drive** w = 1 the behaviour changes: for w < 1 the spin settles quickly, for w > 1 it keeps oscillating for a long time. How long does it take at w = 1, and what does the **stationary state** (the state that no longer changes) look like? Two standard measures are used:
- the **mixing time**: the time after which every initial state is within a fixed small distance of the stationary state, in the **trace norm** (the sum of the absolute eigenvalues of the difference, which bounds the error of every measurement);
- the **gap**: the smallest decay rate among the eigenvalues of the generator of the time evolution, apart from the eigenvalue 0 of the stationary state.

## Previous best
- The stationary state is known exactly since 1979 [1].
- Critical slowing down was described in 1978 [3]: below the critical drive the relaxation time grows like (distance to the critical drive)^(-1/2).
- The size of the critical window, |w - 1| of order S^(-2/3), the normalisation constant and mean values of the spin in the stationary state were derived in 2024 by non-rigorous arguments and checked numerically [2].
- For fixed w > 1 an unrefereed public record [4] claims a proof that the gap is of order 1/S, with a computed constant. It leaves out the critical point.
- We found no proved bound on the gap or the mixing time at the critical drive.

## Result
c and C are positive constants that do not depend on S. The critical window is w = 1 + delta S^(-2/3) with delta fixed.
1. **Two-sided bounds on relaxation.** In the critical window the mixing time (for a small enough fixed distance) is at least c S^(1/3). For delta > -3/8, which includes w = 1, it is at most C S log S (S >= 2), and the gap is at least c/S. For delta <= -3/8 (S large enough that w > 0) we have the weaker bound c S^(-7/3) for the gap.
2. **The stationary state.** The scaling is known non-rigorously ([2] and earlier work); here the limit law and the trace-norm convergence are proved. In the critical window S_z/S^(2/3) has a limit law with an explicit density, and the whole stationary state, suitably rescaled, converges in trace norm. The density falls off only like 1/P^2. So the typical size of S_z/S is S^(-1/3), while its root mean square is much larger, of order S^(-1/6); at w = 1 it is 0.634 S^(-1/6) to leading order.
3. **A limit equation for S_z at w = 1.** On the time scale S^(1/3) the variable P = S_z/S^(2/3) has the following limit, for initial states bounded by a fixed multiple of the stationary state: every limit law satisfies the equation of a one-dimensional diffusion (Brownian motion with a drift) with drift P^2/2, which leaves at plus infinity and returns at minus infinity. We do not prove that this equation determines the law uniquely. The smallest real part of its nonzero eigenvalues (with integrable eigenfunctions) is mu_1/4 = 0.535 (mu_1 = 2.1407 is the lowest eigenvalue of an explicit differential equation, computed numerically). Exact meaning: for one particular function of S_z and for special initial states, the mean value at time t S^(1/3) converges, as S grows, to a nonzero constant times exp(-lambda_1 t), where lambda_1 has real part mu_1/4. Consequently no bound of the form M exp(-gamma S^(-1/3) t) with gamma > mu_1/4 and a fixed M can hold for all initial states along a sequence S -> infinity.

## Idea of the proof
The stationary state is built from the inverse of one triangular matrix, whose entries are explicit products. This gives the limit law.

For the lower bound on the mixing time, an exact identity shows how a function of S_z changes in time. For suitable functions this change is at most of order S^(-1/3), uniformly in time, while the function still has to move by a fixed amount.

For the gap we show that each observable (a measurable quantity) loses variance at a rate of at least c/S. A change of variables turns this into a simple inequality, except on the powers of the lowering operator S^-. There an exact formula leads to a classical Markov chain (a random walk on the numbers 0 to 2S), and Harris' theorem [6] shows that this chain forgets its start at a rate independent of S.

## Scope and limits
- **Open:** the true power of the mixing time, which lies between S^(1/3) and S log S. We have no upper bound on the gap. In particular we do not prove that the gap is of order S^(-1/3), and mu_1/4 is not shown to be a limit of eigenvalues of the spin system.
- The method of the gap bound cannot give more than order 1/S: the observable S_x loses variance at first only at that rate.
- PROOF.md ends with a heuristic outlook on the true power; it is not a result.
- The order S^(1/3) is not a surprise: it follows informally from [2] and [3]. New is the proof as a lower bound.
- The density of the limit law is of a type known since 1965 [5]. The one-dimensional diffusion is also a standard object (noisy saddle-node; quadratic integrate-and-fire model of a neuron). The decay rates in [9] belong to the case in which the variable is removed at plus infinity; here it returns at minus infinity, which gives other, complex eigenvalues. We found no source for these, but they may be known in one of these fields.
- How far the sources were read: [2] in the sections on this model; [3] in the passages on the critical point; [4] in most of its spectral part and the start of its main proof; [1], [5], [6] are cited as standard sources and were not read for this work; [8] is known to us from summaries; [9] in the setting and the part on the spectrum.
- Related work not read: [7], on observables and moments in this model (1980). It may contain statements on the stationary state at finite S. For the stationary state, "new" is meant with this limit.
- To our knowledge the results are new. The proofs do not rely on computation; the programs only check examples in floating point. Not peer reviewed.

## Files
- PROOF.md: complete proofs, numerical checks, open points, outlook.
- sim/check.py: the identity for functions of S_z, and the constants of the stationary state.
- sim/limit.py: the numbers mu_n, and the heuristic value in the outlook.
- sim/finite.py: exact eigenvalues at finite S (sizes as arguments, for example 25 50 100).
- sim/poincare.py: the inequality behind the gap bound, the Markov chain and the comparison constant.

(numpy and scipy, less than one minute in total)

## References
- [1] Exact steady-state density operator for a collective atomic system in an external field. Phys. Lett. A (1979). doi:10.1016/0375-9601(79)90003-3.
- [2] Critical steady states of all-to-all squeezed and driven superradiance: An analytic approach. Phys. Rev. A 109, 013709 (2024).
- [3] Non-equilibrium phase transitions in cooperative atomic systems. Prog. Theor. Phys. Suppl. 64, 307 (1978).
- [4] Half-trace criterion and spin-visible 1/N spectrum of the driven collective spin. Physics Commons, submission 7144 (2026), unrefereed public record: https://github.com/OpenRSI-Foundation/physics-commons/issues/7144.
- [5] Green's functions for a particle in a one-dimensional random potential. Phys. Rev. 139, A104 (1965).
- [6] Yet another look at Harris' ergodic theorem for Markov chains. Seminar on Stochastic Analysis, Random Fields and Applications VI (2011).
- [7] Observables and moments of cooperative resonance fluorescence. Phys. Rev. A 22, 1179 (1980).
- [8] Boundary time crystals. Phys. Rev. Lett. 121, 035301 (2018). arXiv 1708.05014.
- [9] Reaction rates and the noisy saddle-node bifurcation: Renormalization group for barrier crossing. Phys. Rev. Research 3, 013156 (2021). arXiv 1902.07382.
