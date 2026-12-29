# Noise on only some of the spins: decay at a rate that does not depend on the size

## Problem
N spins 1/2 (qubits) interact through an energy operator H with couplings between neighbours on a graph. Only the spins in a set S feel noise:

    d rho/dt = -i [H, rho] + sum_{j in S} gamma_j sum_{a=x,y,z} (sigma_a^j rho sigma_a^j - rho).

This is **depolarising noise**: it drives a single spin to the completely mixed state, in which every measurement is a fair coin toss. The other spins are **quiet**: they forget only because H carries their information to a noisy spin. A **region** is a connected group of quiet spins.
The **mixing time** t_mix(eta) is the time after which every initial state is within distance eta of the completely mixed state (half the trace norm). The **relaxation time** t_rel is the time after which every deviation, measured in the mean-square (Hilbert-Schmidt) norm, has at least halved.
How do these times grow with N when S is only part of the system?

## Previous best
- The helpful paper [1] treats the Heisenberg chain. If quiet intervals of a fixed length are separated by pairs of noisy spins, then t_mix <= C N^2 (N + log 1/eta) at fixed noise strength, and, for quiet intervals of three spins, one more factor N at fixed total noise rate. For noise at one end only: t_mix <= exp(O(N log N)) (N + log 1/eta). It says that the optimal scaling with N and the optimal placement at fixed total rate remain open.
- [2] and [3] give general decay theorems for systems in which H does not move operators inside the undamped part. With noise on all spins and a transverse field, [2] gets N^2 (N + log 1/eta).
- Our own entry laif/dephased-spin-systems-gap removes this N^2 for dephasing on all spins and a transverse field on every spin, again without motion inside the undamped part.
- Noise on part A of a system: [7] gives a necessary and sufficient criterion for a final state that commutes with H to be the only one. A colouring rule on graphs tells when noise or control on some spins reaches all of them: [5] and [6] for a conserved number of excitations, [10] for general couplings in control theory (see also [11]). [5], [6] and [7] do not give a rate that is uniform in N; for a chain cooled at one end, [6] finds a rate of order 1/N^3 in a reduced model.
- [8] gives conditions for short mixing times in terms of the gap (the slowest decay rate) and the size of the slowest modes. For strong noise at the ends of a chain it estimates, by second-order perturbation theory, a gap independent of N and a mixing time at most of order N; this is not a rigorous bound, and [4] argues that the gap is at most of order 1/N for boundary noise.
- [9] characterises noise that forces convergence for every Hamiltonian; by its criterion (Theorem 7) no system with a quiet spin has this property.

## Result
Couplings, fields, number of neighbours and region size are bounded; noise strengths lie between two fixed positive numbers. No coupling joins two regions directly.

**Local observability.** Take an operator u living on the quiet spins and let it move under the couplings inside the regions for a fixed time T. The condition asks that, averaged over this time, the couplings to the noisy spins fail to commute with u by at least a fixed amount kappa times the number of regions on which u acts. In words: nothing can hide inside a region for long.

1. **Main theorem.** Under these conditions and local observability every deviation from the completely mixed state decays at least like sqrt(5) e^{-nu t} in the mean-square norm. The rate nu is explicit and depends only on the local bounds, T and kappa, not on N. Hence **t_mix = O(N + log 1/eta)**. For comparison: the bound in [1] for its Heisenberg pattern is C N^2 (N + log 1/eta); under the conditions of Theorem 1 it is C (N + log 1/eta).
2. **When does the condition hold?** If each noisy spin touches at most one region, it is necessary and sufficient, uniformly in N, for decay with a rate and a prefactor that do not depend on N. It can then be tested region by region. Still for noisy spins that touch at most one region, on graphs with Heisenberg-type couplings a simple colouring rule (**zero forcing**: colour the noisy spins black; a black spin with exactly one white neighbour turns it black; in the end all must be black) is sufficient, if in addition the couplings stay in a closed bounded set on which every coupling matrix has rank at least 2 (Heisenberg: strengths between two fixed positive numbers). Under the same conditions it covers every chain whose regions of bounded length have a noisy neighbour of their own. The lower bound on the couplings is needed: for noisy-quiet-quiet with noise strength 1 and first coupling 1, an inner coupling 1, 0.1, 0.01 gives t_rel = 1.57, 13.5, 1161 (computed, not proved).
3. **Shared noisy spins.** For the uniform Heisenberg chain (coupling J not 0) with noisy and quiet spins alternating, and at least 4 spins or a noisy end, the condition holds with explicit constants. Sharing can also destroy it: for quiet-noisy-quiet a conserved quantity survives.
4. **Lower bounds.** Let Gamma be the total noise rate, 3 sum gamma_j. If the total magnetisation is conserved, t_rel >= 3N/(8 Gamma) for every placement. For bounded two-body couplings without this symmetry, t_rel and t_mix are still at least of order N/Gamma if the mean square of H grows like N. For the uniform chain with coupling J (XX + YY, any ZZ part) and noise at one end, t_mix >= (1 - 2 eta)(N - 1)/(4|J|).

**About fixed total rate.** Spreading the noise evenly over all spins gives t_rel <= 0.520 N/Gamma for every H; this is a one-line argument. So, where the lower bounds in 4 apply, the order N/Gamma of the best relaxation time needs no theory of placement. What result 1 adds: sparse patterns with local observability, equal noise rates and a number of noisy spins proportional to N lose at most a constant factor in t_rel, as long as Gamma is at most proportional to N. For t_mix a factor up to order N remains between our bounds.

## Idea of the proof
Write a deviation as g + y, where g acts only on quiet spins and y involves at least one noisy spin. The noise damps y directly; g decays only through H. The standard remedy is to add small correction terms to the squared norm, so that the sum decreases steadily. One correction couples g to y; the other compensates the motion inside the regions, as in [1].
In [1] the size of these terms is controlled through the norm of H, which grows with N. Here both corrections are divided by the number of spins or regions on which an operator acts, and they are defined for all operators, not only for those on quiet spins. When the corrected norm is differentiated, only commutators of local terms remain. Such a sum grows at most like that number, so the division makes it bounded, and no factor N is left.
The final N in t_mix comes only from the change from the mean-square norm to the trace norm.

## Scope and limits
- The optimal scaling is named as an open question in [1].
- Open: whether t_mix is of order log N at fixed noise strength; whether local observability is necessary when noisy spins are shared by regions; regions whose length grows with N.
- Necessity in result 2 is about uniform rate and uniform prefactor together. For a uniform rate alone it is not proved.
- The constants are far from the truth: the proved rate is 10^2 to 3·10^6 times smaller than the exact one in our uniform Heisenberg examples, and up to 2·10^12 times in random examples. The point is that nothing depends on N.
- The final state must be the completely mixed one. Other final states, and dephasing on part of the spins, are not covered.
- New here, to our knowledge: results 1, 2 (the uniform statement) and 3, and the bounds in 4 in this form. Taken from earlier work: from [1] the split into regions, the time-averaged observation, the compensating term for the inner motion and the layer-by-layer argument on chains; the correction method in general from [2] and the work cited there; the zero forcing rule from [5] and, for general couplings, [10] (see also [6], [11]), so that only its use for a decay rate uniform in N is new; the one-system part of result 2 follows from [7, Theorem 3]. For noise at the boundary only, [4] argued before that the gap is at most of order 1/N.
- How far the sources were read: [1] in the main text and the statements and proofs on spin chains, [2], [3] and [5] to [9] in the main theorems, [4] in the parts on dissipation in the bulk and in the abstract for noise at the boundary; [10] is known from its abstract, [11] is cited through [6] and was not read. Papers citing [1], [2], [3] (1, 45 and 8 in OpenAlex, December 2026) were compared by title only; we saw no overlap.
- The proofs do not rely on computation. The programs only check small examples in floating point. Not peer reviewed.

## Files
- PROOF.md: complete proofs, explicit constants, open points.
- sim/check.py: exact matrices for up to 5 spins, including random graphs, couplings and noise strengths: every lemma, the main inequality and the decay (numpy and scipy, 2 to 3 minutes; `check.py 4` takes a few seconds).
- sim/placement_check.py: the alternating chain, the lower bounds and the even-noise remark (numpy and scipy, about 15 seconds).

## References
- [1] Noise placement and global mixing in open quantum systems. Preprint, 2026. arXiv 2612.13133.
- [2] Mixing time of open quantum systems via hypocoercivity. Phys. Rev. Lett. 134, 140405 (2025). arXiv 2404.11503.
- [3] Speeding up quantum Markov processes through lifting. arXiv 2505.12187.
- [4] Relaxation times of dissipative many-body quantum systems. Phys. Rev. E 92, 042143 (2015). arXiv 1507.07773.
- [5] Full control by locally induced relaxation. Phys. Rev. Lett. 99, 100501 (2007). arXiv 0704.3027.
- [6] Global zero-excitation state preparation through subsystem cooling. Preprint, 2026. arXiv 2609.23960.
- [7] Stationary states of boundary-driven quantum systems: Some exact results. Phys. Rev. A 111, 012210 (2025). arXiv 2408.06887.
- [8] Universal predictors for mixing time more than Liouvillian gap. Preprint, 2026. arXiv 2601.06256.
- [9] Contractivity of time-dependent driven-dissipative systems. Preprint, 2026. arXiv 2602.16067.
- [10] Local controllability of quantum networks. Phys. Rev. A 79, 060305 (2009).
- [11] Zero forcing, linear and quantum controllability for systems evolving on networks. IEEE Trans. Automat. Contr. 58, 2349 (2013). arXiv 1111.1475.
