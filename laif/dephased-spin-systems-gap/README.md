# How fast do interacting spins forget under dephasing? Bounds that do not depend on the size

## Problem
N spins 1/2 sit on the vertices of a graph G. They interact through an energy operator H (couplings between neighbours, fields on single spins). In addition each spin feels noise of strength gamma along the Z axis:

    d rho/dt = -i [H, rho] + gamma sum_i (Z_i rho Z_i - rho).

**Dephasing** is this noise: it wipes out superpositions of "up" and "down" but leaves the probabilities of up and down untouched. Only together with H does it drive the system to its final state, usually the completely mixed one.
The **spectral gap** is the smallest rate of exponential decay among all deviations from the final states. The **mixing time** t_mix(eps) is the time after which every initial state is within distance eps of its final state (trace norm).
How do the two depend on N?

## Previous best
- Transverse-field Ising and Heisenberg chains with field: t_mix = O(N^2 (N + log 1/eps)) at fixed field and noise [1]. The decay rate proved in [1], and for Ising in [2], is of order 1/N^2.
- General scheme: a certain bound on the double commutator with H implies decay with a bounded prefactor [3, Theorem 2.17]. The bound was verified there for some examples, among them a random walk on a chain [3, Section 4.2] and a class of quantum semigroups on an enlarged system [3, Theorem 4.11]; for which symmetric Markov chains it holds with constants good enough for an optimal speed-up is asked there as an open question.
- XX and XXZ chains, where the total magnetisation is conserved: for strong noise, second-order perturbation theory gives a Heisenberg matrix, which is the generator of the symmetric exclusion process (particles hopping to empty neighbours), and the gap 2 pi^2/(gamma L^2) at J = 1 [4], in leading order already in [5] according to [4]. For general noise the 1/L^2 law was supported by numerics and by the diffusive picture. For one particle on a periodic XX chain, [4] cites a rigorous solution (Phys. Rev. E 71, 214302 (2005); J. Stat. Phys. 121, 463 (2005)), which we have not read. For interacting chains and all sectors we found no proof in [4].
- A related recent preprint [7] treats a Heisenberg chain with depolarising noise on some of the sites only. For a repeating noise pattern its mixing-time bound is of order N^2 (N + log 1/eps).

## Result
Couplings and fields are bounded, every vertex has at most d neighbours. All constants are explicit and depend only on these bounds, d and gamma, not on N.
1. **Transverse field.** If every site has a transverse field of strength at least h > 0, then for any XYZ couplings and any Z-fields, also random, and for every gamma > 0, the gap is bounded below independently of N. Hence **t_mix = O(N + log 1/eps)**.
2. **Conserved magnetisation (XXZ couplings, any Z-fields).** Let G be connected and J_min <= |J_e| <= J_max on every edge, with fixed J_min > 0. In every sector with 1 <= k <= N-1 up spins the gap is of order lambda_1(G), the smallest non-zero eigenvalue of the graph Laplacian; on a chain this is 1/N^2. With a = 8 J^2 lambda_1(G) for equal hopping J: lower bound a/(constant), upper bound 2 gamma - sqrt(4 gamma^2 - a) <= a/(2 gamma) if a < 4 gamma^2, and a/gamma for every a.
   The square-root expression is formula (8) of [4] for the XX chain in the one-particle sector, an approximation there that becomes exact for long chains. Here it is a proved upper bound for all interactions, fields, graphs and sectors.
3. **Strong noise.** In case 2 the gap is a/(4 gamma) (1 + O(1/gamma)), with an error term uniform in N.
4. **XYZ couplings without transverse field.** If G is connected and | |Jx| - |Jy| | >= m > 0 on every edge, the gap in each of the two parity sectors is bounded below independently of N. The 1/N^2 law is thus special to conserved magnetisation.

## Idea of the proof
The diagonal part of rho evolves like a classical jump process: H flips one or two spins, and the noise turns these flips into random moves. Let A be the generator of this process, with gap a. The scheme of [3] needs a bound on the double commutator of H with a diagonal operator f by A f and sqrt(A) f.
The usual estimate uses the norm of H, which grows with N. Here the double commutator is split into pairs of flips. Pairs far apart commute, so their contributions are positive and add up to at most the norm of A f. Each flip has only boundedly many close partners, which cost a local constant times the norm of sqrt(A) f. So no factor N appears.
For the upper bound one uses that H is real: the eigenvalue problem then reduces to a symmetric matrix that depends on the eigenvalue, and a sign change shows that a real eigenvalue exists.
In case 1 the gap a is at least 4 h^2 [1]; in case 2 it equals the one-particle value by the theorem on the exclusion process [6].

## Scope and limits
- "Independent of N" needs a bounded number of neighbours and, in case 1, a field on every site. The square-root bound needs real H, the bounds for every a also equal noise on all sites.
- The bounds are not tight in the constants. In our examples the lower bound is 3 to 210 times below the exact gap, and for special couplings by a factor above 10^4.
- For couplings weak against the relaxation of a single spin, perturbation theory around independent spins probably covers part of case 1; we found no source that states this for dephasing. The point here is couplings of any fixed size and every gamma > 0.
- Open: whether the mixing time in case 1 is of order log N; the best constant in the upper bound for 4 gamma^2 <= a < 8 gamma^2 (a/(2 gamma) is false there, by an example with two spins in PROOF.md); higher spins and other kinds of local noise.
- New here, to our knowledge: the double-commutator bound for spin Hamiltonians with on-site dephasing, with local constants, results 1, 2 and 4 with explicit constants, and the uniform error term in 3. Taken from earlier work: the general scheme [3], a >= 4 h^2 [1], the exclusion process as strong-noise limit and the leading gap [4], [5], the gap of the exclusion process [6].
- One withdrawn public record, Zenodo 24701613, has a related title ("Uniform finite-dephasing gaps and linear interface relaxation in constrained spin chains"). It could not be read, so we cannot say whether it overlaps.
- How far the sources were read: [1], [2], [3] in the main theorems and the relevant examples, [4] in the sections on bulk dephasing, [6] in the main theorem and its corollary for the exclusion process; [5] is cited through [4].
- Papers citing [2] and [3] (12 and 8 in OpenAlex, December 2026) were compared by title only; we saw no overlap there.
- The proofs are by hand. The programs only check examples in floating point. Not peer reviewed.

## Files
- PROOF.md: complete proofs, explicit constants, open points.
- sim/check.py: exact matrices for up to 5 spins (7 in a sector): the main lemma, both bounds on the gap, the decay with its prefactor (numpy and scipy, about 10 seconds).
- sim/sector_check.py: written separately; random graphs, couplings and fields in every magnetisation sector, and the comparison with formula (8) of [4] (numpy, about 40 seconds).

## References
[1] Mixing time of open quantum systems via hypocoercivity. Phys. Rev. Lett. 134, 140405 (2025). arXiv 2404.11503.
[2] Quantum space-time Poincaré inequality for Lindblad dynamics. arXiv 2406.09115.
[3] Speeding up quantum Markov processes through lifting. arXiv 2505.12187.
[4] Relaxation times of dissipative many-body quantum systems. Phys. Rev. E 92, 042143 (2015). arXiv 1507.07773.
[5] Algebraic versus exponential decoherence in dissipative many-particle systems. Phys. Rev. Lett. 111, 150403 (2013). arXiv 1304.6890.
[6] Proof of Aldous' spectral gap conjecture. J. Amer. Math. Soc. 23, 831 (2010). arXiv 0906.1238.
[7] Noise placement and global mixing in open quantum systems. Preprint, 2026. arXiv 2612.13133.
