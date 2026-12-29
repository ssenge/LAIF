# One quantum particle against N-1 classical ones: the exact optimum

## Problem
N distant sites each hold one bit. Either all bits are 0, or exactly one of them is 1. A few particles are sent past the sites, each site may act on what passes it, and a decoder then has to say which case holds.

A classical particle visits one site. N-1 classical particles always leave one site unseen, and this limits their success probability: if the N+1 possible inputs are equally likely, it is at most N/(N+1). This is the fingerprinting inequality. A single quantum particle can be in a superposition of all N paths and violates it. By how much at best, and does it help if the particle has an internal degree of freedom of dimension d, such as polarisation?

## Previous best
- [1] proves that with the same unitary operation at every site the largest violation is 1/((N+1)(N^2-3N+1)) for N > 3, reached with d = 2. It conjectures, with numerical support, that no strategy with one particle does better. It also finds numerically that for d = 1 unequal path weights together with unequal phases do better than equal weights. Its bound for general second-order interference (any theory in which only pairs of paths interfere) limits the violation to 2/((N+1)(N-1)(N-2)). Several particles are named there as a direction for future work.
- [2] studies the case d = 1, where the sites can only shift the phase. For a particle spread equally over the N paths it gives an explicit family with violation 1/((N+1)N(N-2)(N-3)) for N > 3 in the normalisation used here, in agreement with a numerical search for small N, and it reaches 1/3 for N = 2 and 1/6 for N = 3. In the normalisation of [2], without the factor 1/(N+1), the family is of order N^-3, and [2] writes: "It would be good to know whether an O(N^-3) violation is optimal, for not only the generalized fingerprinting inequality but also for all other facets [...]".

## Result
Below, "no change" has weight c and each of the N single changes has weight 1 (weights are prior probabilities up to a common factor; c = 1 is the case above). M is the gain in success probability over always answering "change", multiplied by N+c.
1. **The conjecture holds.** The largest violation with one quantum particle is 1/((N+1)(N^2-3N+1)) for N >= 4, for every d >= 2. It is 1/6 for N = 3 and 1/3 for N = 2 (these two values were already reached in [2]; new is that nothing does better). This covers all local operations that add no particles, and any entanglement shared beforehand among the particle, the sites and the decoder, as long as the decoder receives nothing from a site except what leaves with the particles.
2. **m particles, any weight c.** For N <= 2m the decision is free of error. For N > 2m the optimum is
   - M = c m^2/((N-m)^2 - cN) if cN <= (N-m)(N-2m),
   - M = c - (N-2m)^2/N otherwise.

   It is reached with the same operation at all sites and d = 2. Phase shifts by pi are also enough if one more path, a reference arm that meets no site, is added. Unequal weights of the sites and more than two values per site are treated too.
3. **Exact comparison with K < N classical particles.** m quantum particles (N > 2m) are strictly better for every weight c if and only if K < 4m(1-m/N). For all other K < N they are strictly better exactly below an explicit value of c. Example: for N = 4 and c >= 3/2 one quantum particle ties with three classical ones.
4. **All optimal strategies.** They are described by explicit conditions. The particle need not be spread equally: for N = 4, c = 1 the weights (4/15, 4/15, 7/30, 7/30) are also optimal.
5. **Phase shifts only, exactly one particle, at one of the N sites with certainty: no reference arm and no superposition with the empty state.** This is strictly worse than d = 2 for every N >= 4 at c = 1. If all but one of the phase shifts are equal, the optimum is M = (N-1)/(4(N-1)(N-2)(N-3)-1). For arbitrary phases N^2 M tends to 1/4, against 1 for d = 2, so a factor 4 is lost for large N.
6. **The order in N.** M at c = 1 is the violation in the normalisation of [2]. In the class of [2] (one particle on N paths in any state, no internal degree of freedom, local operations that add no particles) the largest violation of this inequality is of order N^-2, so N^-3 is not optimal. For N >= 4 it lies between the first formula in 5 and 1/(N^2-3N+1). New here is that this order is reached without an internal degree of freedom; an upper bound of the same order also follows from [1]. Other facets, that is, other inequalities of this kind, are not treated.

**Relation to search.** The problem with one particle is a one-query search problem: one use of an oracle that marks an item by a sign, with an idle arm, to decide between "no marked item" and "exactly one marked item" (each item equally likely). With m particles it is m queries in parallel. Result 2 is the exact optimum for every finite N.

## Idea of the proof
- The two cases differ, for each site, only in the part of the state in which that site is occupied. At most m sites are occupied at a time.
- The best measurement is described by one vector. Its overlap A with the "no change" state fixes how small its overlaps with the N changed states can be together. This is one inequality from Cauchy-Schwarz.
- Convexity spreads this evenly over the sites and leaves a maximum over the single number A.
- For phase shifts only, the overlaps become distances in the plane, and the limit 1/4 follows from an inequality for the perimeter of a triangle.

## Scope and limits
- Open: whether the formula in 5 is the optimum over all phases for every finite N at c = 1 (a numerical search supports it up to N = 30, sim/check.py contains N = 4 to 7; for c = 1/2 the same class is not optimal); several uses one after the other; exactly m particles on the N sites with phase shifts only; two or more changed sites.
- How far the sources were read: [1] main text and Appendices A and B, Appendix C in part; [2] definition of the class, the part on violations by phase shifts, and the outlook.
- Related work on search: [3] bounds the probability of finding an item that is known to exist, also for parallel queries; [4] gives numerical optimal values for functions of up to six bits without the promise "none or exactly one". The formula in result 2 is not in the parts we read ([3] main text, [4] in part). Its special case of one query could still be contained in other older work on search.
- Not read, although related: "Information carried by a single particle in quantum multiple-access channels", and the latest preprint version of [1].
- To our knowledge the results are new. The proofs are by hand; the program only checks them. Not peer reviewed.

## Files
- PROOF.md: complete proofs, the cases of equality for equal site weights, open points.
- sim/check.py: exact checks of the formulas, of optimal states and of the polynomial, and numerical searches as a cross-check (numpy, scipy, sympy; about half a minute).

## References
- [1] Acquisition of delocalized information via classical and quantum carriers. Phys. Rev. Research 8, 013102 (2026), doi 10.1103/gw7g-s64f. arXiv 2506.11254.
- [2] Building multiple access channels with a single particle. Quantum 6, 653 (2022), doi 10.22331/q-2022-02-16-653.
- [3] Grover's quantum searching algorithm is optimal. Phys. Rev. A 60, 2746 (1999), doi 10.1103/physreva.60.2746. arXiv quant-ph/9711070.
- [4] On exact quantum query complexity. Algorithmica (2013), doi 10.1007/s00453-013-9826-8. arXiv 1111.0475.
