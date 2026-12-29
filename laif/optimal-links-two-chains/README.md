# Where to link two chains: the exact best positions

## Problem
Take two identical chains of n nodes, for example two lines of oscillators or of vehicles. Connect k pairs of equal nodes (node j of one chain with node j of the other) by links of strength d > 0. Where should the links be placed so that the whole network synchronises as well as possible?

Two standard measures use the Laplacian matrix of the network (on the diagonal the total link strength of each node, off the diagonal minus the strength of each link). Its lowest eigenvalue is 0.
- **lambda_2**, the second lowest eigenvalue. Large is good. It can never exceed the value of a single chain, nu = 2 - 2cos(pi/n).
- **The ratio lambda_N/lambda_2** of largest to second lowest eigenvalue. Small is good.

For lambda_2 the question reduces to one number: the lowest eigenvalue mu(S) of the single-chain Laplacian with 2d added on the diagonal at the linked nodes S. Then lambda_2 = min(nu, mu(S)).

## Previous best
- [1] proves the best positions for lambda_2-type synchronisability with one link (midpoint) and two links (one quarter and three quarters), computes thresholds for the strength, and conjectures a pattern for any number of links. Only its abstract was available to us. **We do not know the exact wording of the conjecture and do not claim that it is settled.**
- [2] found for two links, by simulation, the positions 1/4 and 3/4, four best placements if n is a multiple of 4 and one otherwise, and proposed a formula for the best strength (abstract only).
- For links of infinite strength, [5] gives algorithms that find the best nodes on chains and rings.
- The continuous counterpart, k equal repulsive point barriers on a loop, was conjectured in [3] to be best at equal distances. **This is already proved [4], with the same inequality for the arctangent that gives our first bound.** That part is not ours.

## Result
1. **Exact best positions, for every n, every k < n and every strength d.** mu(S) is largest exactly for
   j_i = (2i-1)n/(2k), rounded up, i = 1, ..., k.
   If (2i-1)n/(2k) is an integer, node j_i or j_i + 1 may be taken, independently for each such i. There are no other best placements. With g = gcd(n,k) this is one placement if n/g is odd and 2^g placements if n/g is even. The positions do not depend on d.
2. **The value.** The best mu depends only on n/k and d and falls strictly as n/k grows. It is at most 2 - 2cos W, where W is the smallest positive solution of tan(nW/(2k)) = d/sin W, with equality exactly if n/k is an odd integer; then the links sit in the centres of k equal blocks.
3. **The threshold.** With one link lambda_2 stays below the single-chain limit nu for every d. With two links it reaches nu from a strength of order pi/n on: exactly from sin(pi/n) if n leaves remainder 2 on division by 4, tan(pi/n) if n is a multiple of 4, 2 sin(pi/(2n)) if n is odd. With 2 <= k < n links the threshold is at least sin(pi/n) tan(pi/(2k)), with equality exactly if n/k is an odd integer. Below d = 1 - cos(pi/n) no number of links is enough. Above the threshold several placements can share the best lambda_2.
4. **The ratio prefers other places.** For k = 2, n >= 6 with remainder 2 on division by 4, and d >= 1, linking the two end nodes gives a strictly smaller lambda_N/lambda_2 than the block centres, although both have the same lambda_2. For weak links (n >= 3, n/k an odd integer, d small enough depending on n and k) the block centres are the unique best choice for the ratio as well.
5. **Rings.** For two rings of N >= 3 nodes, mu is largest exactly for the balanced placement (positions iN/k rounded up, i = 0, ..., k-1) and its rotations, for every N, k < N and d. The best value depends only on d and N/k. A chain never does better than a ring with the same n and k; the values agree exactly if n/gcd(n,k) is odd.
6. **Further cases.** If the total strength is fixed and may be divided unequally, equal strengths at the block centres maximise mu when n/k is an odd integer. For more than two identical layers the results on lambda_2 hold with 2d replaced by the second lowest eigenvalue of the coupling between the layers. The results on the ratio do not carry over without an extra condition: three chains of three nodes, coupled in a row at one node each by weak links, prefer the end node.

## Idea of the proof
- Between two linked nodes the lowest eigenvector is a piece of a cosine. Each linked node fixes a relation between the phases on its two sides. The sum of the two phases is largest when they are equal; adding up along the chain gives the bound in 2.
- For the exact result, follow the maxima of these cosines from left to right. Choosing each linked node so that the next maximum lies as far right as possible defines an increasing map that commutes with shifts by one node, so the step-by-step choice is optimal overall.
- The orbits of such a map are ordered like those of a rigid rotation. This order, together with left-right symmetry, fixes the positions and shows that they do not depend on d.

## Scope and limits
- Open: the best placement for the ratio at general d (in small examples the block centres win up to about the threshold in 3); unequal strengths when n/k is not an odd integer; chains with unequal link strengths along the chain.
- Known tools: the phase argument with the arctangent [4]; the ordering of orbits of increasing circle maps. Evenly spread ("balanced") patterns are optimal in many other problems, see the survey [6].
- Theorems on products of two matrices with balanced optimal patterns ([7], [8], [9]) do not give the ring result: they need matrices of trace at least 2 (after scaling to determinant 1, up to a sign), which fails here (PROOF.md, Section 6). Closest is [9], which treats the trace for fixed numbers of both matrices.
- How far the sources were read: [1], [2] abstract only; [3] abstract and part of the section on repulsive interactions; [4] the report, its comments and the proof text; [5] introduction and theorem statements; [6] in full; [7], [8] the relevant theorems and their hypotheses; [9] definitions, Section 2 and the statements of the main theorems.
- To our knowledge results 1, 3 for more than two links, 4 and 5 (for N/k not an integer) are new; results for one and two links overlap with [1] and [2]. The proofs do not rely on computation. Not peer reviewed.

## Files
- PROOF.md: complete proofs, open points.
- sim/check.py: tests all placements for chains and rings up to 12 nodes, the two-link thresholds up to n = 40 and the examples for the ratio (numpy, mpmath; about half a minute).

## References
- [1] Optimal inter-layer connections for maximizing synchronizability in two-layer chain network. Chaos 35, 083127 (2025), doi 10.1063/5.0279141.
- [2] Analysis of the synchronizability of two-layer chain networks with two inter-layer edges. Scientia Sinica Informationis 51, 1931 (2021), doi 10.1360/ssi-2021-0048.
- [3] An optimization problem for finite point interaction families. J. Phys. A: Math. Theor. 52, 405302 (2019). arXiv 1906.01229.
- [4] Machine-checked proof of the conjecture in [3] for repulsive interactions, with review reports (November 2026): github.com/lefttosolve2/open-math-agents, issue 143853 and file proofs/arxiv-1906.01229.lean.
- [5] Optimal k-leader selection for coherence and convergence rate in one-dimensional networks. IEEE Trans. Control Netw. Syst. 4, 523 (2017), doi 10.1109/TCNS.2016.2520201.
- [6] Optimizing properties of balanced words. EPTCS 63, 240 (2011), doi 10.4204/EPTCS.63.30.
- [7] Joint spectral radius: theory and approximations. PhD thesis, Universite catholique de Louvain (2005).
- [8] The finiteness conjecture holds in (SL2 Z>=0)^2. Nonlinearity 34, 5234 (2021), doi 10.1088/1361-6544/ac0484.
- [9] Lyapunov maximizing measures for balanced pairs of matrices. Preprint (2025), arXiv 2512.07340.
