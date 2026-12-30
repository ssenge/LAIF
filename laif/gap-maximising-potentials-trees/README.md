# Which potentials on a tree maximise the spectral gap, and is the second level then single?

## Problem
A metric graph is a network of wires: intervals of given lengths joined at vertices. A quantum particle on it has the energy operator H = -d²/dx² + q(x), where q is the potential. At each vertex the wave function is continuous and the outgoing slopes sum to zero; at a free end the slope is zero. We consider trees (networks without loops). A star is a tree whose edges all meet in one vertex, the hub.

Let λ1 < λ2 ≤ λ3 ≤ ... be the energy levels. The spectral gap is λ2 - λ1, the energy needed to leave the ground state. The multiplicity of a level is the number of independent states with that energy; a level of multiplicity one is called simple.

All potentials with 0 ≤ q ≤ M are allowed, or only those of a given shape: single-well (q does not decrease when one moves away from some point) or convex along every path. Which q gives the largest gap? The paper [1] asks, for both shapes, whether λ2 is necessarily simple at a maximiser.

## Previous best
- [1] proves that maximisers and minimisers exist in both shape classes. For single-well minimisers λ2 is simple and q is a step function. For single-well maximisers the step form is shown if λ2 is simple; whether it is simple is left open, also for convex potentials. For convex maximisers [1] likewise states piecewise linear form if λ2 is simple.
- For domains in space instead of graphs, [2] (1991) proves that at a gap maximiser either the second level is degenerate or q is bang-bang, that is, it takes only the two extreme values 0 and M; in the second case the set where q = 0 is connected. The authors of [2] also state their belief that in highly symmetric domains the second level is indeed degenerate at the maximum. The idea of degeneracy at the maximum is theirs; no proof is given there.
- Without a potential, equal stars maximise the gap among all trees of fixed total length and number of edges n ≥ 2: a tree whose longest path has length D has λ2 ≤ π²/D², and D is at least twice the mean edge length, because any two edges lie on a common path. There the second level is multiple when the star has at least three edges. (In [6] this is stated, with reference to [5], for all graphs; with loops allowed it fails, since a circle of two edges has a larger gap than an interval of the same length.) This concerns the best tree; here the tree is fixed and the potential varies.

## Result
1. **Form of the maximiser, every tree, every M.** Every potential that maximises the gap among all 0 ≤ q ≤ M is bang-bang: it is 0 on a connected part of the tree and M on the rest, with at most one jump on each path that starts at a certain common zero of the second eigenfunctions. So it is automatically single-well, and it does not matter whether one maximises over all potentials or over single-well ones. No assumption on the multiplicity is needed. When λ2 is multiple, the maximiser satisfies an explicit condition: certain lengths, one for each branch involved, must be able to form a closed polygon.
2. **λ2 is not necessarily simple.** On the star with n ≥ 3 equal edges of length a, every maximiser is the same on all edges and λ2 has multiplicity n-1, if a²M is below an explicit constant (0.53516 is allowed for n = 3, 0.82852 for n = 4, and 1/2 for every n). This holds among all, among single-well and among convex potentials. In general the multiplicity at any potential is at most the largest number of edges at a vertex minus one (for trees with a vertex of degree at least 2), and this is reached for every degree from 3 on.
3. **A dichotomy for every M.** On the equal star, in each class: either the largest gap is attained by a potential equal on all edges, with multiplicity n-1, or λ2 is simple at every maximiser.
4. **It is not only an effect of symmetry.** For small M the multiplicity n-1 also occurs for n ≥ 3 copies of any rooted tree whose root has only one edge, joined at the root, and it survives small independent changes of all edge lengths. So it occurs on open sets of edge lengths, on trees without any symmetry (all potentials or single-well ones).
5. **Large M.** On the equal star with a²M ≥ 30, λ2 is simple at every maximiser (all potentials or single-well ones). A well at the end of one edge is then better than any symmetric potential.
6. **Minimisers.** On stars with arbitrary edge lengths, λ2 is simple at every convex minimiser.

## Idea of the proof
- On a tree there is a point where all second eigenfunctions vanish. Cut there; λ2 is the lowest level of the pieces with the wave function set to zero at the cut, and several pieces may share it.
- The change of the gap under a small change of q is governed by the difference of two densities, excited state minus ground state. The ratio of the two wave functions grows along every path away from the cut, so the difference changes sign only once. This gives 1.
- For 2 and 3 the gap of the star is compared with the gap of a single edge with two different conditions at the hub. If λ2 is multiple, the gap of the star cannot be larger than the best value for one edge.
- For 4, a limit of maximisers must use all branches with fixed positive weights. A simple λ2 cannot do this when n ≥ 3.

## Scope and limits
- The constants in 2 and 5 are certified by interval arithmetic (every rounding error is enclosed): these steps are computer-assisted.
- In 4 the bound on M and the allowed change of lengths are not explicit.
- Computed only, without error bounds: for three equal edges of length 1 the best potential changes from the symmetric one to a well in one edge at M ≈ 5.54; for convex potentials a change of the same kind occurs between M = 1 and M = 10.
- Open: which case of 3 holds between the constant in 2 and 30; for convex maximisers the form on general trees, stability under changes of lengths and large M; convex minimisers on trees other than stars; graphs with loops.
- The tools (perturbation of multiple levels, bang-bang rule, interlacing) are standard.
- How far the sources were read: [1] in the sections on maximisers and minimisers and the start of the section on bounds; [2] in its introduction and main theorems; [3], a preprint on a different conjecture of [1] (constant potentials as minimisers), in full; [4], on the same conjecture, only its abstract; [6] introduction and main theorems; [5] only as quoted in [6]. The works listed in OpenAlex as citing [1] and [2] were checked by title, a few by abstract or introduction; none of them treats the multiplicity at maximisers as far as this shows. Zenodo records are covered only as far as OpenAlex lists them. Not read: arXiv 2605.24560, and the 2026 journal version (Arch. Math.) of arXiv 2407.02459, of which only the abstract and the beginning of the introduction of the preprint were read; it treats minimisers on an interval.
- To our knowledge the results are new; for degeneracy this means potentials on a fixed graph. Not peer reviewed.

## Files
- PROOF.md: complete proofs, computed examples, open points.
- sim/certificate.py: interval-arithmetic certificate for the constants (mpmath).
- sim/gapcheck.py, sim/unequal.py, sim/brute.py: floating-point checks, comparison of potentials, stars with unequal edges (numpy, scipy). All programs together run for less than a minute.

## References
- [1] Optimizing the fundamental eigenvalue gap of quantum graphs. J. Phys. A: Math. Theor. 57, 385205 (2024), doi 10.1088/1751-8121/ad6410. arXiv 2401.04344.
- [2] On minimal and maximal eigenvalue gaps and their causes. Pacific J. Math. 147, 1-24 (1991), doi 10.2140/pjm.1991.147.1.
- [3] An open family of counterexamples to the fundamental gap conjecture for metric trees. Preprint (2026), Zenodo 24540666.
- [4] Stable minimization of the fundamental gap by constant potentials on branching metric trees. Preprint (2026), Zenodo 25704047.
- [5] On the spectral gap of a quantum graph. Ann. Henri Poincaré 17, 2439 (2016), quoted here from [6].
- [6] Bounds on eigenvalue ratios of quantum graph Laplacians. Preprint (2026), arXiv 2603.26172.
