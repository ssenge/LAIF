# The dual of a uniform random plane map with prescribed even vertex degrees, not almost all equal to 2, has diameter of order at most n^(1/4)

## Problem
Take a rooted plane map with n edges, chosen uniformly among all such maps with d_c faces of degree 2c for every c, where Σ c·d_c = n. In the dual map, every face becomes a vertex, and two vertices are joined for each edge that separates the two faces. So the dual is a uniform plane map with d_c vertices of degree 2c. How large is its diameter?

Conjecture 1 of [1] (30 December 2026): for every δ < 1 and ε > 0 there is a K such that, for all n and every degree sequence with d_1 <= δn, the dual has diameter at most K·n^{1/4} with probability above 1 − ε. The sequence may depend on n in any way, for example with one vertex of degree of order n or with many scales of degrees at once.

## Previous best
- **[1]**: diameter bounds for the map itself, between the orders n^{1/4} and √n, for prescribed degrees. For the dual it gives examples with references and the conjecture, but no general bound.
- For fixed Boltzmann weights the geometry of the dual is well studied by peeling, mostly for infinite maps [2, 3]. There the weights do not change with n. For some families of weights, the order of the diameter of the dual is also known or bounded for finite maps with a long boundary: [5, Theorem 1.4] proves a logarithmic bound in the dense case and refers to two earlier papers for the critical and the dilute case. These are statements on one fixed law at a time, not on every degree sequence.

## Result
**Theorem 1.** For every δ < 1 there are C, c > 0, depending only on δ, such that for all n, all degree sequences with d_1 <= δn and all K >= 1

P(diameter of the dual > K·n^{1/4}) <= C·e^{−cK}.

So Conjecture 1 of [1] holds, with an exponential tail and with all moments of diameter/n^{1/4} bounded. A condition on d_1 is needed: with d_1 = n − 2 and one face of degree 4 the diameter is at least n/2 − 1.

## Idea of the proof
- **Exploration in layers.** Start at the root face and discover the map face by face towards a random vertex, always at the oldest layer. The number of layers bounds the dual distance.
- **An exact formula.** This exploration is a Markov chain, a transform of a simpler chain that is killed at some rate. For fixed degrees the killing rate has an exact formula (Lemma 2).
- **One comparison for all degree sequences.** If there are no faces of degree 2, the expected relative change of the boundary in one step, cut off at 1, is at most an absolute constant times M^{1/4} times the killing rate, where M is the number of edges still unexplored. This holds for every state. The chain is killed only once, so each size scale costs at most about M^{1/4} layers, and the sum over the scales is of order n^{1/4}.
- **All faces at once.** If one vertex needs many layers at scale M, then about M vertices do. So the step from a random vertex to all vertices costs no logarithm.
- **Vertices of degree 2** only make edges longer, by independent geometric lengths up to a conditioning.

## Scope and limits
- Upper bound only. For some sequences the diameter is much smaller, for example for the duals of trees. No lower bound is claimed.
- The constants are not computed, and C, c depend on δ.
- Open: the question of [1] whether the product of the two diameters, of the map and of its dual, is at most of order √n if a positive proportion of the vertices of the dual has degree at least 4. PROOF.md, Section 9, has only a heuristic.
- Known tools: the exploration towards a marked vertex and its description as a transformed chain are from [2] (the transform here has an additional factor for the fixed degrees), peeling by layers on the dual is from [3], there for infinite maps; both papers treat Boltzmann maps. Lemma 2 is the version for fixed degrees.
- How far the sources were read: [1] introduction, Section 2, parts of Sections 3 to 5 and Section 6; [2] and [3] only the passages on peeling. [5] introduction. The lecture notes on peeling [4] were not read; a version of Lemma 2 or a bound for other fixed Boltzmann laws may exist there. Zenodo was not searched, except through OpenAlex.
- To our knowledge Theorem 1, the exact killing rate for fixed degrees and the comparison that is uniform in all degree sequences without faces of degree 2 are new. The programs are support only and no part of a proof. Not peer reviewed.

## Files
- PROOF.md: complete proof, computations, open points.
- sim/check.py, sim/chain.py: exact and floating-point tests of the formulas (numpy, scipy).
- sim/constants.py: floating-point tests of the constants in Lemma 5 and of the bounds (4) and (5) over many states.
- sim/maps.py, sim/ecc.py: uniform maps with prescribed degrees, tests of the layer bounds, and dual distances up to n = 100000 (ecc.py takes the number of the family, 0 to 7, and a seed).

## References

- [1] Diameters of random plane maps. arXiv 2612.48978v1 (30 December 2026).
- [2] The peeling process of infinite Boltzmann planar maps. arXiv 1506.01590.
- [3] Geometry of infinite planar maps with high degrees. arXiv 1602.01328.
- [4] Peeling random planar maps. Lecture Notes in Mathematics, Springer (2023), doi 10.1007/978-3-031-36854-7.
- [5] Scaling limit of first-passage percolation geodesics on planar maps. Journal of the London Mathematical Society (2025), doi 10.1112/jlms.70312, arXiv 2412.02666.
