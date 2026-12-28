# The first and third eigenvalue of the KMP process on weighted graphs

## Problem
The KMP process with k particles lives on a finite set of n sites. A weighted hypergraph gives each set B of sites a rate w_B >= 0. At this rate the particles inside B are collected and put back in a uniformly random way: every arrangement of them as a multiset in B is equally likely. If only pairs of sites have positive rate, the hypergraph is a weighted graph.
A function of k-1 particles can be turned into a function of k particles by summing over the particle that is left out. The generator respects this, so the eigenvalues for k-1 particles appear again for k particles. An eigenvalue is called new at k if its eigenfunction is orthogonal to all functions obtained in this way.
omega_k is the smallest new eigenvalue at k (of minus the generator). In particular omega_1 is the spectral gap of a single particle.
Conjecture 4.16 of [1] says that omega_1 <= omega_3 <= omega_5 <= ... and omega_2 <= omega_4 <= ... for every weighted hypergraph. Here we study the first odd step, omega_1 <= omega_3.

## Previous best
All statements are for site weights 1.
- For every weighted hypergraph the even chain and omega_2 <= omega_3 hold [2, (2.50) in Remark 2.10]. So omega_1 <= omega_3 was known whenever omega_1 <= omega_2.
- omega_1 < omega_2 holds on all connected weighted paths with n >= 3 and on their hypergraph analogues [2, Theorems 1.6(a) and 1.8(a)], hence omega_1 < omega_3 there.
- If omega_2 < omega_1, then [2, Theorem 1.4 with (2.50)] gives on graphs only omega_3 >= (2/3)(1 + 1/n) omega_1. The question whether omega_1 <= omega_3 is left open there (Remark 2.10).
- The odd chain holds if only sets of n-1 sites have positive rate [1, Corollary 4.15]. This includes all graphs with n = 3.
- An unrefereed preprint [3] shows omega_1 <= omega_3 if the complements of the hyperedges are pairwise disjoint. It also states that the chain fails from omega_5 on (omega_5 < omega_3 for an example with 11 sites). This does not concern the step omega_1 <= omega_3, which [3] names as open.

## Result
1. For every weighted graph omega_1 <= omega_3. The inequality is strict if the graph is connected and has at least three sites. New here is the case omega_2 < omega_1 with n >= 4; the complete graphs with equal weights belong to it [2, Theorem 1.6(b)].
2. For every weighted hypergraph with at most four sites omega_1 <= omega_3. For n = 4 this is computer-assisted (exact rational arithmetic); for n <= 3 the proof is by hand. The case n = 3 is already covered by [1, Corollary 4.15], since a rate on the full set only shifts all omega_k equally.

Conjecture 4.16 is therefore answered only in part. Later odd steps (omega_3 <= omega_5, ...) are not treated, even for graphs.

## Idea of the proof
Fix two of the three particles of an eigenfunction f for omega_3. What remains is a function of one particle. We combine such functions, with explicit weights, so that two things hold: together they have at least the norm of f, and at every edge they lose at most as much as f does.
The variational principle for omega_1 then gives omega_1 <= omega_3. Both inequalities reduce to sums of squares.

## Scope and limits
- Open: omega_1 <= omega_3 for hypergraphs with n >= 5. Numerically (semidefinite programs in floating point, n = 5 and 6), test functions of this linear type are not enough there.
- Numerical observation: searches over hypergraph weights for n = 3,...,7 found no counterexample; for n = 6 and 7 they were short.
- Numerical observation: for graphs the method seems to give the better factor omega_3 >= (1+2/n) omega_1 for the tested n >= 7. By a bound in [2] for the complete graph no larger factor can hold for all graphs. The better factor itself is not proved here.
- Only the uniform redistribution is treated (all site weights equal to 1).
- Not peer reviewed. To our knowledge the results are new in the cases named above.
- In [2] the introduction with its theorems and the proofs around Remark 2.10 were read, in [1] the relevant parts, [3] almost completely. One removed record (Zenodo 25032329) could not be read and is not compared here.

## Files
- PROOF.md: complete proofs.
- sim/verify.py: exact check of both inequalities for graphs with n = 4,...,7, and the computer-assisted step for hypergraphs with n = 4 (sympy is needed).
- sim/check_independent.py: a separately written check from the definition; the search part uses floating point, the check of the inequalities on random functions and of the n = 4 matrix uses exact fractions (numpy is needed).

## References
[1] Aldous-type spectral gaps in unitary groups. Preprint, 2026. arXiv 2603.00353.
[2] Aldous' spectral gap phenomena in stochastic exchange models. Preprint, 2026. arXiv 2609.10450.
[3] Odd-degree eigenvalues of the KMP process on hypergraphs. Preprint, not peer reviewed, 2026. doi:10.5281/zenodo.24433750.
