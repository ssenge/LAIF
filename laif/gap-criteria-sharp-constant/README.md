# The sharp constant in weighted finite-size gap criteria on Z^D

## Problem
A quantum spin system on the lattice Z^D has the energy operator H = sum of P_e over all nearest-neighbour bonds e. Each P_e is an orthogonal projection on the two spins of the bond, the same for all parallel bonds, and some state has energy zero for all P_e at once (H is "frustration-free").
The spectral gap is the smallest positive energy. A finite-size criterion of Knabe type deduces a gap for arbitrarily large periodic systems from the gap of a small open box of side l (l+1 sites per direction): it is enough that the gap of the box exceeds a threshold t_l.
Good criteria compare H^2 with the squares of weighted sums of the P_e over all translates of the box, and they reach t_l ~ C/l^2. Which weights are best, and what is the smallest possible C? In particular: do weights help that depend on the direction of the bond, or jointly on all coordinates?

## Previous best
Let T_D be the torsional rigidity of the unit cube: the integral of the function psi with -Laplace psi = 1 inside the cube and psi = 0 on its boundary.
- Quadratic product weights give C = 5(6/5)^D [3].
- Best product weights: C = 7.1213 for D = 2 and (e/2 + o(1)) D for large D, e = 2.718..., [1]; the large-D law is also in [2].
- Lower bounds: 1/((8D-6) T_D) for arbitrary non-negative weights, and 1/(2D T_D) for smooth weights that do not depend on the direction [1].
- Whether jointly dependent weights can give a constant independent of D was asked in [2]; the general lower bound in [1] already excludes it. The sharp constant was not known to us from any source. References [1] and [2] are preprints; [1] is not peer reviewed.

## Result
**For criteria of this form, valid for all H with at least three states per spin, the smallest possible constant is C = 1/(2 D T_D).** This is 7.1135 for D = 2 and (4/pi + o(1)) D for large D.
1. Lower bound: every criterion of this type that is valid for all H with at least three states per spin has a threshold of at least (1 - O(1/l))/(2 D T_D l^2), with an explicit error term. The weights may depend on the direction and on all coordinates, may have either sign, may form a family, and may vary with the translate.
2. Construction: for large l there are weights that reach (1/(2 D T_D) + eta)/l^2 for every eta > 0, for all H and any number of states per spin.
3. Product weights are strictly worse in every dimension D >= 2, but the gain is small (the product constant and these two numbers are in [1]; the product constant is not proved here): 0.11 % for D = 2 and about 6.7 % for large D.

## Idea of the proof
Two simple families of test models show that the weights in direction j may vary only slowly along direction j, and that weights of different directions may differ only by a relative amount of order 1/l.
Testing the weights against the discrete torsion function then uses only these two facts: the transverse differences, which are hard to control, never appear. This gives the lower bound.
For the construction one takes a smooth copy of the torsion function for all directions and adds small, mutually orthogonal bumps of relative size 1/l, one for each direction. They raise the overlaps of parallel bonds relative to those of perpendicular bonds by exactly the amount needed and do not change the leading order of the energy.

## Scope and limits
- The lower bound concerns criteria with one scalar K in front of H^2, constant error terms for each direction, and the gap of the unweighted box as the only input. The lower bound needs periodic systems of side L >= l+2, the construction L > 2l+2. Other methods, such as gaps of weighted boxes, other shapes, higher powers of H or semidefinite programs, are not covered.
- Open: criteria that need to hold only for isotropic models (the same projection in every direction, for example the AKLT model); criteria only for translation invariant models with two states per spin; the rate of convergence.
- The explicit lower bound is weak for small l: for D = 2 and l = 10 it gives 2.27/l^2.
- The construction is for large l; no explicit size is given.
- Taken from [1]: the first test bound (Lemma 1), a two-bond form of the second (Lemma 2), the two lower bounds above, and the value of 1/(2 D T_D) with its large-D form. New here: that this value is a lower bound for all weights, and weights that reach it. From [1] and [2]: the shift of order 1/l between site and bond weights for products.
- The proofs are by hand. The programs only check examples: sim/exact_check.py in exact fractions, sim/check.py in floating point.
- To our knowledge the results are new. Not peer reviewed.
- [2] was read in the relevant parts; [3] is cited through [1] and [2].

## Files
- PROOF.md: complete proofs, exact scope, and what is taken from earlier work.
- sim/exact_check.py: explicit weights for l = 3 and 4 in exact fractions (standard library only, about one second).
- sim/check.py: the construction for l = 10 to 320 and the two test models, floating point (numpy, a few seconds).

## References
[1] Variational optimal finite-size spectral gap criteria, a Saint-Venant torsional rigidity barrier, and sharp thresholds on Euclidean, honeycomb, triangular, and kagome lattices. Preprint, 2026. doi 10.5281/zenodo.25245377.
[2] Sharp high-dimensional threshold in the product-weighted Knabe spectral-gap criterion. Preprint, 2026. arXiv 2612.35848.
[3] Quantitatively improved finite-size criteria for spectral gaps. arXiv 2112.07756.
