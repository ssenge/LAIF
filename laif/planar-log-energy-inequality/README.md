# A sharp free logarithmic Sobolev inequality in the plane

## Problem
The complex Ginibre gas is the law of n repelling points in the plane, equal to the eigenvalues of a complex Gaussian matrix. Its sharp spectral gap for symmetric functions is known. Reference [1] (Problem 1.11) asks for the
best constant C_n in the logarithmic Sobolev inequality Ent(f^2) <= C_n E_n(f,f) for symmetric f, where E_n(f,f) is 1/n times the mean of |grad f|^2 and the points have density proportional to exp(-n sum |z_k|^2) prod_{j<k} |z_j - z_k|^2: does it depend on n, is it 1, or is there a counterexample, possibly among linear statistics?

## Previous best
- C_n >= 1, and constant 1 for functions of the moduli |z_1|, ..., |z_n| [1].
- At the diffusive temperature scale, constants bounded in n but not sharp [2]. That scale is a different one.
- With the uniform unit disk as target (I, C as defined under Result): for radial measures mu inside the unit disk, the inequality I(mu) - 3/4 <= 2 int |C - conj z|^2 dmu, with constant 2 [4, Theorem 1.12, rewritten in our notation]. Whether radial symmetry can be dropped is left open there. On the flat torus, with the uniform measure as target, an inequality of this type is known without symmetry, with a constant that corresponds to 1 in our notation [4, Theorem 1.3]; it does not imply the result below.
- On the real line the corresponding limit inequality is the free logarithmic Sobolev inequality [3]. We found no planar version without symmetry and none with the sharp constant.

## Result
Let mu be a probability measure in the plane with bounded density and compact support, C its Cauchy transform, L its mean of log|z-w|.
1. int |C|^2 dmu >= (1/2) exp(-1/2 - 2L). The constant is sharp. Equivalently, I(mu) - 3/4 <= int |C - conj z|^2 dmu, where I(mu) = int |z|^2 dmu - L and 3/4 is its minimum, reached only by the uniform unit disk.
2. If nu is the image of mu under the field conj C, then L(mu) + L(nu) >= -1/2.
3. Equality holds for an infinite-dimensional family: the images of the uniform disk under z + conj(p(z)), p holomorphic near the closed unit disk with |p'| < 1 on it. Linear p gives ellipses; since inequalities 1 and 2 are unchanged by dilations, all uniform ellipses are equality cases.
   The second inequality has further equality cases, for example radial measures for which (mass inside radius r)/r is nondecreasing on the support.
4. For the gas: take f = exp((n/2) sum phi(z_k)) with phi real, C^2, compactly supported and independent of n. With f normalised so that the mean of f^2 is 1, the limit of (E_n(f,f) - Ent(f^2))/n^2 exists and is >= 0.
   So at this order no counterexample to C_n = 1 comes from exponentials of such fixed linear statistics.
5. For two particles, 1 <= C_2 <= 4.

## Idea of the proof
The image nu of mu under the field has second moment int |C|^2 dmu, and the uniform unit disk minimises the second moment minus L. So the first inequality follows from the second one.
For the second, fix a field value p and look at the landscape z -> p.z - U(z), with U the logarithmic potential. It has no local minima. So its peaks and passes form a tree, and the signed sum of critical values counts the
heights of the peaks above their passes. This signed sum is the potential of nu up to an explicit term. The height at which a point is first connected to infinity is, as a function of p, a minimum of superharmonic functions; this gives the sign.

## Scope and limits
- For the uniform unit disk as target, the second form of inequality 1 needs no radial symmetry and no support inside the disk, only bounded density and compact support, and holds with constant 1 in place of 2. Other targets, which [4] also treats, are not covered here.
- Problem 1.11 of [1], the sharp constant at finite n, stays open. Nothing here proves C_n = 1 for any fixed n >= 2.
- Item 4 is only about order n^2 and fixed phi. For some phi, for example suitable phi that turn the unit disk into the uniform ellipse with half axes 1+t and 1-t, t > 0 small, the n^2 term is exactly 0; there lower orders decide the sign, and they are not treated.
- The full lists of equality cases of the two inequalities are not known. In the first one the field image nu must be a centred uniform disk, and the second one must be an equality too.
- Item 4 uses known theorems on planar gases (listed in PROOF.md), cited from abstracts and titles.
- Related papers read as abstracts only: arXiv 2608.17437, 2608.21215, 2610.35350, 2610.37886.
- Not peer reviewed. To our knowledge the results are new.

## Files
PROOF.md: complete proofs. sim/patch.py, sim/mc.py: numerical cross-checks (plain Python, about a second each). sim/check_independent.py: a separately written check (numpy is needed). None of them is part of the proof.

## References
[1] An optimal Poincare inequality for the complex Ginibre log-gas. arXiv 2608.19358, 2026.
[2] Uniform logarithmic Sobolev inequalities for the 2D Coulomb gas at the diffusive temperature scale. arXiv 2608.24863, 2026.
[3] A (one-dimensional) free Brunn-Minkowski inequality. C. R. Acad. Sci. Paris 340, 2005, 301-304.
[4] Wasserstein gradient flows for Coulomb discrepancies. arXiv 2607.12579, 2026.
