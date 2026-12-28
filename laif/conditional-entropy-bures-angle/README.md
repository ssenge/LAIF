# Conditional entropy and the Bures angle: isotropic states are not the worst case at small angles

## Problem
The conditional entropy H(A|B) of a quantum state says how much is unknown about system A for someone who holds system B. If a state is known only up to a small error, how large can the error of H(A|B) be?
In many applications, quantum key distribution among them, the error is given as a fidelity. Here it is measured by the Bures angle t = arccos of the root fidelity: t = 0 for equal states, t = pi/2 for orthogonal ones. The largest change at angle t means the largest over all pairs at angle at most t.
The bound should depend on d = dim A only, since B may be large or unknown.

## Previous best
- Any B: |difference| <= 2 t arccosh(d), with arccosh(d) = ln(d + sqrt(d^2 - 1)) [1, Theorem 1]. The better bound 2 arccosh(d) sin t is a consequence of [1, Appendix B, Corollary 4], in the limit where the Renyi order tends to 1; it is not written down there.
  If A is classical, sqrt(d) takes the place of d.
- Classical B: a bound that is linear in t and independent of dim B [2]; the exact linear constant, in an unreviewed preprint [3]. There, two values of B are shown to be worse than one for all sufficiently large dimensions. The exact change at a positive angle and the constant for quantum B are named as further questions.
- No B: the exact change at every angle [4] (preprint), and the largest variance of log rho [5, Theorem 8].
- In trace distance the sharp bound for quantum B is known [6]; a version in fidelity is named there as a further direction.

## Result
Let V be the variance of log rho_AB - log(1 x rho_B) in the state rho_AB (natural logarithm; 1 = identity on A, x = tensor product).
1. For every angle t some pair of states changes by at least ln(d^2 - 1) sin t. Together with the known upper bound, the largest change is 2 ln d sin t up to a bounded term, for all t and d.
2. For quantum B the exact constant for small angles is 2 sqrt(sup V), with the supremum over all B and all states. The value of this supremum stays open.
3. If rho_AB commutes with 1 x rho_B, the exact largest V is the one that belongs to a classical B with dim A = d^2.
4. At small angles isotropic states (a maximally entangled state mixed with white noise) are not the worst case, for any d >= 2. At large angles they can be: from t = arccos(1/d) on they reach the absolute maximum 2 ln d. For d = 2 to 6 there are explicit states with dim B = d or d + 1 that do not commute with their marginal and have a larger V (computer-assisted: interval arithmetic).
   For d >= 7 mixtures of an isotropic and the maximally mixed state, marked by a flag in B, already do; this uses the threshold in 5.
5. For classical B and 2 <= dim A = D <= 46, the largest change at every angle up to an explicit t_D > 0 is exactly the one without B. From D = 47 on this fails for all small angles. The threshold 46/47 rests on two signs, computed with interval arithmetic.

## Idea of the proof
Move along the shortest path between two states. The entropy changes at a rate of at most twice the square root of V, and some direction reaches this rate.
For classical B, the largest V at a given entropy comes from the concave hull of an explicit curve. The curve has a convex part, and a tangent line decides when mixing helps; this gives the number 46.
For commuting states, a stationarity argument leaves at most two eigenvalues in each block, and the fact that a vector in A x B has at most d Schmidt terms gives the rest.
In a state that does not commute with its marginal, the large eigenvector can put different weights on different eigenvalues of rho_B. This makes V larger.

## Scope and limits
- sup V is open. For d = 2 it lies between 1.0451 and 1.7344; a numerical search gives at least 1.145, and the values still grow slowly with dim B.
- For classical B, 3 <= D <= 46 and angles above t_D the formula is not proved (for D = 2, t_D = pi/4 and the change there is already the maximum ln 2). Numerically (D = 3 to 46) it holds at all tested angles below arccos(1/sqrt(D)), where the change reaches its maximum ln D.
- The proofs are written for finite dimensions.
- One removed record (Zenodo 25042891) could not be read and is not compared here.
- Not peer reviewed. To our knowledge the five results are new; the upper bounds, the linear constant for classical B, the advantage of two values of B in large dimensions, and the exact change and largest variance without B are not ours.

## Files
- PROOF.md: complete proofs.
- sim/check_arb.py: interval arithmetic with Arb (python-flint) for d = 2 to 7 and the threshold. sim/check_intervals.py: the same numbers with mpmath.iv.
- sim/numerics.py: numerical searches, not part of any proof (numpy and scipy).

## References
[1] Fully quantum fidelity-based entropic continuity bounds. arXiv 2610.25299, 2026.
[2] Lipschitz continuity of quantum-classical conditional entropies with respect to angular distance and related properties. Physical Review A 107, 2023, 022426. arXiv 2210.04874.
[3] The sharp angular Lipschitz constant for entropy with classical conditioning. Preprint, not peer reviewed, 6 December 2026. github.com/GhoulRabbit/conditional-entropy-angle.
[4] The exact Bures distance between Renyi entropy levels. Preprint, not peer reviewed, 2026. doi:10.5281/zenodo.25551646.
[5] Tight bound on relative entropy by entropy difference. IEEE Transactions on Information Theory 61, 2015. arXiv 1304.0036.
[6] Sharp continuity of quantum conditional entropy. arXiv 2607.24687, 2026.
