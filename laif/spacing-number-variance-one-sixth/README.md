# Why 1/6? Counting energy levels and measuring distances between them

## Problem
Take a long random sequence of points on a line with mean distance 1, for example the energy levels of a complex quantum system, modelled by the eigenvalues of a large random matrix. There are two ways to measure how irregular it is:
- the **number variance** V(L): the variance of the number of points in an interval of length L;
- the **neighbour variance** v(L): the variance of the distance from a point to its L-th neighbour on the right, L a whole number.

For random matrices the two seem to differ by almost exactly 1/6 when L is large. Random matrices come in three classical symmetry classes, labelled beta = 1, 2, 4. "Bulk" means far from the ends of the spectrum. Why 1/6, and is it exact in the limit for all three?

## Previous best
- The relation was proposed in 1978 by heuristic arguments [2]. The review [3] calls it mysterious (quoted in [1]), and [4] calls the relation between the two variances an open problem.
- beta = 2: proved in [1, Theorem 2.1], with an explicit correction of order (log L)/L^2.
- beta = 1 and 4: [1, Conjecture A] states V(L) - v(L) = 1/6 - d/(8 pi^2 L) + O(log L/L^2), where d = 1 for beta = 4 and 0 for beta = 1. It is supported there by precise numerics. Conjecture B gives v(L) itself to the same order, Conjecture C the value of a certain series of covariances of spacings (distances between consecutive points).

## Result
L runs through the whole numbers, and delta > 0 below is some exponent that we do not compute; it can be small and may depend on the order k of the cumulant in 3.
1. **beta = 1 and 4:** V(L) - v(L) = 1/6 + O(L^(-delta)). This proves the limit in Conjecture A of [1] for beta = 1 and 4; the error order and the 1/L term at beta = 4 are not covered.
2. **General theorem.** For any stationary sequence of points of density 1 (its statistics do not change under shifts, and no two points coincide), three conditions on N(s), the number of points in length s, imply the same limit. With phi_s(theta) = mean of exp(i theta (N(s) - s)), some theta_0 between 0 and pi/2 and some c > 0:
   - every moment of |N(s) - s| grows more slowly than any positive power of s;
   - |phi_s(theta)| <= C s^(-c) for theta_0 <= |theta| <= pi and large s;
   - |d/ds phi_s(theta)| <= C theta^2 s^(-c) for |theta| <= 2 theta_0 and large s, where this derivative exists and is continuous in s.

   The conditions hold for beta = 2, for beta = 4 and for relatives of beta = 2 whose kernel (the function that determines all correlations of the points) uses several frequency intervals ("bands") instead of one; beta = 1 needs a separate argument.
3. **All cumulants.** Cumulants are the standard refinements of the variance (k = 2) that describe the shape of a distribution. For every fixed k >= 2, the k-th cumulant of the distance to the L-th neighbour equals (-1)^k times that of N(L), minus 2 B_k/k, up to O(L^(-delta)). B_k are the Bernoulli numbers; B_2 = 1/6 gives the formula above; for k = 4 the cumulant of the count minus that of the distance tends to -1/60. This holds under the three conditions of 2 and also for beta = 1, so for beta = 1, 2 and 4.
4. **Conjectures B and C of [1].** The formula for v(L) in Conjecture B holds with the weaker error O(L^(-delta)). The value in Conjecture C is correct for the averaged partial sums (Cesaro sum), hence also for the series itself if it converges.
5. **From beta = 1 to beta = 4.** The two cases are linked by an exact identity: if Conjecture A holds at beta = 1, it holds at beta = 4, with exactly the correction -1/(8 pi^2 L). Moreover, all three conjectures of [1] would follow in full for beta = 1 and 4 from one statement that we do not prove: at beta = 1 the covariance of a spacing and the l-th next one is -1/(pi^2 l^2) + O(log l/l^4).
6. **1/6 is not universal.** For independent spacings that are sums of two independent exponential variables with equal means the difference tends to 1/8. For a randomly shifted lattice whose points are moved independently and uniformly within one cell it is exactly 1/6, but the same difference for k = 4 is +1/60 instead of -1/60.

## Idea of the proof
An exact identity comes first: the mean of |N(s) - L| for the count equals the mean of |distance - s| for the L-th neighbour. So both variances are computed from the same function.
The count is a whole number, the distance is not. Passing from one to the other costs two independent rounding errors, each uniform on an interval of length 1 with variance 1/12. Together they give 1/6. That rounding shifts variances and cumulants in this way is classical (Sheppard's corrections); the work is to show that everything else vanishes.
For beta = 2 the count is a sum of independent yes/no variables, and its dependence on s is controlled near one end of the interval by weighted estimates for the sine kernel, the function sin(pi x)/(pi x) that governs these processes. For beta = 1 and 4 the count is linked to the even and the odd part of that kernel. An identity for whole numbers splits the beta = 1 problem into these two parts and avoids the point where the direct formula is singular.

## Scope and limits
- Open: the covariance estimate in 5, and with it the error order O(log L/L^2) for beta = 1 and 4, the 1/L term at beta = 4, convergence of the series in Conjecture C, and other values of beta.
- For beta = 2 the result of [1] is sharper than ours for the variance; new there are the higher cumulants and the method.
- The three conditions are sufficient. We do not show that each is necessary.
- Convergence to the constants can be slow: at beta = 4 and L = 40 the difference for k = 4 is -0.0077, the limit -0.0167.
- Taken from earlier work: the existence of the bulk limits [5], [6], the representation by yes/no variables [7], a weighted bound for the Hilbert transform (a standard singular integral operator) [8], the explicit number variances (quoted from [1]). The links between beta = 1, 2 and 4 are classical [5], [9]; short proofs are included.
- How far the sources were read: [1] in full at the level of statements, numerics and proof structure; [4] in the passages on the relation; [2] and [3] are related work known through the citations in [1] and were not read; [5] to [9] cited as standard sources, not re-read.
- To our knowledge the results are new. The proofs do not rely on computation; the programs only check examples in floating point. Not peer reviewed.

## Files
- PROOF.md: complete proofs, counterexamples, numerical checks, open points.
- sim/check.py: variances and cumulants for L up to 10, and tests of the lemmas.
- sim/large.py: L up to 40, the identity for whole numbers, a sampled circular ensemble (random matrices with eigenvalues on a circle).
- sim/f1f2.py: Monte Carlo tests of the links between beta = 1, 2 and 4.
- sim/sumrule.py: the series of Conjecture C.

(numpy and scipy, about one minute in total)

## References
- [1] On the asymptotic duality of spectral variances in random matrix theory and the "1/6" formula. J. Math. Phys. 67, 123501 (2026). arXiv 2604.17150.
- [2] Statistical properties of many-particle spectra. II. Two-point correlations and fluctuations. Ann. Phys. 113, 277 (1978).
- [3] Random-matrix physics: spectrum and strength fluctuations. Rev. Mod. Phys. 53, 385 (1981).
- [4] Surmise for random matrices' level spacing distributions beyond nearest-neighbors. J. Phys. A (2025). arXiv 2504.20134.
- [5] Random Matrices, 3rd edition. Elsevier, 2004.
- [6] Log-Gases and Random Matrices. Princeton University Press, 2010.
- [7] Determinantal processes and independence. Probab. Surveys 3, 206 (2006).
- [8] Note on singular integrals. Proc. Amer. Math. Soc. 8, 250 (1957).
- [9] Statistical theory of the energy levels of complex systems. V. J. Math. Phys. 4, 713 (1963).
