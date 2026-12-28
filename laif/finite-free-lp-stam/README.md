# The l^p Stam inequality for finite free convolution

## Problem
Take a polynomial f of degree n with n different real roots a_1, ..., a_n. Think of the roots as equal charges on a line. The force on root i from the others is its *score* s_i = sum_{j != i} 1/(a_i - a_j).
The l^p Fisher information Phi_p(f) = sum_i |s_i|^p is large when roots crowd together.
The *finite free convolution* f [+] g averages prod_j (x - a_j - b_pi(j)) over all ways pi to pair the roots of f and g. It has real roots again, and it plays the role of adding independent random variables.
The conjectured l^p Stam inequality [2] says that it spreads the roots: for n >= 3 and 1 < p <= 2,

    Phi_p(f [+] g)^{-1/(p-1)}  >=  Phi_p(f)^{-1/(p-1)} + Phi_p(g)^{-1/(p-1)}.

## Previous best
- p = 2: true for every n [1]. p > 2: false [2].
- 1 < p < 2: true for n = 3, with proofs in two preprints [3, 4]; one of them uses interval arithmetic. For n >= 4 only numerical evidence was known to us.

## Result
1. The inequality holds for all pairs in degree 4 and degree 5, and a proof without computer covers degree 3 too. For p < 2 it is strict when all roots are simple.
2. It holds in **every** degree if one of the two polynomials is symmetric about a point. The other one is arbitrary. It also holds for a polynomial and its mirror image.
3. For all pairs in every degree it holds up to an explicit factor 1/(1+eta_p) on the right side, eta_p = sup_{x>0} [sinh x - sinh((p-1)x)/(p-1)]/sinh(px): 0.88 for p = 3/2, 0.98 for p = 1.9, and 1 for p = 2. The trivial bound, by the larger of the two terms, gives only 1/2.
4. There is a similar bound for the derivative, for n >= 3 and simple roots: Phi_p(f') is smaller than Phi_p(f) by an explicit factor.
5. Statements 2 and 3 carry over to free convolution of compactly supported measures, with the score replaced by the conjugate variable.
6. A stronger inequality, for all vectors with sum zero in place of the scores, holds up to degree 5 but fails in degree 12 for p = 1.7, and for each fixed 1 < p < 2 in all large degrees. So in high degree a full proof for all pairs has to use what is special about scores.
7. A second stronger inequality, superadditivity of the inverse square of the l^p norm of the score, was proposed in [4] and proved there for n = 3. It fails in degree 4, already for the polynomial with roots 0, 1, 2, 3 and p = 3/2.

## Idea of the proof
The score of f [+] g is a derivative of its roots when the roots of f and g move along their own scores. Derivatives of this kind are the diagonal of a symmetric matrix, and the eigenvalues of that matrix are the roots of another
convolution: that of the two polynomials whose roots are the (rescaled) scores. So it is enough to compare sums of |root|^p. These sums are integrals of log(|H(is)|/s^n) over s > 0, H being the polynomial with these roots, which turns the question into one about the size of polynomials on the imaginary axis.
That size is a permanent, and the Hadamard-type bound for permanents [5] settles it, except when both score vectors are strongly lopsided in the same direction. In degree at most 5 this cannot happen strongly enough to matter.
The bound for all pairs uses complex interpolation between p = 1 and p = 2 and measures exactly what lopsidedness costs. Interpolation of this kind was used before in degree 3 [3].

## Scope and limits
- For n >= 6 and two asymmetric polynomials the conjecture stays open in general. In degrees 6 and 7 the same route looks possible: the needed inequality held in all numerical searches. From degree 8 on that inequality fails numerically, so another idea is needed.
- The proofs rest on theorems from the literature, some of them in preprints, that are cited and not proved again. The bound for all pairs also uses the p = 2 case [1].
- If a polynomial has a multiple root, its term Phi_p^{-1/(p-1)} is read as 0. The source [2] states no convention. Strictness is claimed for simple roots only; it fails for g = (x-c)^n.
- Not peer reviewed.

## Files
- PROOF.md: statements and complete proofs.
- sim/check_exact.py: the two counterexamples (results 6 and 7) and the numerical constants used for degree at most 5, in interval arithmetic.
- sim/check_low_degree.py, sim/check_theorem.py, sim/squared.py (with sim/jac.py and sim/pointwise.py): floating-point cross-checks, not part of the proofs. numpy and mpmath are needed.

## References
[1] Finite free information inequalities. arXiv 2602.15822.
[2] Spectral structure in finite free information inequalities and p-Stam phase transitions. arXiv 2604.11922.
[3] Quantitative stability, exact CLT asymptotics, and l^p-Stam inequalities in finite free information theory. Working draft, Zenodo 24406108, November 2026.
[4] The finite free l^p Stam inequality in degree three. Zenodo 25627294, December 2026.
[5] An inequality of Hadamard type for permanents. Methods and Applications of Analysis 13 (2006). arXiv math/0508096.
