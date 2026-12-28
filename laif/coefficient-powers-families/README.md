# Powers p ≥ 2 of the coefficients: real zeros in every degree if the zeros lie within a factor 3

*27 December 2026*

**Setting.** For a polynomial f = Σ a_j X^j with positive coefficients let T_p f = Σ a_j^p X^j. For integers p ≥ 1 a classical theorem says that T_p f has only real zeros if f has. For real p in (1,2) this fails already for f = (1+X)^n with n large, and for f = (1+X)^n it holds for every real p ≥ 2 [1]. Here it is shown for every real p ≥ 2 and every degree for all f whose zeros lie within a factor 3 of each other, and for several further families.

## Results

In all of the following, **p ≥ 2 is any real number and n is any degree**.

**Main theorem.** Let f have positive coefficients and only real zeros -r_1, ..., -r_n with max r_i ≤ 3 min r_i. Then T_p f has n distinct real zeros.

| T_p f has only real zeros for | before | here |
|---|---|---|
| (X+1)^n | yes [1] | also a special case |
| all zeros of f within a factor 3 of each other | integer p; large p, with a bound depending on n [2] | all real p ≥ 2 (FACTOR_THREE.md, Theorem 3) |
| (X+1)^(n-1) (X+c), n ≥ 2, every c > 0 | same | all real p ≥ 2 (PROOFS.md, Theorem E) |
| (X+1)^m (X+c)^k, 0 < c ≤ 1 with c(m+1) ≥ k, or 1/3 ≤ c ≤ 3 | same | all real p ≥ 2 (FACTOR_THREE.md, Theorems 3 and 4) |
| (X+1)^m Π_(l ≤ k) (X+c_l), all c_l in [c,1] or all in [1,1/c], 0 < c < 1, m+1 ≥ 18.6 k/c | same | all real p ≥ 2 (FACTOR_THREE.md, Theorem 5) |
| Jacobi type a_k = binom(n+α, n-k) binom(n+γ, k), for example the Narayana polynomials, and Laguerre type a_k = binom(n+α, n-k)/k!, with α, γ ≥ -1/2 | same | all real p ≥ 2 (PROOFS.md, Theorem C) |
| binom(n,j) Π(j+κ_i) Π(n-j+κ'_i), all κ_i, κ'_i ≥ 1 | same | all real p ≥ 2 (PROOFS.md, Theorem D) |

**A finite test for one polynomial.** Let q_j = a_j/binom(n,j), τ_j = q_(j-1)/q_j and t_j = j/(n+1-j). If f has only real zeros and the n × n matrix with entries (τ_j+τ_k)/(t_j+t_k) is positive definite, then T_p f has only real zeros for every real p ≥ 2.

This test is Corollary 2.2 in [`FACTOR_THREE.md`](FACTOR_THREE.md). For (X+1)^(n-2)(X+c)² the range 3/(2n+1) ≤ c ≤ (2n+1)/3 also works (Corollary G in [`PROOFS.md`](PROOFS.md)).

Related work: multiplier sequences of the form f(k+c)/k! with Bernstein functions f are treated in [3], also with an energy identity for Laguerre polynomials; powers (k+c)^s/k! in [4]; quotients of two gamma functions in [5]; the functions Σ k^s z^k/(k!)^3 in [6].

## Proofs

- [`PROOFS.md`](PROOFS.md): the families in the table that refer to it, and Corollary G. Theorems A and B there are auxiliary statements on multiplier sequences; for related results see [3], [4], [5]. The main step is an inequality: if v is a real polynomial with v(0) = v(r) = 0, then ∫_0^r v · Φ(D+β)v · x^(2β-1) dx ≤ 0 with D = x d/dx. It is a contour integral of |V(iξ)|² Re Φ(iξ). A double zero of the polynomial in question would contradict it, so along the segment from w to Φ(w) no zeros can collide.
- [`FACTOR_THREE.md`](FACTOR_THREE.md): the main theorem, two distinct zeros, and the finite test. Here the same inequality is used at the points t_j = j/(n+1-j), the ratios of consecutive binomial coefficients. Two such inequalities together contradict a multiple zero, because an explicit kernel on n+1 integer-spaced points is positive definite; that follows from the Jacobi triple product. If the zeros of f lie within a factor 3, the ratios of a_j/binom(n,j) are values of a function with positive real part, which is what the argument needs.

## Scope

Whether T_p f is real-rooted for every real-rooted f of every degree and every real p ≥ 2 is open; it holds up to degree 8, see [coefficient-powers-all-degrees](../coefficient-powers-all-degrees/). The constants 3 and 18.6 are not optimized. [`sim/check.py`](sim/check.py) tests the families on random parameters with certified enclosures of the zeros; the proofs do not use it. One step of the main theorem, the explicit constants in Lemma 6, uses a computation in ball arithmetic, [`sim/certificate.py`](sim/certificate.py). The proofs are not formalized.

## References

1. Z. Kabluchko and A. Marynych. Real-rootedness of Σ_k binom(n,k)^γ z^k and Σ_k z^k/(k!)^γ. arXiv:2611.40129, 2026.
2. Y. Wang and B. Zhang. Hadamard powers of polynomials with only real zeros. Linear Algebra and its Applications 439 (2013), 3173-3176.
3. S. Schubr. Multiplier sequences from Bernstein functions and Laplace exponents. Preprint, 2026. doi:10.5281/zenodo.25554535.
4. S. Schubr. Fractional-power multiplier sequences: k^s/k! exactly for s>=1/2, (k+c)^s/k! exactly for s+2c>=1/2, and k^s/Gamma(k+a) for a<=5. Preprint, 2026. doi:10.5281/zenodo.25079507.
5. S. Schubr. Which gamma ratios are multiplier sequences. Preprint, 2026. doi:10.5281/zenodo.25029119.
6. S. Schubr. Uniform factorial smoothing for positive real powers: the sharp exponent three. Preprint, 2026. doi:10.5281/zenodo.25030820.
