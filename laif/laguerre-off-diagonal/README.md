# Laguerre inequalities of all orders away from the diagonal

*27 December 2026*

**Setting.** Let p be a real polynomial of degree n ≥ 1 with only real zeros, any two of them at distance at least M > 0. For a real number x put

P(s) = p(x+s) p(x-s).

At s = 0 the classical generalized Laguerre inequalities say that (-1)^m P^(2m)(0) ≥ 0 for every m ≥ 1. In [1] it was shown that for m = 1 the inequality remains true for all |s| ≤ M/4, and it was asked whether this holds for every m.

## 1. Results

**Theorem 1.** For all real x, all m ≥ 1 and all |s| ≤ M/4,

(-1)^m P^(2m)(s) ≥ 0,

with strict inequality exactly for 1 ≤ m ≤ n.

**Theorem 2.** The constant 1/4 is optimal for each single m and each x: for every c with 1/4 < c < 3/4 there is a polynomial with real zeros of mutual distance at least M and (-1)^m P^(2m)(cM) < 0.

**Theorem 3 (entire functions).** Let g(x) = c x^k e^(βx) Π (1 - x/z_j) e^(x/z_j) with real c ≠ 0 and β, k ∈ {0, 1}, a finite or infinite product, and real zeros of mutual distance at least M. Then P(s) = g(x+s) g(x-s) satisfies (-1)^m P^(2m)(s) ≥ 0 for all m ≥ 1, all real x and |s| ≤ M/4.

| Sign of (-1)^m d^(2m)/ds^(2m) [p(x+s) p(x-s)] | before | here |
|---|---|---|
| s = 0 | ≥ 0 for all m (classical) | |
| \|s\| ≤ M/4, m = 1 | ≥ 0 [1] | |
| \|s\| ≤ M/4, all m ≥ 2 | open question in [1] | ≥ 0, strict for m ≤ n, constant 1/4 optimal for each m |

Theorem 3 covers sin and cos with M = π, 1/Γ with M = 1, and x^(-ν) J_ν(x) for ν ≥ 1/2 with M = π. A Gaussian factor must be excluded: g(x) = e^(-αx²) with α > 0 has no zeros, but P(s) = e^(-2αx²) e^(-2αs²) is convex for large s.

## 2. Proof of Theorem 1

Let c be the leading coefficient and z_1, ..., z_n the zeros of p. Then P(t) = c² Π_k ((x-z_k)² - t²), so (-1)^m P^(2m)(0) = c² (2m)! e_(n-m)((x-z_1)², ..., (x-z_n)²) with the elementary symmetric polynomial e_(n-m). This is positive for 1 ≤ m ≤ n, because at most one of the numbers x - z_k is 0. For m > n it is 0.

P is even, so let 0 < s ≤ M/4, and let p be monic. D denotes the derivative in w.

**Step 1: a difference of P.** Let A(u) = p(u+2s) and B(u) = p(u-2s) = A(u-4s). Let a_1 < ... < a_n be the zeros of A, A_j(u) = A(u)/(u-a_j), and

c_j = -A(a_j-4s)/A'(a_j).

As 4s ≤ M, the point a_j - 4s lies in [a_(j-1), a_j) (in (-∞, a_1) for j = 1). So A(a_j-4s) is 0 or has the sign (-1)^(n-j+1), while A'(a_j) has the sign (-1)^(n-j). Hence c_j ≥ 0. Partial fractions give

B(u) = A(u) - Σ_j c_j A_j(u),

and the coefficient of u^(n-1) gives Σ_j c_j = 4sn > 0. Since A(u)A_j(t) - A(t)A_j(u) = (u-t) A_j(u) A_j(t),

A(u)B(t) - B(u)A(t) = -(u-t) Σ_j c_j A_j(u) A_j(t).

With u = x+w and t = x-w the left side is P(w+2s) - P(w-2s). So

P(w+2s) - P(w-2s) = -2w S(w), S(w) = Σ_j c_j A_j(x+w) A_j(x-w).   (1)

**Step 2: inverting the difference.** Let E(w) = (P(w+s) + P(w-s))/2. As P is even, E(w) = Σ_m P^(2m)(s) w^(2m)/(2m)!. On polynomials E = cosh(sD)P, and (1) reads sinh(2sD)P = -wS. So 2 sinh(sD)E = -wS, and

E' = (1/(2s)) [z/sinh z]_(z=sD) (-wS).   (2)

The power series in D is a finite sum on polynomials.

**Step 3: imaginary argument.** Put w = iv with real v. Then D = -i d/dv, and z/sinh z becomes ζ/sin ζ with ζ = s d/dv. So (2) gives

Σ_(m≥1) (-1)^m P^(2m)(s) v^(2m-1)/(2m-1)! = (1/(2s)) [ζ/sin ζ]_(ζ=s d/dv) (v S(iv)).   (3)

Here S(iv) = Σ_j c_j Π_(l≠j) ((a_l-x)² + v²) has only nonnegative coefficients. The series ζ/sin ζ = Σ_k b_k ζ^(2k) has only positive coefficients, b_0 = 1, b_1 = 1/6, b_2 = 7/360, .... So all coefficients on the right are nonnegative, which is the claim. The leading term of v S(iv) is 4sn v^(2n-1), and [ζ/sin ζ] carries it to every lower odd power with a positive factor. So the inequality is strict for 1 ≤ m ≤ n. For m > n both sides have no term of degree 2m-1. ∎

**A positive formula.** Let σ_j = Σ_i c_i e_(n-j)((a_l-x)², l ≠ i) be the coefficient of v^(2j-2) in S(iv). Then (3) says, for monic p and 1 ≤ m ≤ n,

(-1)^m P^(2m)(s) = (1/(2s)) Σ_(k=0)^(n-m) b_k s^(2k) (2m+2k-1)! σ_(m+k).

## 3. Proof of Theorem 2

Let S(x) = sin(πx/M). Then S(x+s)S(x-s) = (cos(2πs/M) - cos(2πx/M))/2, so (-1)^m times the derivative of order 2m in s is (1/2)(2π/M)^(2m) cos(2πs/M). This is negative for M/4 < s < 3M/4. The polynomials (πx/M) Π_(k≤N) (1 - x²/(k²M²)) have zeros at mutual distance M and converge to S with all derivatives, locally uniformly. So for large N they violate the inequality at s = cM for the given m and x. ∎

## 4. Proof of Theorem 3

Let g_N be the product over finitely many zeros, increasing to all zeros. Then g_N is e^(β_N x) times a polynomial with real zeros of mutual distance at least M. The exponential changes P only by the positive factor e^(2β_N x). By Theorem 1 the inequality holds for g_N, and it passes to the limit because the convergence is locally uniform in the plane. The product converges, because the separation gives Σ 1/z_j² < ∞. For the examples: consecutive positive zeros of J_ν with ν ≥ 1/2 have distance at least π by Sturm comparison, and the gap across 0 is 2j_(ν,1) ≥ 2π. ∎

## 5. Files and scope

`sim/check.py` tests the inequality, identity (1) and the positive formula in exact rational arithmetic, and shows a violation at s = 0.26 M for 121 zeros. No proof depends on it.

The proofs are not formalized. For a fixed degree n the largest admissible constant in place of 1/4 is not determined here.

## References

1. D. Ireland. An inequality for polynomials with separated real zeros. Hexagon preprint 2612.07625v1, 2026. The question is in Section 8.
