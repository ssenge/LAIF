# Sequential calibration: tighter explicit bounds on the minimax exponent

_27 December 2026_

Limits: stated as of v1 of [736] (arXiv, 18 December 2026) and conditional on it. The bounds use Theorem 1.6 and Lemmas 5.3, 5.5, 5.6, 6.1 and 6.5 of [736], with the short derivations around them (Theorem 5.1 and the proof of Theorem 1.7 there); these are not re-proved here. [736] states Lemmas 5.3, 5.5 and 5.6 only for β = 77/100 and its own density; they are used here for β = 309/400 and another density, by the same argument, and [proof.md](proof.md) lists the properties needed. The gains are small: about 0.0009 in the upper bound and 0.0001 in the lower bound. The exact value of γ\* is not determined.

A forecaster announces a probability for each of T binary outcomes, one after the other, and pays the cumulative ℓ1 calibration error: the sum over all announced values p of |Σ (outcome − p)|, taken over the rounds in which p was announced. [736] shows that the optimal expected error is T^(γ\* + o(1)), with the same exponent γ\* for adaptive and oblivious adversaries, and expresses γ\* through a finite game. For a rule w that assigns a positive weight to every nonempty prefix over [n], let

    W(n,h) = inf_w max_{x in [n]^h} (1/2) ( Σ_{i in I₊(x)} w(x_1..x_i) + Σ_{i in I₋(x)} 1/w(x_1..x_i) ),

where I₊(x) is the set of steps i whose rank x_i is below all later ranks, and I₋(x) the set of steps whose rank is above all later ranks. Then γ\* is the supremum of log(n W(n,h))/log(n² h) over n ≥ 2 and h ≥ 1. W_pre(n,h) ≥ W(n,h) is the version in which play may stop after any number k ≤ h of steps. Two concurrent works give 0.5548 ≤ γ\* ≤ 0.655738 [737] and 0.5711468219 < γ\* ≤ 3000/4703 [738]; the bounds of [736] are tighter than both, and it leaves the value of γ\* inside its interval open.

## Result

| Quantity | Previous best bound | This folder |
|---|---|---|
| Upper bound on γ\* | 200/329 = 0.60790... [736] | 400/659 = 0.60698... |
| Lower bound on γ\* | 0.58008 [736] | 0.58018 |
| W_pre(n,h), all n, h ≥ 1 | min(n, (n h⁴)^(25/154)) [736] | min(n, (n h⁴)^(50/309)) |

**Theorem 1 (upper bound).** For all n, h ≥ 1, W_pre(n,h) ≤ min(n, (n h⁴)^(50/309)). Hence γ\* ≤ 400/659 < 0.60699. By Theorem 1.1 of [736], the efficient anytime forecaster given there, unchanged, therefore has expected error at most T^(400/659 + o(1)) against every adaptive adversary.

**Theorem 2 (lower bound).** γ\* > 0.58018. By Theorem 1.1 of [736], an oblivious adversary therefore forces expected error at least T^0.58018 for all large T.

**Theorem 3 (variational inequality).** Let g be the standard Gaussian measure in the plane with coordinates (c,d). Let P be a polynomial in one variable, V(u) = 2P''(u) + 2P'(u)² − u P'(u), and let φ(c,d) be a nonzero polynomial that is odd in d. With N, A and B the integrals over d > 0 of φ², |∇φ|² and V(c−d) φ² against g,

    (5 − 7γ*) N ≤ A + (2γ* − 1) B.

**Proposition 4 (range of the walk estimate).** Theorem 3 rests on one estimate for two random walks (Lemma 6.1 of [736]). That estimate holds with γ\* replaced by 7/12, so no lower bound above 7/12 = 0.58333... can be derived from it alone.

To our knowledge, Theorems 1 to 3 are new as of v1 of [736].

The upper bound keeps the scheme of [736], in which intervals attached to rank sequences grow and their endpoints move at a rate θ. There the volume that is tracked comes from a fixed sampling law; here the density and the rate θ are optimized together, as piecewise quadratic functions with rational coefficients, and this raises β from 77/100 to 309/400 in the bound γ\* ≤ 2/(2 + 2β − 1/4). For the lower bound, [736] tests the walk estimate against a family of Gaussian laws. Testing it against exponentials of polynomials gives the eigenvalue-type inequality of Theorem 3, and a quartic P with a polynomial φ of 16 terms gives 0.58018.

## Proof

See [proof.md](proof.md).

## Certificates

The folder [certificates](certificates/) holds the finite computations. They need only the Python standard library, use exact rational arithmetic and take a few seconds.

| File | Content |
|---|---|
| [upper_cert.json](certificates/upper_cert.json) | Theorem 1: β = 309/400, s = 3/10 and the Bernstein coefficients of the density f (12 quadratic pieces on [3/10, 1/2]) and of the function P (28 quadratic pieces on [3/10, 309/400]) |
| [verify_upper.py](certificates/verify_upper.py) | checks the total mass, the signs of f and P and the polynomial inequalities (c), (d), (e), (g) of proof.md by Bernstein expansion with bisection (474 boxes for (e)), then prints the bound 400/659 |
| [lower_cert.json](certificates/lower_cert.json) | Theorem 2: the coefficients of P and φ |
| [verify_lower.py](certificates/verify_lower.py) | computes N, A, B in the form a + b/√(2π) with rational a, b, encloses π between rationals and checks that the resulting bound exceeds 0.58018 |

Run them inside that folder:

    cd certificates
    python3 verify_upper.py
    python3 verify_lower.py

## Status and checks

Proof.paper: complete written proof (Theorems 1 to 3 and Proposition 4), conditional on the results of [736] named under Limits, with exact rational certificates for the finite computations in Theorems 1 and 2. No part is formalized in Lean. The inequalities of the upper certificate were also confirmed by a second exact method (Sturm sequences), and the integrals of the lower certificate by a separate symbolic computation and by numerical quadrature; the value obtained in Theorem 2 is 0.580181....
