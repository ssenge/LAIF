# A sharper constant: EC < 0.5858·t_com

*28 December 2026*

Setting and notation as in the [README](README.md): the kernel k(x,y), the potential H(beta), I_s, g, mu, rho(nu) and the scaling T = t_com = 1 are those of Section 3 there. The proof of Theorem 1 there works for other functions f. Here f is a polynomial. Its concavity condition uses the triangle inequality for commute times and is verified by a computer with outward rounding.

**Theorem 9.** For every finite irreducible reversible chain with any stationary law

EC ≤ t_com/ρ₁ < 0.5858·t_com, where ρ₁ = ∫₀^∞ e^(-s f(s)) (1 + 2f'(s)) ds and f(u) = 1 + u/2 + (11/50)u² + (53/100)u³ + (9/25)u⁶ + (1/10)u⁷.

Here 1.70721852 < ρ₁ < 1.70721853, so 1/ρ₁ < 0.5857481. The same bound holds for the mean consensus time of the voter model from arbitrary initial opinions.

## 1. The function and the derivatives of H

```text
f(u) = 1 + u/2 + (11/50)u^2 + (53/100)u^3 + (9/25)u^6 + (1/10)u^7.
All coefficients are >= 0, so f, f', f'' and X(u) := (u f(u))' = f(u) + u f'(u) are nondecreasing and convex on [0,oo); f >= 1, f' >= 1/2.
k, g, I_s, H and rho(nu) are as in the README (T = 1), now with this f, and q = |beta|. The number rho_1 is the one of Theorem 9.

Derivatives. Let beta != 0. I_s >= sq, the derivatives of I_s in beta are polynomials in s with coefficients bounded on bounded sets of beta,
and for s < 1, d_xI_s - s = O(s^2), d_x^2 I_s = O(s^2). So H can be differentiated twice in beta_x under the integral, also at beta_x = 0
(one-sided), and
    d_x^2 H = - int_0^inf e^{-I_s} j(s) ds,   j(s) = ((d_xI_s)^2 - d_x^2 I_s)/s^2.
On {q = 1} H is bounded, so H(l beta) = l H(beta) - l q ln l shows that H is continuous at 0 with H(0) = 0.
```

## 2. Concavity

```text
Lemma 9. H is concave in each coordinate beta_x on [0,oo).
Proof. The scaling rule gives d_x^2H(l beta) = d_x^2H(beta)/l. So it suffices to show d_x^2H(beta) <= 0 for q = 1; continuity at 0 covers beta = 0.
Let q = 1, fix x, and write k_y = k(x,y), g = g(x) = sum_y beta_y k_y, G_y = g(y). All of these lie in [0,1].

(a) |G_y - g| <= 1 - k_y. From |xi_x|^2 = (k(x,x)-1)/2 + r and <x,y> = (k(x,y)-1)/2 + r we get R(x,y) = (k(x,x)+k(y,y))/2 - k(x,y).
The triangle inequality R(x,z) <= R(x,y) + R(y,z) for commute times reads k(y,z) - k(x,z) <= k(y,y) - k(x,y) <= 1 - k_y. Take the mean over z
with weights beta_z: G_y - g <= 1 - k_y. Exchange x and y for the other sign.

(b) A bound for j. With t = sg and W = s sum_y beta_y k_y f'(sG_y),
    d_xI_s = s(f(t) + W),   d_x^2 I_s = s^2 [ 2f'(t) k(x,x) + s sum_y beta_y k_y^2 f''(sG_y) ].
If g = 0 then beta_y k_y = 0 for all y and j = 1 - k(x,x) >= 0. Let g > 0. As f' >= 1/2, W >= t/2, so
    (f+W)^2 = (f+t/2)^2 + (W-t/2)(2f+W+t/2) >= (f+t/2)^2 + (2f+t)(W-t/2).
By (a), k_y^2 f'' = k_y f'' - k_y(1-k_y) f'' <= k_y f'' - k_y |G_y-g| f''. Also k(x,x) <= 1. Put a = f''(0) = 11/25 and
b(t) = (f(t)+t/2)^2 - 2f'(t) - a t, a polynomial with b(0) = 0, and use t = s sum_y beta_y k_y:
    j(s) >= s sum_y beta_y k_y Q(s; g, G_y),
    Q(s;g,G) = |G-g| f''(sG) - f''(sG) + a + (2f(sg)+sg)(f'(sG) - 1/2) + b(sg)/(sg).

(c) The weight. From here on R(s) is the integral below, not the commute time R(x,y); S is a number, not the support of mu; r is a variable.
k is positive semidefinite and k(x,x), k(y,y) <= 1, so g^2 = (sum_z k(x,z) beta_z)^2 <= sum_{z,z'} beta_z beta_z' k(z,z') = sum_z beta_z g(z),
and in the same way G_y^2 <= sum_z beta_z g(z). Fix y, G = G_y, m = max(g,G)^2, I0(s) = s f(sm). By Jensen's inequality for the convex nondecreasing X,
    I_s' = sum_z beta_z X(s g(z)) >= X(s sum_z beta_z g(z)) >= X(sm) = I0'(s).
So w(s) = e^{-(I_s - I0(s))} is positive and nonincreasing. Let R(s) = int_0^s r e^{-I0(r)} Q(r;g,G) dr. Then, for every S > 0,
    int_0^S e^{-I_s} s Q ds = int_0^S w dR = w(S)R(S) + int_0^S R d(-w) >= 0,  provided that
    (C)  R(s) >= 0 for all s >= 0 and all g, G in [0,1]     (b(t)/t is read as b'(0) = 17/25 at t = 0).
Let S -> oo. Multiply by beta_y k_y >= 0 and sum over y: -d_x^2H = int e^{-I_s} j ds >= 0.

(d) Proof of (C), by computer with outward rounding (sim/sharper/C.cpp). [0,1]^2 is divided into 20797 squares. On a square [g0,g1] x [G0,G1] m is replaced by
max(g0,G0)^2; (c) allows this. On a step [l,r] of s, Q is at least
    a - (1-D) f''(rG1) + (2f(lg0)+lg0)(f'(lG0)-1/2) + b+(lg0) - b-(rg1),
D the smallest |G-g| on the square and b(t)/t = b+(t) - b-(t) with coefficients >= 0 in b+ and b-. A positive bound is multiplied by the lower value
e^{-I0(r)}(r^2-l^2)/2 of the integral of the weight, a negative one by the upper value e^{-I0(l)}(r^2-l^2)/2. The steps have length 1/512 up to s = 8, then ratio 1.0078125 (4363 steps). All partial sums are >= 0. Inside a step the
lower bound of R is monotone, so R >= 0 there as well. At S = 64.38 the sum is >= 5.8e-4, and for s > S,
Q >= -f''(s) - b-(s), so beyond S the function R falls by at most int_S^inf s e^{-s}(f''(s)+b-(s)) ds < 1e-16. QED
```

## 3. The drift

```text
Lemma 10. rho(nu) >= rho_1 = int_0^inf e^{-s f(s)}(1+2f'(s)) ds, and 1.70721852 < rho_1 < 1.70721853.
Proof. Put Y = 2f' - 1, so Y(0) = 0, X(0) = 1. Suppose B is continuous, bounded and piecewise continuously differentiable on [0,oo) with
    (i)  Y(s) - Y(u) <= B(s)(X(s) - X(u)) for 0 <= u <= s,      (ii)  2 + Y(s) - B(s)X(s) + B'(s) >= 0.
Put u = s g(x) <= s in (i) and take the mean M over x with law nu. With J(s) = s M f(sg), J' = M X(sg):
    1 + 2M f'(sg) = 2 + M Y(sg) >= 2 + Y - BX + B J'.
J(0) = 0 and J >= s, so integration by parts gives rho(nu) >= B(0) + int e^{-J}(2 + Y - BX + B') ds. By (ii) and J(s) <= s f(s) this is at least
    B(0) + int e^{-s f(s)}(2 + Y - BX + B') ds = int e^{-s f(s)}(2 + Y) ds = rho_1,
where the same integration by parts was used for s f(s), whose derivative is X.

Choice of B. On [0,2] B is linear between the nodes B(j/10), j = 0,...,20:
    0.9147 1.3013 1.4506 1.4903 1.4928 1.4919 1.4887 1.4795 1.4602 1.4284 1.3839 1.3305 1.2710 1.2097 1.1490 1.0904 1.0351 0.9833 0.9353 0.8909 0.8500.
Let phi = Y/(X-1), the slope from u = 0, phi(0) = 22/25. For s >= 2 let B = phi + e, e(s) = delta(1 - 20(s-2))_+, delta = 17/20 - phi(2) = 17/20 - 3029/3566 < 0.00059.
B is continuous at 2.
(i) on [0,2]: for a polynomial p = sum p_i u^i with p_i >= 0, (p(s)-p(u))/(s-u) = sum p_i sum_{m<i} s^m u^{i-1-m} is nondecreasing in s and u. So on a
rectangle of (s,u) the difference B(s)(X(s)-X(u))/(s-u) - (Y(s)-Y(u))/(s-u) is at least its value with the smallest B, the lower corner for X and the
upper corner for Y. (ii) on [0,2] is treated in the same way on intervals of s. Bisection with outward rounding gives both (sim/sharper/B.cpp).
s >= 2, exact fractions (sim/sharper/tail.py): phi' < 0 on [3/2,oo) and 3/2 - phi + phi' > 0 on [2,oo) (after the shifts u = 3/2+x and u = 2+x the numerators have
coefficients of one sign), phi > 17/20 > phi(2) on [0,3/2], and delta X(41/20) + 20 delta < 0.21.
(i): phi(u) >= phi(s) for 0 <= u <= s, that is Y(u) >= phi(s)(X(u)-1); subtract from Y(s) = phi(s)(X(s)-1), and use B >= phi.
(ii): phi X = Y + phi, so 2 + Y - BX + B' = 2 - phi + phi' - eX + e' >= 1/2 - delta X(41/20) - 20 delta > 0 for 2 < s < 41/20, and >= 1/2 for s > 41/20.
The number rho_1: midpoint rule on [0,4] with 2^20 steps, an interval bound of the second derivative, and the tail bound e^{-4f(4)}, which holds
because 1 + 2f' <= f + s f' for s >= 2 (sim/sharper/B.cpp). QED
```

## 4. Conclusion

```text
Proof of Theorem 9. In Lemma 3 of the README f enters only through f(0) = 1, the convexity of f, f' >= 1/2 and the concavity of H, which is Lemma 9 here; the
substitution s -> s/q is unchanged. The summation uses Lemma 9, (E) and the continuity of H at 0. With Lemma 10 the drift of F is <= -rho_1 before consensus,
and F falls by at most 1 in total. So rho_1 EC <= 1 for T = 1, and 1/rho_1 < 0.5857481. QED
```

## 5. Scope

The proof is computer-assisted: condition (C), the inequalities (i) and (ii) on [0,2] and the value of ρ₁ rest on interval arithmetic in double precision with outward rounding, and the polynomial inequalities used for s ≥ 2 on exact fractions. Theorem 1 of the README, with the constant 0.6160, needs a computer only for the value of one integral.

- `sim/sharper/C.cpp` proves condition (C).
- `sim/sharper/B.cpp` proves (i) and (ii) on [0,2] and encloses ρ₁.
- `sim/sharper/tail.py` proves the statements for s ≥ 2 in exact fractions.
- `sim/sharper/ivl.h` holds the interval arithmetic. Compile with `clang++ -O2 -std=c++17 -ffp-contract=off`.
