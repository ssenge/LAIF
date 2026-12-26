# A discrete predator-prey model: global stability on two thirds of the conjectured range

*26 December 2026*

**Model.** Prey X and predators Y change from one generation to the next by

X' = (1+r)X / (1 + rX/K + αY), Y' = (1+γX)Y / (1+d), with r, K, α, γ, d > 0.

The model was derived in [1]. For γK > d there is exactly one equilibrium E\* with both species present, X\* = d/γ and αY\* = r(1 - d/(γK)). It is locally stable for γK < 1+2d, and at γK = 1+2d stable oscillations appear by a supercritical Neimark-Sacker bifurcation [1, Theorem 13]. In [1] it is conjectured that E\* attracts every orbit with both species present whenever d < γK < 1+2d. Known are persistence for γK > d, and that there are no cycles of period 2 or 3 [1].

## 1. Results

**Theorem 1.** Let r, K, α > 0. The equilibrium E\* is globally asymptotically stable for all starts X, Y > 0 if

- d ≤ 1 and d < γK ≤ (2+5d)/3, which is two thirds of the conjectured interval, or
- d ≥ 1 and d < γK ≤ d + 2(1+d)/(2+d), which is the fraction 2/(2+d) of the interval.

The range does not depend on r.

| Global stability of E\* | before [1] | here |
|---|---|---|
| d ≤ 1 | conjectured for d < γK < 1+2d | proved for d < γK ≤ (2+5d)/3 |
| d ≥ 1 | conjectured for d < γK < 1+2d | proved for d < γK ≤ d + 2(1+d)/(2+d) |

**Theorem 2 (small steps).** Let the steps be small, so that the map is close to a Lotka-Volterra flow whose orbits are closed curves. Then all orbits in a fixed annulus of these curves move inwards, up to and including the boundary γK = 1+2d. The precise statement is in Section 6.

The proof of Theorem 1 uses a Lyapunov function that couples the predators with a quadratic polynomial of the prey. After the predators are eliminated, the change of this function in one step splits into two parts that do not contain the parameter αY\*. What remains are finitely many polynomial inequalities in at most three variables. They are certified in exact integer arithmetic by the scripts in `sim/`, so the proof is computer-assisted.

## 2. Normal form

```text
x = X/X*, y = Y/Y*, a = rX*/K, b = alpha Y*, e = d/(1+d), c = 1+a+b = 1+r:  x' = c x/(1+ax+by), y' = y(1+e(x-1)).
th = a/(b e). Then gamma K = d+(1+d)/th; the conjecture is th > 1. kap = K/X* = 1+1/(th e).
Put u = e(x-1), w = u+e = e x. New values: capital letters U, W = U+e = e x'. Then y' = y(1+u), and x < kap iff u < 1/th. For y > 0 the new x satisfies x' < c x/(1+ax) <= kap when x <= kap,
so U < 1/th.
```

```text
Lemma 1. x_t < kap for all large t. Proof: x' < cx/(1+ax), which is increasing in x and fixes kap; so x_t <= kap gives x_{t+1} < kap. If x_t > kap for all t,
then 1+e(x_t-1) >= 1+e(kap-1) > 1, y_t -> infinity, and x_{t+1}/x_t -> 0, a contradiction. QED

Lemma 2. Let W be continuous on S = (0,kap] x (0,inf), with compact sublevel sets in S, and W(x',y') < W(x,y) on S except at (1,1). Then (1,1) is GAS.
Proof: S is invariant and absorbs every orbit (Lemma 1). An orbit in S stays in a compact sublevel set; W decreases to a limit, so W is constant on the
omega-limit set, which is invariant; hence it is {(1,1)}. W attains its minimum over S, and only (1,1) can be a minimizer; compact sublevel sets then give stability
(for kap > 1 the point (1,1) is interior to S). QED
```

## 3. The Lyapunov function

Let th0 = max(3/2, 1+d/2). The two cases of Theorem 1 say exactly that th ≥ th0.

```text
C(u) = 1+m u+q u^2, C0 = C(-e) = 1-m e+q e^2, and
  T0(u) = q u^3/3+(m-q e)u^2/2+C0 u-e C0 ln x     (so dT0/du = u C(u)/(u+e)),
  T1(u) = -e ln x+(1-m)u+rho u^2,
  W = T0(u)/b + T1(u) + y C(u) - ln y.
Coefficients:
  d <= 1 (e <= 1/2):  q = 1, m = max(3/4, 1-4e), rho = -1/4+(e/2)(th-3/2).
  d >= 1:  rho = th/2-1 and (m,q) = (.77,.95), (.8,.85), (.8,.8), (.8,.7) for e in [1/2,2/3], [2/3,3/4], [3/4,6/7], [6/7,1).
C > 0 as m^2 < 4q. W -> inf as x -> 0 (coefficient of -ln x: e C0/b+e > 0), y -> 0, y -> inf. So sublevel sets in S are compact.

Exact increment. Let z = x/X-1 = w/W-1 (X the new x) and E = (1+u)C(U)-C(u). From by = c x/X-1-ax:  by = z+b(w/W)(1-th U). Hence
  b[W(new)-W(old)] = (I) + b (II),
  (I) = T0(U)-T0(u)+z E,
  (II) = (1-m)(U-u)+rho(U^2-u^2)+e ln(w/W)-ln(1+u)+(w/W)(1-th U)E.
b occurs nowhere else. Claim, for all u, U in (-e, 1/th] and th >= th0:  (I) < 0 if u != U;  (II) <= 0;  (II) < 0 if u = U != 0.
(The set of pairs (u,U) in the claim is larger than what the map produces.) The claim gives Theorem 1: if x = X = 1, then by = b, y = 1.
```

## 4. Reduction to polynomial inequalities

```text
For fixed (u,U), (II) is affine in th (rho is affine in th). The admissible th form [th0, 1/max(u,U)], or [th0, inf) if u, U <= 0. So (II) <= 0 is needed only for
  (A) th = th0;  (B) th = 1/U, 0 < U <= 1/th0, u <= U;  (C) th = 1/u, 0 < u <= 1/th0, U <= u;
  (D) u, U <= 0: the th-derivative rho'(U^2-u^2)-(w/W)UE is <= 0, with rho' = e/2 (d <= 1), 1/2 (d >= 1).
(D) for d <= 1 by hand. u = -g, U = -G: -E = G(m-G)+g(1-m-mG+G^2)+g^2. Here 1-m-mG+G^2 > 0 (m = 3/4: negative discriminant; m = 1-4e: >= 4e-G >= 3e), and G <= e < m, so -E >= G(m-G) >= 0.
If G <= g the claim is clear. If G > g then w > W, and it suffices that G^2(m-G) >= (e/2)G^2, i.e. m >= 3e/2, true for e <= 1/2 (and for m = 1-4e, e <= 1/16). QED

Rational bounds for the logarithm (logs.py; the derivative of the difference is z^k/((1+z)(..)^2), k odd, resp. -z^4/..; both sides vanish at z = 0):
  ln(1+z) <= up21 = z(6+z)/(6+4z), ln(1+z) <= up32 = z(30+21z+z^2)/(3(10+12z+3z^2)), ln(1+z) <= up43 (next convergent), all for z > -1, strict for z != 0;
  ln(1+z) >= 3z(2+z)/(6+6z+z^2) for z >= 0.
For d <= 1: ln(w/W) is bounded by up21 (in (B): the lower bound for ln(W/w), W >= w), and
-ln(1+u) <= -u+u^2(3+u)/(6(1+u)) for u > -1, strict for u != 0 (the difference vanishes at 0 and has the derivative u^3/(3(1+u)^2)). For d >= 1 write e ln(w/W)-ln(1+u) = e ln[w/((1+u)W)]+(1-e)ln(1/(1+u))
and use up32 in (A), up21 in (B), (C). The certificates show that the rational majorants of (II) are <= 0. The bound for ln(1/(1+u)) is strict for u != 0, so (II) < 0 for u = U != 0.
(For th strictly between: affine in th with values < 0 at both ends; for u = U < 0: (A) and (D).)
```

## 5. The certificates

```text
bern.py: a polynomial with rational coefficients is >= 0 on a box if all its Bernstein coefficients are >= 0; otherwise the box is bisected. Integer arithmetic, no floating point in a decision.
All inequalities (II) degenerate quadratically at u = U = 0; this is removed by the charts U = uk and u = Uk (0 <= k <= 1 or larger), and dividing by monomials. Further charts treat e -> 0 and 1-e -> 0.

(I), d <= 1, by hand (certI.py checks the algebra). With dl = U-u = sW, s < 1, h(t) = t-ln(1+t):  W (I)/dl^2 = A0-be W+sW(1+W/3)-(e C0/W) h(-s)/s^2,
A0 = 1-m+e(2-m+e), be = (4-m+e)/2, and h(-s)/s^2 > 3/(6-4s) (up21; for s = 0 the value is 1/2). By the inequality of means this is < 0 if
G > 0 and 3G > kp(6-4s), where kp = A0^2/(4eC0) and G = be-s(1+W/3). For 0 <= s < 1, W <= 2/3+e gives G >= be-s(11/9+e/3), and the condition is affine in s:
  be > 2kp (s = 0) and 3(be-11/9-e/3) > 2kp (s = 1). For s < 0, G >= be-s, and be > 2kp, kp < 3/4 suffice. These three inequalities in e are certified on (0,1/16] and [1/16,1/2] by certI.py. QED
(I), d >= 1: rational majorant with up43, certD.py part I. Strict for u != U because up43 is strict and C0 > 0.

(A), d <= 1 (certA.py, th = 3/2). With dl = U-u and mu = 1-m, the majorant of -W (II) is
  N = c0+b0 dl+(a+3e/(2(3w+dl)))dl^2+a3 dl^3,  c0 = w u^2 S/(3(1+u)), b0 = u beta/(3(1+u)), a3 = 1/4+(3/2)w(1+u) > 0,
  with S, beta, a the polynomials in certA.py (function parts; the identity is checked symbolically). Certified: S >= 0, beta >= 0. Then:
  u, dl >= 0: a+a3 dl+3e/(2(3w+dl)) >= 0.   dl = -sw <= 0 <= u: polynomial in (u,s,e), charts s = uk, u = sk.   u, dl <= 0: b0 dl >= 0 and the rest is >= 0.
  u = -et <= 0 <= dl: (i) dl = e^2 t g, 0 <= g <= 2, charts g = vk, v = gk with v = 1-t;  (ii) dl >= 2e^2 t, where c0 is dropped.
(B), (C), d <= 1: certBC.py.  (A)-(D), d >= 1: certD.py, pieces 1 to 4 (the e-intervals above), in the variable n = 1/th0, e = 2(1-n)/(2-n), 1-e = n/(2-n), 0 < n <= 2/3.
  Positive u, U are n times a number in [0,1], negative ones -e times one. Near u = U = -e the chart w = Wk is used; in piece 4 also n = ks, k = ns (e -> 1).
  Denominators are certified to have a fixed sign.

How to run (each about 45 s or less on one core): certI.py, certA.py, certBC.py, certD.py 1, certD.py 2, certD.py 3, certD.py 4 IDA1BC, certD.py 4 A2, logs.py. Each prints its certified inequalities and stops with an error if one fails.
```

## 6. Small steps

**Theorem 2, precise form.** Let e = εD, b = εB and a = θε²BD in the normal form, and H = D(x - 1 - ln x) + B(y - 1 - ln y). For all 0 < h₀ < h₁ and all B, D, τ₁ > 0 there is ε₀ > 0 such that for 0 < ε < ε₀ and 1 ≤ θ ≤ 1+τ₁ every orbit that starts in h₀ ≤ H ≤ h₁ reaches H < h₀.

```text
e = eps D, b = eps B, a = th eps^2 BD, eps -> 0; p = ln x, q = ln y, u = D(x-1), v = B(y-1). The flow limit is p. = -v, q. = u, with H = D(x-1-p)+B(y-1-q).
Let G = uv/2+(D^2/2)(x^2/2-2x+p)-(B^2/2)(y^2/2-2y+q)-B^2(y-q). Then for th = 1 (m3.py, symbolic):
  (H+eps G)(new)-(H+eps G)(old) = eps^3 T3+O(eps^4)  [the orders eps, eps^2 vanish identically],
  T3 = B^2u^2/2-BDv^2/2-(5/6)Bu^3-Dv^3/6-B^2uv+BDuv+Bu^2v-(3/2)Buv^2-uv^3/2.
Averages <.> over a cycle: u f(v) and v f(u) average to 0, since q. = u, p. = -v. From the derivatives of uv, u^2v, uv^2 (u. = -(D+u)v, v. = (B+v)u):
  B<u^2> = D<v^2>,  B<u^3> = 2<u^2v^2>,  D<v^3> = 2<u^2v^2>.  Hence <T3> = -(5/3+1/3)<u^2v^2> = -2<u^2v^2> < 0 on every cycle.
For th = 1+tau there is the extra second-order term -tau B u^2, average negative.
Conclusion. On the larger annulus h0/2 <= H <= 2h1 let F1, F2 solve the cohomological equations (derivative along the flow) F. = <.>-(.) for T3 and -Bu^2. Then
V = H+eps G+eps^2 F1+eps tau F2 changes per step by -2eps^3<u^2v^2>-eps^2 tau B<u^2>+O(eps^4+eps^3 tau), which is at most -const eps^3 for eps < eps0(h0,h1,B,D,tau1)
and all 0 <= tau <= tau1. As V-H = O(eps), an orbit that starts in h0 <= H <= h1 cannot leave through the outer boundary, and it reaches H < h0. QED
```

## 7. Files

- `sim/logs.py`, `sim/certI.py`, `sim/certA.py`, `sim/certBC.py` and `sim/certD.py` are the exact certificates of Sections 4 and 5; `sim/bern.py` is the common routine.
- `sim/m3.py` checks the expansion of Section 6 symbolically.
- `sim/verify.py` tests the decrease of W on random parameters and states with the original map, in floating point. No proof depends on it.

## 8. Scope

The proofs are not formalized. Theorem 1 depends on the exact computer certificates of Section 5. The conjecture is open for 1 < θ < 3/2 (d ≤ 1) and 1 < θ < 1 + d/2 (d ≥ 1), where γK = d + (1+d)/θ. Theorem 2 makes no statement that is uniform for h₀ → 0 or h₁ → ∞.

## References

1. S. H. Streipert, G. S. K. Wolkowicz, M. Bohner. Derivation and analysis of a discrete predator-prey model. Bulletin of Mathematical Biology 84, 67, 2022. doi:10.1007/s11538-022-01016-4.
