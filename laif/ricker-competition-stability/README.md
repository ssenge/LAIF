# Planar Ricker competition: no 2-cycles beside a stable coexistence point, and global stability beyond r = 2

*26 December 2026*

**Model.** Two competing species in discrete generations, F(x,y) = (x e^(r-x-ay), y e^(s-y-bx)) with r, s, a, b > 0. Write X = r-x-ay, Y = s-y-bx, c = ab. Let w\* = (p,q) be a positive fixed point.

**Question.** If w\* is locally asymptotically stable, does every orbit that starts with both species present converge to it? This is an open conjecture [1, 2]. It holds for r, s ≤ 2 [1], and for r ≥ 2 under an additional explicit condition [2, Theorem 2.14], which requires b·e^(r-1) < s.

## 1. Results

Local asymptotic stability forces c < 1. If c > 1, then DF(w\*) has an eigenvalue above 1; if c = 1, then w\* lies on a line of fixed points. For c < 1 let

(LS) p < 2, q < 2 and J := c·p·q/((2-p)(2-q)) < 1.

This is linear stability of w\*, and the only way to lose it is an eigenvalue -1.

**Theorem 1 (2-cycles, exact).** Let c < 1. F has a 2-cycle in the open quadrant if and only if p ≥ 2 or q ≥ 2 or J > 1. So a stable w\* never coexists with a 2-cycle in the open quadrant, and the period doubling of w\* at J = 1 (p, q < 2) is supercritical along the whole stability boundary: the small 2-cycle exists only on the unstable side and is stable near the bifurcation. The subcritical period doubling observed numerically in [4] is a different transition: there a second eigenvalue passes -1 at a coexistence point that is already unstable.

**Theorem 2 (no attractor with one species).** Let c < 1. Every invariant probability measure on an axis without mass at 0 is repelling in the direction of the missing species, however irregular the dynamics on the axis is. There is a compact invariant set A in the open quadrant that attracts every compact subset of the open quadrant.

**Theorem 3 (global stability for r > 2 > s).** Let c < 1. An explicit iteration of bounds (Section 5), which starts from x ≤ e^(r-1), ends in a one-variable inequality. If this inequality holds, then w\* is globally asymptotically stable on the open quadrant. The criterion covers all cases with r > 2 of [2, Theorem 2.14], and further ones, for example (r,s,a,b) = (4, 0.9, 3.5, 0.12).

**Corollary 4 (closed form, s ≤ 1).** Let r > 2, s ≤ 1, s > br, c < 1, 0 < ρ < 2 with ρ = r-as, and t₀ = (2-s)(2-ρ)/(2-s+(r-2)/a). If b·e^(r-1) < s and c·e^(ρ-1+t₀) ≤ t₀, then w\* is globally asymptotically stable.

How much of the region (LS) with r > 2 > s is covered, estimated from random parameters (r in [2,6], s in [0,2], ρ in [0,2] uniform, c uniform in [0, min(1, as/r)]), with double precision and outward margins:

| s | [2, Theorem 2.14] | Theorem 3 |
|---|---|---|
| s ≤ 1 | 14% | 98% |
| 1 < s < 2 | 11% | 86% |

## 2. Proof of Theorem 1

Let c < 1. Then r = p+aq, s = q+bp, and w\* is the only solution of X = Y = 0. DF(w\*) = I-M with M = [[p, ap],[bq, q]]. M has two different positive eigenvalues, since (p-q)²+4cpq > 0 and det M = pq(1-c) > 0. Both are below 2 exactly under (LS).

```text
Proof. For a 2-cycle, multiplying the steps gives X1+X2 = 0 = Y1+Y2. As c < 1 the mean of the two points is w*:
(x,y) = (p+ξ, q+η), (p-ξ, q-η), |ξ| < p, |η| < q. Then X1 = -ξ-a η = ln((p-ξ)/(p+ξ)), i.e.
  f_p(ξ) = a η,  f_q(η) = b ξ,   f_p(t) := 2 artanh(t/p) - t.                         (1)
f_p is odd and strictly convex on (0,p), f_p'(0) = 2/p-1, f_p(p-) = infinity.
None: let p,q < 2, J ≤ 1. Then f_p(t) > (2/p-1)t > 0 for t > 0. By (1) ξ, η are nonzero of equal sign, without loss of generality positive.
Multiply: c ξ η = f_p(ξ) f_q(η) > (2/p-1)(2/q-1) ξ η ≥ c ξ η. Contradiction.
Existence: on 0 < η < q let ξ1(η) be the largest root of f_p(ξ1) = a η and ξ2(η) = f_q(η)/b. As η -> q,
ξ2 -> infinity and ξ1 < p. For small η > 0, ξ1 > ξ2: if p > 2, ξ1 -> ξ0 > 0 (positive zero of f_p) while
ξ2 -> 0; if p = 2, ξ1 ~ const η^(1/3) and ξ2 = O(η); if p,q < 2, J > 1, ξ1 ~ a η/(2/p-1) > (2/q-1)η/b ~ ξ2.
So they cross. Case q ≥ 2 by symmetry.
```

*The period doubling.*

```text
Let A = 2/p-1 and B = 2/q-1, both positive. Expanding (1) (f_p(t) = At + 2t^3/(3p^3)+...) gives for the small cycle
  c - AB = (2/3)( B/p^3 + A^3/(a^2 q^3) ) ξ^2 + O(ξ^4),                                   (2)
with a strictly positive coefficient on the whole boundary AB = c. At J = 1 the eigenvalues of M are λ1 = 2 and λ2 = p+q-2 in (0,2), so DF(w*) has the eigenvalues -1 and 1-λ2 with |1-λ2| < 1. From (2-λ1)(2-λ2) = pq(AB-c) the number μ = λ1-2 = pq(c-AB)/(2-λ2) has the sign of c-AB and crosses 0 at nonzero speed. On the centre manifold the map is u → -(1+μ)u + l·u³ + ..., after removal of the quadratic term, and its small 2-cycle satisfies μ = l·u²(1+o(1)). As u is proportional to ξ with a nonzero factor, (2) gives l > 0. So the 2-cycle exists for μ > 0, and its multiplier is 1-4μ+o(μ) < 1. QED
```

## 3. Proof of Theorem 2

On the x-axis every positive orbit is eventually bounded and bounded away from 0. For an invariant probability measure there without mass at 0 the mean of ln x does not change under F, so the mean of x is r. The mean growth exponent of the missing species is then s-br = q(1-c) > 0. The y-axis is symmetric, with r-as = p(1-c) > 0.

The box K = [0,e^(r-1)]×[0,e^(s-1)] contains F of the closed quadrant. The axes and the open quadrant are each forward invariant. Take P = xy; then P(F(w)) = P(w)e^(X+Y) with a continuous factor. At 0 the exponent X+Y is r+s > 0. Along a positive orbit on the x-axis the averages of X tend to 0 and those of Y to s-br > 0, and the y-axis is symmetric. So at every boundary point some finite sum of the exponents is positive, and by compactness this is uniform. The average Lyapunov theorem [3], which needs continuity but not invertibility, gives a compact absorbing set in the open quadrant, and A is the intersection of its images. QED

## 4. A quadratic function and two increments

**Lemma 1.**

```text
V = b(x-p)^2 + 2c(x-p)(y-q) + a(y-q)^2, positive definite as c < 1. DV := V(Fw)-V(w).
(i) If 2-r+ay > 0, 2-s+bx > 0 and (2-r+ay)(2-s+bx) > cxy, then DV < 0
    unless w = w*. For r > 2 > s this region is
      D = { a(2-s)y > (r-2)(bx+2-s) }.
(ii) Let (sg,ta) = (w+F(w))/2. If sg,ta < 2 and (2-sg)(2-ta) > c sg ta, then DV < 0 unless w = w*.
     So DV < 0 as soon as the midpoint of w and F(w) lies where a fixed point would be stable.
```

```text
Proof. With d = F(w)-w = (d1,d2) and S(w-w*) = (-bX,-aY), S the matrix of V,
  DV = b(d1^2-2X d1) + a(d2^2-2Y d2) + 2c d1 d2.                                            (3)
(i) P = e^X-1, Q = e^Y-1, d1 = xP, x = (r-ay)-X:
  xP^2-2XP = -(2-r+ay)P^2 - P[(X-2)e^X+X+2],
and (X-2)e^X+X+2 has the sign of X (zero at 0, derivative (X-1)e^X+1 ≥ 0), so the last term is ≤ 0. Hence
DV ≤ -[ bx(2-r+ay)P^2 - 2cxyPQ + ay(2-s+bx)Q^2 ], a negative definite form in (P,Q); P = Q = 0 only at w* (x,y > 0).
For r > 2 > s: the product condition is (2-r)(2-s)+(2-r)bx+(2-s)ay > 0, i.e. D, and D gives ay > r-2.
(ii) T = tanh(X/2), U = tanh(Y/2): d1 = 2 sg T, d2 = 2 ta U, and XT ≥ 2T^2 (strict for X != 0), so
DV ≤ -4[ b sg(2-sg)T^2 - 2c sg ta TU + a ta(2-ta)U^2 ], positive definite bracket. QED
```

**Lemma 2 (two exact increments).**

```text
L = ln y - b ln x and E = ln x - a ln y satisfy
  L(Fw)-L(w) = (1-c)(q-y),   E(Fw)-E(w) = (1-c)(p-x).
Proof. Y-bX = s-br-(1-c)y and X-aY = r-as-(1-c)x. QED
So L can fall only while y > q, however irregular x is. This is what replaces control of the chaotic x-dynamics.
```

## 5. Proof of Theorem 3

Let r > 2 > s. By Theorem 2 it suffices to show A = {w\*}.

**Lemma 3 (bounds).**

```text
Let M ≥ max_A x, 0 ≤ m ≤ min_A y. Put Ymax = s if s ≤ 1 and e^(s-1) if s > 1;
  k = q if s ≤ 1,  k = min{ q, Ymax e^((1-c)(q-Ymax)) } if s > 1;
  lam = max_{0<x<=p} x e^((1-c)(p-x)).
Then on A: y ≤ Ymax,  y ≥ k (x/M)^b,  and if m > 0 also x ≤ lam (y/m)^a.
Let S(M,m) be the set of (x,y), 0 < x ≤ M, m ≤ y ≤ Ymax, with these inequalities. Then
  max_A x ≤ M' := sup_S x e^X,    min_A y ≥ m' := inf{ y e^Y : (x,y) in S, y+bx ≥ s }.
Proof. Every point of A is F(z), z in A.
Ymax: y e^Y ≤ e^(s-1). If s ≤ 1, then y ≤ e^(s-1) ≤ 1 on A, t e^(s-t) is increasing there, and the maximum y1 of y
satisfies y1 ≤ y1 e^(s-y1), so y1 ≤ s.
Lower curve: let L take its minimum over A at F(z), z = (x,y) in A. L(z) ≥ L(Fz), so by Lemma 2 y ≥ q, and
min L = ln y+(1-c)(q-y) - b ln x ≥ min_{q<=t<=Ymax}[ln t+(1-c)(q-t)] - b ln M. The bracket is concave, so its minimum is
at an endpoint; for s ≤ 1 it is increasing (1/t ≥ 1 > 1-c), so it is at t = q. This is ln k.
Upper curve: E is maximal at F(z) with x ≤ p, so max E ≤ ln lam - a ln m.
M' is clear. If y is minimal over A at F(z), then y_z ≥ y_z e^Y, so Y ≤ 0. QED
```

**The criterion.** Start with M0 = e^(r-1), m0 = 0 and iterate Lemma 3: M_(n+1) = min(M_n, M'), m_(n+1) = max(m_n, m'). *If S(M_n,m_n) is contained in D for some n, then w\* is globally asymptotically stable on the open quadrant.* This is a condition in one variable: for each x in (0,M] test the lowest admissible y.

```text
Proof. A lies in S(M_n,m_n), so in D. Let V be maximal over A at z = F(z'), z' in A. V(z') ≤ V(z), so by Lemma 1 (i)
z' = w*, z = w*, V ≤ V(w*) = 0 on A and A = {w*}. A one-point attractor of all compact sets is asymptotically stable. QED
```

Linear stability is not assumed: since w\* lies in S(M_n,m_n), the hypothesis implies it. By symmetry there is the version with r < 2 < s.

**The condition of [2, Theorem 2.14] for r > 2.** With e0 = b·e^(r-1) it reads e0 < s and (s-e0)·e^(s-e^(s-1)-e0) > ((r-2)/a)·(e0/(2-s)+1), for a stable w\*; then s < 2 by (LS). In the first step y ≥ s-bx ≥ s-e0, and y·e^(s-y-bx) is unimodal in y, so its infimum is taken at an end of the range of y. Hence m1 ≥ min(s-e0, e^(s-1)·e^(s-e^(s-1)-e0)) ≥ (s-e0)·e^(s-e^(s-1)-e0), because s-e0 ≤ s ≤ e^(s-1). By the condition a(2-s)m1 > (r-2)(b·e^(r-1)+2-s), so S(M1,m1) lies in D. For r = 2 > s the set D is the whole open quadrant and Lemma 1 (i) alone gives global stability. QED

## 6. Proof of Corollary 4

```text
Proof. Let M = max_A x, m = min_A y, t = a(s-m). As in Lemma 3 (y -> y e^(-y) increasing on [0,1]) m ≥ m e^(s-m-bM), so
m ≥ s-bM, t ≤ abM. Also M ≤ e^(r-1-am) = e^(rho-1+t). Hence h(t) := c e^(rho-1+t)-t ≥ 0, and t ≤ abe^(r-1) < as.
h is convex, h(as) < 0, h(t0) ≤ 0, t0 < as (since t0 < 2-rho < as). So h < 0 on (t0,as] and t ≤ t0.
Then cM ≤ c e^(rho-1+t0) ≤ t0, i.e. bM ≤ t0/a, and for (x,y) in A
 a(2-s)y - (r-2)(bx+2-s) ≥ (2-s)(as-t0) - (r-2)(t0/a+2-s) = (2-s)(2-rho) - t0(2-s+(r-2)/a) = 0.
So A lies in the closure of D. On that closure, for x,y > 0, 2-r+ay ≥ (r-2)bx/(2-s) > 0 and the form in Lemma 1 (i)
is only semidefinite; but DV = 0 then still forces P[(X-2)e^X+X+2] = 0 and the same for y, so X = Y = 0. The
argument of Theorem 3 applies. QED
```

## 7. Files

- `sim/check_two.py` compares Theorem 1 with numerical 2-cycles, `sim/lemma.py` tests Lemma 1, `sim/check_cor.py` tests Corollary 4, `sim/criterion.py` contains the condition of [2], and `sim/certify.py` evaluates the criterion of Theorem 3 with margins and produces the table.

## 8. Scope

The theorems are proved above; they are not formalized. The average Lyapunov theorem is taken from the literature. For given parameters the criterion of Theorem 3 is evaluated numerically in double precision, not in interval arithmetic; only Corollary 4 is in closed form. The conjecture itself stays open: the rest of (LS) lies near J = 1 and, for 1 < s < 2, mostly at s near 2 or at large r. Theorem 1 says nothing on cycles of length 3 or more. The stability of the 2-cycle is shown near the bifurcation only.

## References

1. S. Baigent, Z. Hou, S. Elaydi, E. C. Balreira, R. Luís. A global picture for the planar Ricker map: convergence to fixed points and identification of the stable/unstable manifolds. Journal of Difference Equations and Applications, 2023. doi:10.1080/10236198.2023.2222855.
2. H. Naderi Yeganeh. PhD thesis, University College London, 2025, Chapter 2; H. Naderi Yeganeh, S. Baigent. New global stability results for the planar Ricker model. Journal of Difference Equations and Applications, 2026. doi:10.1080/10236198.2026.2636481.
3. V. Hutson. A theorem on average Liapunov functions. Monatshefte für Mathematik 98, 267-275, 1984.
4. M. P. Kulakov, G. P. Neverova, E. Y. Frisman. The Ricker competition model of two species: dynamic modes and phase multistability. Mathematics 10(7), 1076, 2022. doi:10.3390/math10071076.
