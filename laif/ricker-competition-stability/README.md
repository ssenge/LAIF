# Planar Ricker competition: local stability implies global stability when one growth rate is at most 1

*26 December 2026*

**Model.** Two competing species in discrete generations, F(x,y) = (x e^(r-x-ay), y e^(s-y-bx)) with r, s, a, b > 0. Write X = r-x-ay, Y = s-y-bx, c = ab. Let w\* = (p,q) be a positive fixed point.

**Question.** If w\* is locally asymptotically stable, does every orbit that starts with both species present converge to it? This is an open conjecture [1, 2]. A parameter region with a positive answer was given in [5]. The answer is yes for r, s ≤ 2 [1], and for r ≥ 2 under an additional explicit condition [2, Theorem 2.14], which requires b·e^(r-1) < s.

## 1. Results

Local asymptotic stability forces c < 1. If c > 1, then DF(w\*) has an eigenvalue above 1; if c = 1, then w\* lies on a line of fixed points. For c < 1 let

(LS) p < 2, q < 2 and J := c·p·q/((2-p)(2-q)) < 1.

This is linear stability of w\*, and the only way to lose it is an eigenvalue -1.

**Theorem 1 (2-cycles, exact).** Let c < 1. F has a 2-cycle in the open quadrant if and only if p ≥ 2 or q ≥ 2 or J > 1. So a stable w\* never coexists with a 2-cycle in the open quadrant, and the period doubling of w\* at J = 1 (p, q < 2) is supercritical along the whole stability boundary: the small 2-cycle exists only on the unstable side and is stable near the bifurcation. The subcritical period doubling observed numerically in [4] is a different transition: there a second eigenvalue passes -1 at a coexistence point that is already unstable.

**Theorem 2 (no attractor with one species).** Let c < 1. Every invariant probability measure on an axis without mass at 0 is repelling in the direction of the missing species, however irregular the dynamics on the axis is. There is a compact invariant set A in the open quadrant that attracts every compact subset of the open quadrant.

**Theorem 3 (one growth rate at most 1).** Let min(r,s) ≤ 1. If w\* is locally asymptotically stable, then it is globally asymptotically stable on the open quadrant. More precisely, global stability holds for c < 1, p, q < 2 and J ≤ 1, so also on the boundary J = 1, and w\* is unstable if p ≥ 2, q ≥ 2 or J > 1. The other growth rate is arbitrary, also where the species alone is chaotic.

**Theorem 4 (an extension to both rates above 1).** Let c < 1, p, q < 2, J ≤ 1 and r > 2, so that s < 2. Let mu ≥ lam be the eigenvalues of M = [[p, ap],[bq, q]], al = mu-p, be = aq. Then w\* is globally asymptotically stable if al(1-al/be) ≤ 1, which is automatic for q ≤ 1 or p ≥ 1, and lam·Ymax ≤ q with Ymax = s for s ≤ 1 and Ymax = e^(s-1) for s > 1. The second condition can be replaced by a weaker one, (B2) in Section 6. The case s > 2 is the mirror image.

**Theorem 5 (an iterative criterion for r > 2 > s).** Let c < 1. An explicit iteration of bounds (Section 5), which starts from x ≤ e^(r-1), ends in a one-variable inequality. If this inequality holds, then w\* is globally asymptotically stable on the open quadrant. The criterion covers all cases with r > 2 of [2, Theorem 2.14].

What remains of the conjecture is 1 < min(r,s) < 2 < max(r,s). The share of the linearly stable cases there that the theorems cover, estimated from random parameters (r in [2,R], s in [1,2], r-as in [0,2] uniform, c uniform in [0, min(1, as/r)]), in double precision:

| | Theorem 4 | Theorem 5 | either |
|---|---|---|---|
| R = 6 | 83.1% | 86.5% | 95.6% |
| R = 30 | 58.2% | 66.3% | 76.2% |

For min(r,s) ≤ 1 the share is 100% by Theorem 3.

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

## 5. Proof of Theorem 5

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

## 6. Proof of Theorems 3 and 4

The two conditions of Theorem 4 are, with th = al/be:

(B1) al(1-th) ≤ 1.

(B2) lam·Ymax ≤ q; or, alternatively, lam ≤ 1 and be·H(Ymax/q) ≥ al·H(1/lam) with H(t) = ln t - lam(t-1).

**Notation and reductions.** Here (p,q) is w\*, and GAS stands for globally asymptotically stable on the open quadrant.

```text
r,s ≥ 2, not both 2, is impossible: aq ≥ 2-p, bp ≥ 2-q would give cpq > (2-p)(2-q); if r = s = 2 the form in
Lemma 1 (i) is only semidefinite, but the terms -P[(X-2)e^X+X+2] dropped in its proof are < 0 for X != 0, likewise for
Y, so DV < 0 off (p,q) still holds. For r,s ≤ 2, not both 2, its condition holds as (2-r)(2-s)+(2-r)bx+(2-s)ay > 0. So let r > 2 > s.
mu, lam are the roots of (p-z)(q-z) = cpq; real, mu > max(p,q), 0 < lam < min(p,q). J ≤ 1 and p,q < 2 give mu ≤ 2. Also
  al(mu-q) = cpq,  mu*lam = pq(1-c),  al < q, al ≤ 2-p.
r > 2 ≥ mu gives aq > mu-p, so al < be, 0 < th < 1.
t = x/p, D = t-1, tau = y/q, B = be(tau-1) = a(y-q), A = al*D. Then X = -pD-B, Y = -q(tau-1) - (mu-q)A/be.
  Z = al ln t - be ln tau,   z = A - B.   Exactly:  Z(Fw)-Z(w) = al X - be Y = -lam z(w).                         (E0)
[Coefficient of D: -al p + al(mu-q) = -al(p+q-mu) = -al lam; of B: -al+q = lam.]
V = b(x-p)^2+2c(x-p)(y-q)+a(y-q)^2, DV = V(Fw)-V(w). A* = the compact invariant set of Theorem 2, that attracts all
compact subsets of the open quadrant. On A*: y ≤ Ymax (Lemma 3).
```

**Logarithmic means.** The change of V has an exact form in which the logarithmic means of the old and the new coordinates play the role of a fixed point.

```text
Let L1 = x(e^X-1)/X, L2 = y(e^Y-1)/Y (value x, y at X = 0, Y = 0): the logarithmic means of old and new coordinate. By (3)
of Section 4, with F(w)-w = (L1 X, L2 Y),
  DV = -[ b L1(2-L1)X^2 - 2c L1 L2 XY + a L2(2-L2)Y^2 ].                                                          (E1)
So DV < 0 unless w = (p,q), as soon as L1 < 2, L2 < 2, c L1 L2 < (2-L1)(2-L2): the point (L1,L2) satisfies (LS).
```

**Lemma 4 (a slow variable).**

```text
Under (B2), Z ≤ 0 on A*, i.e. (x/p)^al ≤ (y/q)^be.
Proof. Let Z be maximal over A* at F(w), w in A*. Then Z(w) ≤ Z(Fw), so z(w) ≤ 0 by (E0), i.e. A ≤ B, and
Z(Fw) = al H(t) - be H(tau) = [f_al(A) - lam A] - [f_be(B) - lam B], f_k(u) = k ln(1+u/k). f_k(u) is increasing in k, so
f_al(A) ≤ f_be(A). u -> f_be(u)-lam u has derivative 1/(1+u/be) - lam, ≥ 0 up to the point where 1+u/be = 1/lam. If
tau ≤ 1/lam this gives Z(Fw) ≤ 0; tau = y/q ≤ Ymax/q, so the first form of (B2) is done. In the second form, for
1/lam < tau ≤ Ymax/q: H decreases there, so be H(tau) ≥ be H(Ymax/q) ≥ al H(1/lam) ≥ al H(t). QED
For s ≤ 1: lam*Ymax/q ≤ lam/q < 1, so (B2) holds.
```

**Proposition 5 (the key estimate).**

```text
Let r > 2 > s, c < 1, p,q < 2, J ≤ 1 and (B1). If Z(w) ≤ 0 (any x,y > 0), then DV(w) < 0 unless w = (p,q).

Put psi(X) = X/(e^X-1) = 1 - X/2 + k(X), k(X) = (X/2)coth(X/2) - 1 ≥ 0 (even, convex, > 0 for X != 0). L1 = pt/psi(X),
L2 = y/psi(Y). Write l2 = L2/q. As Y ≤ s < 2, psi(Y) ≥ 1-Y/2 > 0, so l2 ≤ tau/(1-Y/2).
With n = mu-q = p+al-q > 0: 2-Y-q tau = 2-q+n th D > 2-q-n th = 2-q-bp = 2-s > 0 (n th = al n/be = cpq/(aq) = bp). Hence
  q l2 < 2   and   l2/(2-q l2) ≤ tau/(2-q+n th D).                                                               (E2)
Since cpq = al n, L1 < 2 and c L1 L2 < (2-L1)(2-L2) follow from
  psi(X)/t > p/2 + (al n/2) l2/(2-q l2)      [c L1 L2 < (2-L1)(2-L2) divided by 2(L1/p)(2-L2); it gives L1 < 2].   (E3)
Multiply (E3) by 2t, insert (E2) and 2psi(X) = 2+pD+B+2k(X), 2-pt+pD = 2-p. So (E3) follows from Omega > 0,
  Omega := 2-p + B + 2k(X) - al t tau n/(2-q+n th D),   X = -pD-B.                                                (E4)
Let eps = 2-mu ≥ 0, y1 = n/(2-q) in (0,1], e = eps + al(1-y1) = 2-p-al y1 ≥ 0, W = B - y1 A. Inserting
B = y1 al D + W, tau = 1+B/be and 1+y1 th D - th y1 t = 1-y1 th, one gets the identity
  Omega = 2k(X) + e + W (1-y1 th)/(1+y1 th D).                                                                    (E5)
Here y1 th = bp/(2-q) = (s-q)/(2-q) < 1 and 1+y1 th D > 0.
Z ≤ 0 means B ≥ al h, h := (t^th-1)/th. (h has the sign of D, increases with th, ln t < h < D for t > 1.)

(a) t = 1. B ≥ 0, W = B. If B > 0, Omega > 0 by (E5). B = 0 is w = (p,q).
(b) t < 1, W ≥ 0. By (E5) Omega ≥ 2k(X) ≥ 0, and = 0 only if X = 0, e = 0, W = 0; but then X = -pD - al y1 D =
-(2-e)D = -2D != 0. So Omega > 0.
(c) t < 1, W < 0. The bound l2 ≤ tau/(1-Y/2) is ≤ 1, since tau-1+Y/2 = [(2-q)B-nA]/(2be) = (2-q)W/(2be) < 0. So the right
side of (E3) is at most its value at l2 = 1, p/2 + al y1/2 = 1-e/2 ≤ 1, and psi(X) > t is enough. With d = 1-t,
  X ≤ p d - al h ≤ (2-al)d + al(1-t^th)/th = 2d + al g,   g = (1-t^th)/th - d = int_t^1 (u^(th-1)-1) du.
(u^(th-1)-1)/(1-th) = int_0^{-ln u} e^{(1-th)v} dv decreases in th, so g ≤ (1-th)(-ln t - d), and by (B1)
X ≤ 2d - ln t - d = d - ln t. psi decreases, so psi(X) ≥ psi(d-ln t) = t(d-ln t)/(e^(1-t)-t). This is > t iff
1-ln t > e^(1-t), true for 0 < t < 1: both sides are 1 at t = 1 and -1/t < -e^(1-t) because t e^(1-t) < 1.

(d) t > 1. Now D > 0.
*Reduction to B = al h.* -X = pD+B > 0, k increases in |X|, and the derivative of the last term of (E4) in B is
al t y1/(be(1+y1 th D)) = th t y1/(1+y1 th D) ≤ th t/(1+th D) < 1. So Omega increases in B: take B = al h, tau = t^th = 1+th h.
Fix t, q, al, th and regard Omega as a function of p in [q-al, 2-al], n = p-(q-al), y1 = n/(2-q). Then Omega is convex in p
(k convex; n/(2-q+n th D) concave). Two facts: y1 ≤ 1 with y1/(1+y1 th D) increasing in y1, and p ≥ y1(2-al)
[p = y1(2-q)+(q-al) and q-al ≥ y1(q-al)]. Also al < 2.
Tools for v ≥ 0 (v = |X|):
  2k(v) ≥ v^2/(6+v);    2k(v) > .77v - 1.01;    2k(v) > v-2 (v > 0).                                              (E6)
[First, with v = 2u: u coth u - 1 ≥ u^2/(3+u) iff tanh u ≤ N = (u^2+3u)/(u^2+u+3). True if u ≥ 3/2, where N ≥ 1. For u < 3/2,
artanh N - u vanishes at 0 and N' - (1-N^2) = 4u^3/(u^2+u+3)^2 ≥ 0. Strict for u > 0. Second: f(v) = 2k(v)-.77v is convex and
f'(2.9) < 0 < f'(3), so f lies above its tangents at 2.9 and 3; on [2.9,3] these are ≥ -.9964, and outside f is larger than at the
nearer endpoint. Hence f > -.997 > -1.01. Third: coth > 1.]

*(d1) D ≤ 1.3.* At p = 2-al: dOmega/dp ≤ -1 + 2k'(v)D with v = (2-al)D+al h ≤ 2D, and 2k'(2D)D ≤ 2k'(2.6)*1.3 < .93.
So the derivative at the right end is negative and by convexity Omega(p) ≥ Omega(2-al). It remains to show
Omega(2-al) > 0. There y1 = 1, e = 0, and with g = D-h > 0, om = al g, (E5) reads
  Omega = 2k(2D-om) - om(1-th)/(1+th D).
By (E6) it is enough that v^2(1+th D) > om(1-th)(6+v), v = 2D-om. Left minus right decreases in om while v > 0 and D ≤ 2 (om(6+2D-om) increases for om < 3+D), so take the
largest admissible om.
 th ≥ 1/2: om ≤ 2g, v = 2h; needed: h^2(1+th D) > (1-th) g (3+h). With R = sqrt(t)-1: h ≥ 2R (value at th = 1/2),
 g ≤ D-2R = R^2, so h^2 ≥ 4g, and 4(1+D/2) > (3+D)/2 ≥ (3+h)/2 suffices. True.
 th < 1/2: om ≤ g/(1-th) by (B1). Put ka = 1-th, m = 2ka-1 in (0,1). h ≥ 2D/(2+ka D), because
 (1+D)^th ≥ (2+(1+th)D)/(2+(1-th)D) [equal at D = 0; the logarithmic derivative of the right side is
 4th/((2+(1+th)D)(2+(1-th)D)) ≤ th/(1+D)]. A smaller h makes om larger, so take equality: om = D^2/(2+ka D),
 v = D(4+mD)/(2+ka D), and the inequality becomes (4+mD)^2(1+(1-ka)D) > ka[12+(6ka+4)D+mD^2]. Left minus right is
 16-12ka + (8-6ka^2-4ka)D + (7/2)m(1-m)D^2 + m^2(1-ka)D^3. The first two terms are linear in D, positive at D = 0, and at D = 2
 equal 32-20ka-12ka^2 > 0 for ka < 1. So it is positive for all 0 < D ≤ 2.

*(d2) 1.3 ≤ D ≤ 1.75.* By the second bound in (E6), .77D ≥ 1.001 and y1 ≤ 1:
 Omega > .99 + p(.77D-1) + 1.77 al h - al t(1+th h) y1/(1+y1 th D) ≥ .99 - al K,  K = t(1+th h)/(1+th D) - 1.77h.
 th ≥ 1/2, al ≤ 2: t^th/(1+th D) has logarithmic th-derivative ln t - D/(1+th D) ≥ ln t - 2D/(2+D) ≥ 0 and equals 1 at
 th = 1, so K ≤ t - 1.77*2(sqrt t - 1). This is convex in t, and is ≤ .472 at t = 2.3 and ≤ .422 at t = 2.75. So 2K < .99.
 th ≤ 1/2, al ≤ 1/(1-th): needed (1-th).99 - K ≥ 0. (1+th h)/(1+th D) = 1 - th(D-h)/(1+th D) with D-h ≥ (sqrt t-1)^2 and
 1+th D ≤ (t+1)/2; and h ≥ L + th L^2/2, L = ln t. So
   (1-th).99-K ≥ [.99-t+1.77L] + th[ 2t(sqrt t-1)^2/(t+1) + .885L^2 - .99 ].
 The first bracket is concave in t, > .16 at 2.3 and > .03 at 2.75. The second increases in t and is > -.01 at 2.3. So the
 sum is > .025.

*(d3) D ≥ 1.75.* By the third bound in (E6), Omega > p(D-1) + 2al h - al t(1+th h) y1/(1+y1 th D). Use p ≥ y1(2-al), E = D-1,
 write y for y1, multiply by (1+y th D) and divide by al: positivity follows from Q ≥ 0,
   Q = 2h + y[ 2(1-al)E/al - 2 + th h E ] + y^2 (2/al - 1) E th D       (0 < y ≤ 1).
 [Coefficient of y: (2-al)E + 2al th h D - al t(1+th h) = (2-al)E + al th h E - al(E+2).]  Here h ≥ ln 2.75 > 1.011.
 al ≤ 1: Q ≥ 2(h-y) > 0.
 al > 1: (B1) gives al-1 ≤ th al and 2/al-1 ≥ 1-2th; also 2/al - 1 ≥ 0. So
   Q ≥ T(y) := 2(h-y) + y th E(h-2) + y^2 th E (1-2th)^+ D.   If h ≥ 2, T > 0. Let h < 2.
 th ≥ 1/2: T(y) ≥ T(1) ≥ 2(h-1) - E(2-h), h ≥ 2(rho-1), rho = sqrt t < 2, rho ≥ 1.658. Positive if 2rho-3 > (rho^2-2)(2-rho). The left
 side is ≥ .316, the right side is at most .27 on [1.658,2].
 th < 1/2: T(y) - y T(1) = (1-y)[2h - y th(1-2th)E D] and th(1-2th) ≤ 1/8. For D ≤ 5.9, D(D-1)/8 ≤ 2ln(1+D) ≤ 2h (convex against concave,
 true at 1.75 and 5.9). For D > 5.9, h < 2 forces ln t < 2, so D < 6.4, and th < .038 since h ≥ L+th L^2/2, L > 1.93; then
 th(1-2th)ED < 1.4 < 2h. So T(y) ≥ y T(1) + (positive)(1-y), and T(1) > 0 remains. With be2 = 2th in (0,1) and h-1 ≥ L-1+be2 L^2/4:
   T(1) = 2(h-1) + (be2 E/2)[ (1-be2)E - be2 + h-1 ].
 The lower bound (1-be2)E - be2 + L - 1 + be2 L^2/4 of the bracket increases with E.
  E in [.75,1.2] (L ≥ 1.0116): bracket ≥ .7616-1.4942be2, so if it is negative T(1) ≥ .0232+.5116be2 - .6be2(1.4942be2-.7616). Concave in be2,
   positive at be2 = .5 and be2 = 1 (> .09); the bracket is ≥ 0 for be2 ≤ .5.
  E in [1.2,2.35] (L ≥ 1.1631): bracket ≥ 1.3631-1.8619be2, T(1) ≥ .3262+.6764be2 - 1.175be2(1.8619be2-1.3631), positive at be2 = .7 and 1.
  E ≥ 2.35 (L ≥ 1.4701): bracket ≥ 2.8201-2.8098be2 > 0.
This finishes (d), and with (a)-(c) Proposition 5. QED
```

**Conclusion.**

```text
Theorem 4. A* lies in {Z ≤ 0} (Lemma 4). Let V be maximal over A* at F(w'), w' in A*. V(w') ≤ V(Fw'), so Proposition 5 gives w' = (p,q),
hence V ≤ 0 on A*, A* = {(p,q)}, and a one-point attractor of all compact sets is asymptotically stable. (B1) holds if q ≤ 1 since al < q,
and if p ≥ 1 since al ≤ 2-p.
Theorem 3. By symmetry s ≤ 1. If r ≤ 2 use Lemma 1 (i). If r > 2: q < s ≤ 1 gives (B1), and Lemma 4 gives (B2). QED
```

## 7. Files

- `sim/check_two.py` compares Theorem 1 with numerical 2-cycles, `sim/lemma.py` tests Lemma 1.
- `sim/verify.py` tests the identities and inequalities of Section 6 on random and extreme parameters.
- `sim/criterion.py` evaluates the criterion of Theorem 5 on a grid, `sim/certify.py` the same with margins, and `sim/cover.py` produces the table.

## 8. Scope

The theorems are proved above; they are not formalized. The average Lyapunov theorem is taken from the literature. For given parameters the criterion of Theorem 5 is evaluated numerically in double precision, not in interval arithmetic; the conditions of Theorems 3 and 4 are explicit. The conjecture stays open for 1 < min(r,s) < 2 < max(r,s) outside Theorems 4 and 5. Theorem 1 says nothing on cycles of length 3 or more. The stability of the 2-cycle is shown near the bifurcation only.

## References

1. S. Baigent, Z. Hou, S. Elaydi, E. C. Balreira, R. Luís. A global picture for the planar Ricker map: convergence to fixed points and identification of the stable/unstable manifolds. Journal of Difference Equations and Applications, 2023. doi:10.1080/10236198.2023.2222855.
2. H. Naderi Yeganeh. PhD thesis, University College London, 2025, Chapter 2; H. Naderi Yeganeh, S. Baigent. New global stability results for the planar Ricker model. Journal of Difference Equations and Applications, 2026. doi:10.1080/10236198.2026.2636481.
3. V. Hutson. A theorem on average Liapunov functions. Monatshefte für Mathematik 98, 267-275, 1984.
4. M. P. Kulakov, G. P. Neverova, E. Y. Frisman. The Ricker competition model of two species: dynamic modes and phase multistability. Mathematics 10(7), 1076, 2022. doi:10.3390/math10071076.
5. C. Wu, P. J. Y. Wong. Global asymptotical stability of the coexistence fixed point of a Ricker-type competitive model. Discrete and Continuous Dynamical Systems B 20(9), 3255-3266, 2015. doi:10.3934/dcdsb.2015.20.3255.
