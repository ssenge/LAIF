# Proof: tighter explicit bounds on the sequential calibration exponent

## Statement

Let γ\* be the minimax exponent of cumulative ℓ1 calibration error in sequential binary forecasting, so that the optimal expected error after T rounds is T^(γ\* + o(1)). By [736, Theorem 1.6] it is the exponent of an explicit game. For a rule w assigning a positive weight to each nonempty prefix over [n],

    W(n,h) = inf_w max_{x in [n]^h} (1/2) ( sum_{i in I_+(x)} w(x_1..x_i) + sum_{i in I_-(x)} 1/w(x_1..x_i) ),

where I_+(x) is the set of i with x_j > x_i for all j > i and I_-(x) the set of i with x_j < x_i for all j > i. Then

    γ* = sup_{n>=2, h>=1} log(n W(n,h)) / log(n^2 h).

W_pre(n,h) is the version in which play may stop at any time k ≤ h and the larger of the two sums counts. Previous best bound: 0.58008 < γ\* ≤ 200/329 = 0.60790... [736, Theorem 1.7].

**Theorem 1.** For all n, h ≥ 1, W_pre(n,h) ≤ min(n, (n h^4)^(50/309)). Hence γ\* ≤ 400/659 < 0.60699.

**Theorem 2.** γ\* > 0.58018.

By [736, Theorem 1.1] the efficient anytime forecaster of [736] therefore has expected error at most T^(400/659 + o(1)) against every adaptive adversary, and an oblivious adversary forces expected error at least T^0.58018 for all large T.

**Theorem 3.** The variational inequality stated in Section 2.2.

**Proposition 4.** The random walk estimate used for the lower bound, inequality (4) below, holds with γ\* replaced by 7/12. Hence no lower bound above 7/12 = 0.58333... can be derived from (4) alone.

The bounds rest on results of [736] (version 1), quoted where used and not re-proved here. The finite computations are in exact rational arithmetic: `verify_upper.py` with `upper_cert.json` and `verify_lower.py` with `lower_cert.json`, in the folder [certificates](certificates/) (Python standard library, a few seconds).

## 1. Upper bound (Theorem 1)

### 1.1 What has to be shown

Put β = 309/400. The source [736] states Lemmas 5.3, 5.5 and 5.6 only for β = 77/100 and for its own density. They are used here for β = 309/400 and another density, by the same argument. In [736, Sections 5.2 to 5.4] the bounds

    W_pre(n,h) <= min( n, n^(1/(8β)) h^(1/(2β)) )   and   γ* <= 2/(2 + 2β - 1/4)

are derived from the following data.

* A density f on [0,1], continuous, positive on (0,1) and symmetric about 1/2, with distribution function F. Thus F is C^1 and strictly increasing. The volume is L_M(A) = M^4 F(A/M).
* A function θ(M,D,A) in [0,1], for M, D > 0 and 0 ≤ A ≤ min(D,M), locally Lipschitz, such that
  * (I) θ is nondecreasing in M at fixed A, D, and
  * (II) at fixed M, D the right derivative at t = 0 of L_{M+t}(A + tθ)/(D+t)^(4β) is nondecreasing in A.

The argument carries over for these reasons.

* The proof of [736, Lemma 5.6] turns (I) and (II) into the update statement of [736, Lemma 5.5]. It uses the range and the Lipschitz property of θ and the fact that F is C^1.
* The proof of [736, Lemma 5.3] uses of the volume only that it is additive, that the whole interval has volume M^4, that reflection preserves it (symmetry of f), and that rank intervals can start as quantile intervals of volume 1/n, which exist because F is continuous and strictly increasing.
* The two bounds follow from Lemma 5.3 through [736, Theorem 5.1], applied with the parameter 1/(2β). The bound on γ\* needs in addition 1/β ≥ 1 + 1/(8β), which holds here (1.2944... against 1.1618...).

No other property of β or f enters. With β = 309/400 the two bounds are those of Theorem 1.

Write x = A/M, r = D/M, η = A/D = x/r. We take θ = θ(x,r). In (I), x and r decrease with η fixed as M grows, so (I) says: at fixed η, θ is nonincreasing in x. Differentiating, (II) says: for each r > 0,

    Φ_r(x) = r [ 4F(x) + f(x)(θ(x,r) - x) ] - 4β F(x)   is nondecreasing on 0 <= x <= min(r,1).      (1)

### 1.2 The construction

Let s = 3/10, e = 1 − s, z = β − r. The certificate gives

* f on [s,1/2]: continuous, quadratic on each of 12 equal pieces; f(x) = f(s)(x/s)^3 on [0,s]; f(1−x) = f(x); total mass 1;
* P on [s,β]: continuous, quadratic on each of 28 equal pieces, P ≥ 0, P(β) = 0; put P = 0 beyond β.

Let H = 4F − x f. Then H' = 3f − x f', and H = 0 on [0,s]. For s ≤ x ≤ e and r ≥ x define

    θ(x,r) = β x/r + ( z H(x) + P(r) )/( r f(x) )   if r <= β,
    θ(x,r) = β x/r                                  if r >= β.                                      (2)

For x < s put θ(x,r) = θ(s, s/η), for x > e put θ(x,r) = θ(e, e/η), and θ(0,r) = 0. Since η ≤ 1, the second arguments are at least s and e. The function is locally Lipschitz: it is continuous and piecewise smooth, f ≥ f(s) on [s,e], and θ = βη when η is small.

The exact computation establishes, on every polynomial piece (one-sided derivatives at the breakpoints):

* (c) 3f − x f' ≥ 0 on [s,e];
* (d) f(s)(r − βs) − P(r) ≥ 0 on [s,β];
* (e) f J ≥ 0 for s ≤ x ≤ e, x ≤ r ≤ β, where J = βH − z x H' + (x f'/f)(zH + P) + P − r P';
* (g) for e ≤ r ≤ β, with H = H(e):

      [3e/(1-e)] ( r f(e) - β e f(e) - zH - P ) + β e f(e) + βH + P - r P' - 4β e f(e) >= 0.

Each is nonnegativity of a polynomial with rational coefficients on an interval, on a box, or on a box cut by the line x = r. The program expands the polynomial in the (tensor) Bernstein basis and bisects until all coefficients are nonnegative; boxes that meet x = r are treated in the coordinates (x, r − x). It uses 474 boxes for (e), and all coefficients found are strictly positive.

### 1.3 Proof of (I), (II) and 0 ≤ θ ≤ 1

*Order.* Fix η. For x ≤ s and for x ≥ e, θ is constant. For s ≤ x ≤ e and r = x/η < β, differentiating (2) along the ray gives

    r dθ/dr = - J(x,r)/( r f(x) ) <= 0

by (e). At r = β the two formulas in (2) agree, since P(β) = 0, and beyond it θ = βη is constant. So (I) holds.

*Range.* H is nondecreasing on [s,e] by (c) and H(s) = 0, so H ≥ 0 there and θ ≥ 0. By the order property θ is at most θ(s,r) with r = s/η ≥ s. This equals βs/r + P(r)/(r f(s)) ≤ 1 for r ≤ β by (d), and βη ≤ β < 1 for r ≥ β.

*Middle interval.* Let s ≤ x ≤ e. From (2), if r ≤ β then Φ_r(x) = rH + βx f + zH + P(r) − 4βF = P(r), which does not depend on x. If r ≥ β then Φ_r(x) = (r − β)H(x), nondecreasing by (c).

*Outer intervals.* There θ(x,r) = T(η) with η = x/r. With w = x f'/f, the condition Φ_r' ≥ 0 becomes, after multiplication by x/(r f),

    3x + (T - x) w + η T'(η) - 4βη >= 0.                                                           (3)

Left, 0 < x < s: here w = 3 and (3) reads 3T + ηT' − 4βη ≥ 0. Let r0 = s/η. If r0 ≥ β then T = βη and equality holds. If r0 < β then T = βη + P(r0)/(r0 f(s)), and the left side is (4P(r0) − r0 P'(r0))/(r0 f(s)). Condition (e) at x = s, where H = 0, says (s f'(s+)/f(s) + 1)P − r0 P' ≥ z s H'(s+) ≥ 0. By (c), s f'(s+) ≤ 3f(s). As P ≥ 0, this gives 4P − r0 P' ≥ 0.

Right, e < x < 1: here f is a multiple of (1−x)^3, so w = −3x/(1−x) and the left side of (3) is 3x(1−T)/(1−x) + ηT' − 4βη. As T ≤ 1 this is nondecreasing in x at fixed η, so it suffices to take x = e. Let r0 = e/η. If r0 ≥ β then T = βη ≤ e and the value is 3e(1 − βη)/(1−e) − 3βη ≥ 3e − 3e = 0. If r0 < β, multiplying by r0 f(e) gives the left side of (g) at r = r0.

Φ_r is continuous in x, so it is nondecreasing on the whole range. This proves (II) and Theorem 1: 2/(2 + 309/200 − 1/4) = 400/659, with 1/(8β) = 50/309 and 1/(2β) = 200/309. QED

## 2. Lower bound (Theorems 2 and 3)

### 2.1 The walk estimate

Let α = 2γ\* − 1 and q = 1/(1 − α). Then 0 < α ≤ 1/3. For independent simple symmetric walks U, V from 0 let E_m be the event that U_i < 2 + V_i for 0 ≤ i ≤ m, U_m ≤ −2 sqrt(m) and 2 + V_m ≥ 2 sqrt(m), and let p_m(U) = P(E_m | U). By [736, Lemma 6.1],

    ||p_m||_q <= C m^(-(5 - 7γ*)/2)   for all m >= 1.                                              (4)

In [736] this is tested against one Gaussian family of laws. Here it is tested against exponentials of polynomials, which turns the question into an eigenvalue bound.

### 2.2 A variational inequality

Let g be the standard Gaussian measure in the plane with coordinates (c,d), and u = c − d. For a polynomial P put V(u) = 2P''(u) + 2P'(u)^2 − u P'(u). For a nonzero polynomial φ(c,d) that is odd in d let

    N = int_{d>0} φ^2 dg,   A = int_{d>0} |grad φ|^2 dg,   B = int_{d>0} V(c-d) φ^2 dg.

**Theorem 3.** (5 − 7γ\*) N ≤ A + (2γ\* − 1) B.

Proof. Let x = (c−d)/sqrt 2, y = (c+d)/sqrt 2, so d > 0 is x < y and g is again standard Gaussian. Let p(x) = P(sqrt 2 · x). Then V = p'' + p'^2 − x p'. Let X, Y be independent solutions of dX = −X ds + sqrt 2 dB started at −2 and 2, and

    M_S = exp( p(X_S) - p(X_0) - int_0^S V(X_s) ds ).

By Itô's formula M is a nonnegative local martingale, so E M_S ≤ 1. It depends on X only.

*Eigenvalue step.* Let R = (A + αB)/N and ε > 0. As φ vanishes on x = y and is a polynomial, truncation near the line and at infinity, followed by smoothing, gives a function ψ in C_c^∞({x<y}) with

    int |grad ψ|^2 dg + α int V ψ^2 dg <= (R + ε) int ψ^2 dg.

Choose a bounded connected smooth domain O with closure in {x<y}, containing the support of ψ and the points (−2,2) and (−3,3). The operator −(Laplacian − (x,y)·grad) + αV(x) on O with Dirichlet condition has lowest eigenvalue λ ≤ R + ε. It has a positive ground state, so by the spectral expansion of its heat kernel, for a small ball b around (−3,3) in O with x < −2 and y > 2 on b, and for all S ≥ 1,

    E[ 1{(X,Y) stays in O on [0,S], (X_S,Y_S) in b} M_S^α ] >= c exp(-(R + ε) S),                  (5)

with c > 0 independent of S, because p is bounded on O. Fix S, let Λ be a bound for M_S over paths that stay in O, and put M' = min(M_S, Λ). As a functional of the path of X it is bounded and continuous in the uniform norm.

*Transfer to walks.* From here on let S = (log K)/2 with an integer K ≥ 2, so that e^(2S) = K. For a large integer l let two independent simple walks start at time l at the positions −ceil(2 sqrt(l)) and ceil(2 sqrt(l)). Rescale by position/sqrt(t) at t = l e^(2s), 0 ≤ s ≤ S, with linear interpolation. Call the run successful if the walks are strictly ordered at all integer times and end at time t1 = lK at or beyond −2 sqrt(t1) and 2 sqrt(t1) respectively. Since l and lK are integers, the run and the rescaled path use exactly the steps between times l and lK. Let a_l = E[1{success} M'^α] and b_l = E M', with M' evaluated on the rescaled path of the first walk. By the invariance principle the rescaled pair converges in law to (X,Y). The set of paths that are strictly ordered on [0,S] and end strictly beyond −2 and 2 is open, so

    liminf a_l >= E[ 1{ordered, X_S < -2, Y_S > 2} M'^α ],

which is at least the left side of (5). Also lim b_l = E M' ≤ 1.

Take an integer l_0 ≥ 4 and l_j = l_0 K^j; all l_j are integers. Let U step left and V step right for the first l_0 steps. On [l_j, l_(j+1)] drive an auxiliary pair as above by the increments of U and 2 + V. After earlier successes the actual walks start at least as far apart, on each side, as the auxiliary pair, so k successes imply E_m for m = l_k. The product Π of the k functionals depends on U alone, and the blocks are independent because they use disjoint sets of steps. By Hölder's inequality,

    4^(-l_0) prod_{j<k} a_{l_j} <= E[p_m Π^α] <= ||p_m||_q (E Π)^α = ||p_m||_q prod_{j<k} b_{l_j}^α.

Insert (4), take k-th roots and let k tend to infinity. Since l_k^(1/k) tends to K = e^(2S), this gives liminf a_l ≤ exp(−(5 − 7γ\*)S). With (5), for every K with S ≥ 1,

    c exp(-(R+ε)S) <= exp(-(5 - 7γ*)S).

Let K, and with it S, tend to infinity and then ε to 0. QED

### 2.3 The certificate (Theorem 2)

If 7N + 2B > 0, Theorem 3 rearranges to

    γ* >= (5N - A + B)/(7N + 2B).                                                                  (6)

Take P(u) = −(32847/50000) u − (41/500) u^2 − (607/100000) u^3 − (1/6250) u^4 and φ = sum of a_{mn} c^m d^n with, in units of 10^(−5),

| (m,n) | a | (m,n) | a | (m,n) | a | (m,n) | a |
|---|---|---|---|---|---|---|---|
| (0,1) | 100000 | (1,1) | −8533 | (2,1) | −961 | (3,3) | −6 |
| (0,3) | 1476 | (1,3) | 538 | (2,3) | 44 | (4,1) | 9 |
| (0,5) | −89 | (1,5) | −32 | (2,5) | −1 | (4,3) | −1 |
| (0,7) | 2 | (1,7) | 1 | (3,1) | −27 | (5,1) | 1 |

All integrals are finite sums of products of E c^i = (i−1)!! for even i and 0 for odd i with the integrals of d^j over d > 0, which are (j−1)!!/2 for even j and (j−1)!!/sqrt(2π) for odd j. So N, A, B lie in Q + Q/sqrt(2π). With 3.14159265358979 < π < 3.14159265358980 and rational square root bounds, exact arithmetic gives A/N = 1.00651..., B/N = −0.42272..., 7N + 2B > 0 and a right side of (6) above 0.58018 (its value is 0.580181...). QED

## 3. Proof of Proposition 4

Put γ = 7/12, so α = 1/6, q = 6/5 and (5 − 7γ)/2 = 11/24. We show ||p_m||_q ≤ C m^(−11/24).

E p_m is at most the probability that two independent walks stay ordered for m steps, which is O(m^(−1/2)). E p_m^2 is at most the probability that one walk stays below two others, all independent, for m steps. In the plane orthogonal to (1,1,1) this is survival in a wedge of opening angle 2π/3, so the probability is O(m^(−3/4)), the exponent being π/(2 · 2π/3) [A, B]. By Hölder's inequality, for 1 ≤ q ≤ 2,

    E p_m^q <= (E p_m)^(2-q) (E p_m^2)^(q-1) = O( m^(-(2-q)/2 - 3(q-1)/4) ).

At q = 6/5 the exponent is 2/5 + 3/20 = 11/20, and dividing by q gives 11/24.

So (4) is a true statement at γ\* = 7/12 and is consistent with that value. Therefore no lower bound above 7/12 follows from (4) alone. QED

## References

[736] Optimal Sequential Calibration. arXiv:2612.31356, version 1, 18 December 2026.

[A] F. Spitzer. Some theorems concerning two-dimensional Brownian motion. Transactions of the American Mathematical Society 87, 187 to 197, 1958.

[B] Random walks in cones. Annals of Probability 43(3), 992 to 1044, 2015.
