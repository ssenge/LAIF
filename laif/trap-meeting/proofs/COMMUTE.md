# Meeting before a frozen trap: a commute time criterion, and resampling chains

Theorem 1 gives the bound 1/3 under a condition on commute times, for all reversible chains. For transitive chains its martingale, written with hitting times, is the one in Section 2 of arXiv:1506.07845. Theorem 2 gives 0.36 for chains that jump to a fresh state drawn from π, for every π. Theorem 3 shows that
the bound needs the stationary start. Section "The form with Σπ³" compares two forms of the conjecture.

## Setting
Ω finite with at least two states, L irreducible and reversible with respect to π. X and Y are independent with generators aL and bL, a, b >= 0, a+b > 0, Z is frozen, and X_0, Y_0, Z are independent with
law π. T is the time of the first contact among the three pairs. Time 0 counts. M is the first meeting of X and Y, B the first
contact of Z with X or Y. If T > 0, exactly one pair meets at time T, almost surely. T is a.s. finite.

**Potential kernel.** k(x,y) = ∫_0^∞ (P_t(x,y)/π(y) - 1) dt. It is symmetric, Σ_y π(y)k(x,y) = 0 and L_x k(x,y) = 1 - 1(x=y)/π(y). Also
E_xτ_y = k(y,y)-k(x,y). Let R(x,y) = k(x,x)+k(y,y)-2k(x,y) = E_xτ_y+E_yτ_x, the commute time, and
R̄ = Σπ(x)π(y)R(x,y) = 2Σπ(x)k(x,x) = 2Σ_yπ(y)E_xτ_y (any x), i.e. twice the mean hitting time of a target with law π.

## Theorem 1 (all reversible chains, all speeds a, b)
For all x, y, z: **E_(x,y)[R(X_M,z); M < B] = ½(R(x,z)+R(y,z)-R(x,y))**  (1). Consequently, from stationarity,

  E[R(X_M,Z); M < B] = R̄/2,  P(M < B) >= R̄/(2 max R),  P(M <= B) >= R̄/(2 max R) + Σπ³.

**Corollary.** If max R <= (3/2) R̄, that is, if no commute time exceeds 3 times the mean hitting time of a π-random target, then P(M < B) >= 1/3.

*Proof.* Let N(x,y) = k(x,y)-k(x,z)-k(y,z). For distinct x, y, z the drift is (a+b)-a-b = 0, so N(X_t,Y_t) stopped at T is a bounded martingale.
If M < B, then N = k(m,m)-2k(m,z) = R(m,z)-k(z,z) with m = X_M. If T = B (a tie at time 0 included), then N = k(w,z)-k(z,z)-k(w,z) = -k(z,z), w the
place of the other walk. So N(x,y)+k(z,z) = E[R(X_M,z); M < B], and the left side is the right side of (1). Starts on a contact satisfy (1) directly.
Average over π⊗π⊗π: ½(R̄+R̄-R̄) = R̄/2. Finally R(X_M,Z) <= max R, and P(M=B) = Σπ³. ∎

*Cycles.* On the n-cycle with equal rates R is proportional to j(n-j)/n at distance j, R̄ to (n²-1)/(6n), and max R to n/4 (n even) or (n²-1)/(4n) (n odd).
So P(M <= B) >= 1/3 + 2/(3n²) for even n and >= 1/3 + 1/n² for odd n, for all speeds a, b.
Evaluated bounds R̄/(2 max R) (sim/check_commute.py, floating point): two-dimensional torus 9x9: 0.439, 30x30: 0.457; three-dimensional 5³: 0.470, 11³: 0.488;
cube {0,1}^3: 0.362, {0,1}^10: 0.494. The criterion does not apply to paths (the bound there is about 1/6) or to two slowly merging clusters (about 1/4).

## Theorem 2 (resampling chains, any π)
Let L(x,y) = qπ(y) for x ≠ y: at rate q a walk draws a new state from π. Equivalently the conductances are proportional to π(x)π(y). For a = b,
with c_z = π(z), t = Σπ³ and Q_z = Σ_{x≠z} π(x)²/(1+c_z+2π(x)),

  P(M <= B) = t + Σ_z c_z(1+c_z)Q_z/(c_z+Q_z)  (3),  and  **P(M <= B) >= 0.36** for every π.

*Proof of (3).* Take q = 1. Fix z, c = π(z), F(x,y) = P_(x,y)(M < B_z), F(y,y) = 1 for y ≠ z, F = 0 on contacts with z. For distinct points
F(x,y) = (φ(x)+φ(y))/2 with φ(y) = Σ_{w≠z} π(w)F(w,y). Let Φ = Σ_{w≠z}π(w)φ(w). Inserting, φ(y) = π(y) + ½(Φ-π(y)φ(y)) + ½φ(y)(1-c-π(y)), so
φ(y) = 1-(1+c-Φ)/(1+c+2π(y)). Let σ = Σ_{y≠z}π(y)/(1+c+2π(y)). Averaging gives 1+c-Φ = 2c/(1-σ), hence

  F(x,y) = 1 - (c/(1-σ)) [1/(1+c+2π(x)) + 1/(1+c+2π(y))],  1-σ = 2(c+Q_z)/(1+c).  (4)

Since p(1-c-p)/(1+c+2p) summed over p = π(x), x ≠ z, is ((3-c)σ-(1-c))/2, the mass of distinct starts with M > B is
Σ_z c²((3-c)σ-(1-c))/(1-σ) = Σ_z [c²(1+c)/(c+Q_z) - 3c²+c³]. Starts with Z equal to exactly one of X_0, Y_0 have mass 2(s-t), s = Σπ². Subtract both from 1
and write c²(1+c)/(c+Q) = c(1+c) - c(1+c)Q/(c+Q). This is (3). ∎

*Proof of the bound.* Let r = √s, so max π <= r. If r >= 0.6, P(M <= B) >= P(X_0=Y_0) = s >= 0.36. Let r < 0.6 and k = 1+2r. Then Q_z >= (s-c²)/(c+k), so
(1+c)Q_z/(c+Q_z) >= h(c) := (1+c)(s-c²)/(s+kc) on 0 <= c <= r. We show

  h(c) >= h(s)+h'(s)(c-s) on [0,r].  (5)

With c_0 = s/k, h(c) = (1/k)(-c²-(1-c_0)c+const+ρ/(c+c_0)), ρ = (1-c_0)(s-c_0²) > 0. So h'' has the sign of ρ-(c+c_0)³: h is convex up to one point c*
and concave after it.
- s <= c*: this is (1-s/k)(1-s/k²) >= s²(1+1/k)³ after division by s. The left side is >= (1-0.36)² > 0.409. The right side is
  (k-1)⁴(1+1/k)³/16, increasing in k, and at k = 2.2 it is < 0.400.
- The tangent at s is <= 0 = h(r) at c = r: with h'(s)/h(s) = 1/(1+s)-2/(1-s)-k/(2s(1+r)), the condition (r-s)(-h'(s)/h(s)) >= 1 becomes, after
  multiplication by 2r(1+r), (1-r)(1-r²-2r³)/(1+r²) >= 0, true for r <= 0.6.
So h minus the tangent is >= 0 on [0,c*] by convexity, at c* and at r, and by concavity on [c*,r]. This is (5). The mean of c_z under π is s, hence
Σ_z c_z h(c_z) >= h(s) = (1+s)(1-r)/2. Also t >= s² = r⁴ by Cauchy-Schwarz. So P(M <= B) >= u(r) := (1-r)(1+r²)/2+r⁴. u is convex (u'' = 1-3r+12r² > 0), with
u(0.45) > 0.3716 and 0 < u'(0.45) < 0.011, so u >= 0.3716-0.011·0.45 > 0.366 on [0,0.6]. ∎ For uniform π on n states (3) gives 1/2 - 1/(2n) + 1/n², which is 7/16 for n = 4.

## Theorem 3 (the sum over the three roles has no positive lower bound pointwise)
For F(x,y;z) = P_(x,y)(M <= B_z), inf of F(x,y;z)+F(y,z;x)+F(z,x;y) over all reversible chains and all triples of distinct states is 0.

*Proof.* Use (4) with three atoms x, y, z of mass α and N atoms of mass (1-3α)/N. As N -> ∞, Q_z -> 2α²/(1+3α) and F(x,y;z) -> 1-(1+α)/(1+5α) = 4α/(1+5α).
The sum tends to 12α/(1+5α), which is 4/5 at α = 1/10 and tends to 0 as α -> 0. ∎

So 1/3, and any positive constant, fails for general exchangeable starting laws; stationarity of the start is essential. By Theorem 2 these chains still satisfy P(M <= B) >= 0.36
from stationarity.

## The form with Σπ³
Let p = P(M <= B) at a = b = 1 and t = Σπ³. The conjecture p >= 1/3 for all finite reversible chains is equivalent to p >= 1/3 + (2/3)t for all of them.
*Proof.* Assume p >= 1/3 for all chains and let i >= 1/3 be the infimum of p. Given a chain with values p and t and a second chain C with value p_C, replace each state by a copy of C that runs at rate K, and draw
the inner state from the law π_C of C at each outer jump. So the rates are L(x,y)π_C(v) from (x,u) to (y,v) and K·L_C(u,v) from (x,u) to (x,v), and the new chain is reversible with respect to π⊗π_C. As K -> ∞, two walks in the same copy, or a walk and the trap, meet before the next outer jump with probability tending to 1. If all
three start in the same copy, X and Y succeed with probability tending to p_C. So the value of the new chain tends to p - t(1-p_C), which is therefore at least i. Let p_C tend to i:
p >= i + t(1-i) >= 1/3 + (2/3)t. The other direction is clear. ∎

## Numerical check
`sim/check_commute.py` tests (1) and Theorem 1 on random chains with unequal speeds, (3), (4), (5) and the bound of Theorem 2, the limit of Theorem 3, and evaluates the bound of Theorem 1 on cycles, tori and cubes.

## Scope
- 1/3 for all reversible chains, for trees and for all transitive chains stays open. The corollary of Theorem 1 needs max R <= (3/2) R̄, and Theorem 2 is for resampling chains.
- 0.36 is not claimed to be optimal.
