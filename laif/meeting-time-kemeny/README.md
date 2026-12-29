# The meeting time of two walks and Kemeny's constant

*29 December 2026*

**Question.** Let Q be the generator of a finite irreducible reversible continuous-time Markov chain with the set of states V and stationary law π. Kemeny's constant K = Σ_y π_yE_xH_y is the mean time from a state x to an independent state with law π; it does not depend on x. Let m(x,y) be the mean time until two independent walks started from x and y are in the same state. In [1, Proposition 4.4] it was proved that m(x,y) ≤ (3/2)·K for all x and y. For two different states of a chain with only two states m(x,y) = K, so the best constant is at least 1, and no chain with m(x,y) > K is known [1]. Is m(x,y) ≤ K always true?

## 1. Results

**Theorem 1 (birth-death chains).** If the states can be numbered 0, 1, ..., N so that jumps only occur between neighbours, then m(x,y) ≤ K for all x and y, for any rates.

**Theorem 2 (three states).** For every reversible chain with 3 states m(x,y) ≤ K for all x and y.

**Theorem 3 (jumps to random states).** If each walk jumps at the same rate to a state chosen with law π, for any π, then m(x,y) ≤ K for all x and y.

**Theorem 4 (an identity).** Let p_t(x,z) = P_x(X_t = z)/π_z, and let ν be the law with ν_z = π_z²(1 + (Q_1+Q_2)m(z,z)), where Q_1 and Q_2 are Q acting on the first and on the second variable. Then for every finite irreducible reversible chain

&emsp;m(x,y) = ½Σ_z ν_z∫_0^∞ (p_t(x,z) - p_t(y,z))²dt.

So the square root of m is the distance of the images of x and y in a Hilbert space. With F(x) = Σ_y π_ym(x,y) and M = Σ_x π_xF(x)

&emsp;m(x,y) ≤ F(x) + F(y) - M + √((2F(x)-M)(2F(y)-M)),

with equality if there are only two states and x ≠ y.

**Theorem 5 (all chains).** For every finite irreducible reversible chain m(x,y) ≤ (3/2 - 1/200)·K = 1.495·K for all x and y.

So 3/2 is not the best constant. The proof is in [GENERAL.md](GENERAL.md). One step of it, a finite statement about two real parameters, is proved by a computer program in ball arithmetic.

**Theorem 6 (stars).** Let the states be a centre 0 and leaves, with jumps only between the centre and a leaf. Then m(x,y) ≤ K for all x and y in each of three cases: if 2π_0 + min π_i ≥ 1, where the minimum is over the leaves; if all leaves jump to the centre at the same rate; if the mean time that a walk stays at a leaf before it jumps is at most K/4 for every leaf. The first case contains the walk with unit jump rates on every star with edge weights. The proof is in [STARS.md](STARS.md).

**Theorem 7 (fast mixing).** For a state x let s_x = ∫_0^∞(1 - min_z p_t(x,z))dt be its mean time to stationarity in separation, and let σ be the largest s_x. Then for every finite irreducible reversible chain m(x,y) ≤ ½K + (3/2)σ for all x and y. This is better than Theorem 5 if σ ≤ 0.663·K. The proof, and sharper bounds for given x and y, are in [SEPARATION.md](SEPARATION.md).

**Theorem 8 (few states).** For all x and y we have m(x,y) ≤ K for every reversible chain with 4 states, for every reversible chain with 5 states and uniform π, for every reversible chain with 5 states whose jumps form a tree, and for every star with 5 leaves. The proof is in [SMALL.md](SMALL.md). It writes a positive multiple of K - m(x,y) as a sum of squares and terms with positive coefficients, and exact computer algebra checks this.

**Theorem 9 (stars with at most three leaf rates).** If the rates at which the leaves of a star jump to the centre take at most three different values, then m(x,y) ≤ K for all x and y. The number of leaves and all masses may be arbitrary. The proof is in [RATES.md](RATES.md). It reduces the claim to 28 inequalities between polynomials, which a computer program proves in exact integer arithmetic.

| Best constant c in m(x,y) ≤ c·K | previous best bound [1] | here |
|---|---|---|
| birth-death chains | 3/2 | 1 (sharp) |
| 3 states | 3/2 | 1 (sharp) |
| jumps to random states | 3/2 | 1 (sharp) |
| stars, first two cases of Theorem 6 | 3/2 | 1 (sharp) |
| stars, third case of Theorem 6 | 3/2 | 1 |
| 4 states | 3/2 | 1 (sharp) |
| 5 states with uniform π, trees with 5 states, stars with 5 leaves | 3/2 | 1 (sharp) |
| stars with at most three different leaf rates | 3/2 | 1 (sharp) |
| all chains | 3/2 | 3/2 - 1/200 |
| all chains with σ < (2/3)K, σ as in Theorem 7 | 3/2 | 1/2 + (3/2)·σ/K |

For vertex-transitive chains, and more generally whenever Σ_x π_xE_xH_y is the same for all y, the bound m(x,y) ≤ K is known: then m(x,y) = ½E_xH_y [3, Proposition 14.5 and its proof], and E_xH_y ≤ 2K [3, Lemma 3.15]. This class contains the case of Theorem 3 with uniform π. For every reversible chain m(x,y) is at most the maximal mean hitting time [3, Proposition 14.5]. That m(x,y) is at most an absolute constant times K was proved in [3, Corollary 14.7], where a small constant was asked for.

## 2. Proof of Theorem 1

**Reduction to the ends.** Let x' ≤ x ≤ y ≤ y'. Let X and X' start from x and x' and move independently until they meet, then together, and let Y and Y' start from y and y' and do the same, independently of the first pair. Two walks that jump only between neighbours, and never at the same time, cannot exchange their order without meeting. So X' ≤ X and Y ≤ Y' at all times. When X' and Y' meet for the first time, X ≥ X' = Y' ≥ Y, so X and Y have met by then. Hence m(x,y) ≤ m(0,N).

**The law of the meeting time.** Let f and h be the laws at time t of the walks from 0 and from N, and let τ be the time at which these two walks meet. Exchanging the walks after τ shows that P(X_t < Y_t, τ ≤ t) = P(X_t > Y_t, τ ≤ t), and the last probability is P(X_t > Y_t). So

&emsp;P(τ > t) = P(X_t < Y_t) - P(X_t > Y_t) = f∧h, where a∧b = Σ_(u<v) (a_ub_v - b_ua_v).

Let d = f - h and g = θf + (1-θ)h with 0 ≤ θ ≤ 1. As ∧ is bilinear and antisymmetric, d∧g = f∧h for every θ. For a vector v write v̄_u = Σ_(w<u) v_w + v_u/2. For g with sum 1 we have d∧g = Σ_u d_u(1 - 2ḡ_u).

**Claim.** For every t, P(τ > t) ≤ B(t) := Σ_u d_u(1 - 2π̄_u).

Let q = g - π. Both d and q have sum 0, so summation by parts gives

&emsp;B(t) - P(τ > t) = 2Σ_u d_uq̄_u = -2Σ_u q_ud̄_u.

So it suffices to find θ and a number κ with (d̄_u - κ)q_u ≤ 0 for all u.

(i) *The shape of d̄.* By total positivity p_t(0,.) does not increase and p_t(N,.) does not decrease. So d is first ≥ 0 and then ≤ 0. The same holds for the differences d̄_(u+1) - d̄_u = (d_u + d_(u+1))/2. Hence d̄ does not decrease before a strict ascent and does not increase after a strict descent.

(ii) *The signs of q.* We have q_u/π_u = Σ_v p_t(u,v)(θδ_0 + (1-θ)δ_N - π)_v. The vector in brackets has at most two sign changes, and if it has two, their order is +, -, +. The matrix p_t is totally positive [2]. By the variation diminishing property, including its statement on the order of the signs, the signs of q are +, -, +, where blocks may be missing.

(iii) *The choice of θ.* If q = 0 the claim is clear. Otherwise q takes both signs. Call θ *left-bad* if there are l < k with q_l > 0 > q_k and d̄_l > d̄_k. Call it *right-bad* if there are j < r with q_j < 0 < q_r and d̄_r > d̄_j. If θ is neither, then d̄ is at each state with q > 0 at most as large as at each state with q < 0, so a suitable κ exists.

The two sets of bad values are open in [0,1], because q depends continuously on θ and d̄ does not depend on it. They are disjoint. Indeed, if θ is in both, then l < k, l < j, k < r and j < r by (ii). By (i) d̄ does not increase from k on, because d̄_l > d̄_k, and it does not decrease up to j, because d̄_r > d̄_j. If k ≤ j, then d̄_l ≤ d̄_j ≤ d̄_k, a contradiction to d̄_l > d̄_k. If j < k, then d̄_k ≥ d̄_r > d̄_j ≥ d̄_l > d̄_k, again a contradiction.

For θ = 1 the function q/π does not increase, so θ = 1 is not right-bad. For θ = 0 it does not decrease, so θ = 0 is not left-bad. As [0,1] is connected, it is not the union of two disjoint nonempty open sets, and neither set is all of [0,1]. So some θ is neither left-bad nor right-bad. This proves the claim.

**The time integral.** For the edge e between u and u+1 let r_e = 1/(π_uQ(u,u+1)) be its resistance and a_e = π_0 + ... + π_u. Let C(v) = Σ r_ea_e(1-a_e) over the edges e left of v. If e_- and e_+ are the edges on the left and on the right of v, then π_vQC(v) = a_(e_+)(1-a_(e_+)) - a_(e_-)(1-a_(e_-)) = π_v(1 - 2π̄_v), where the terms of missing edges are 0. So

&emsp;B(t) = Σ_u (f-h)_uQC(u) = (d/dt)(E_0C(X_t) - E_NC(X_t)).

At t = ∞ the difference is 0. Hence ∫_0^∞B(t)dt = C(N) - C(0) = Σ_e r_ea_e(1-a_e). This is ½Σπ_xπ_yR(x,y) with the commute times R(x,y), since on a path R(x,y) is the sum of r_e over the edges between x and y. The mean of E_xH_y over independent x and y with law π is K, so ½Σπ_xπ_yR(x,y) = K. Therefore m(0,N) = ∫_0^∞P(τ > t)dt ≤ K. ∎

## 3. Proof of Theorem 2

Let the states be 0, 1, 2 with masses π_i = u_i/s, s = u_0+u_1+u_2, and conductances a = π_0Q(0,1), b = π_0Q(0,2), c = π_1Q(1,2), at least two of them positive. Put

&emsp;e_1 = s(ab+ac+bc), e_2 = u_0u_1(b+c) + u_0u_2(a+c) + u_1u_2(a+b).

Then K = e_2/(s·e_1). The three meeting times solve the linear equations

- (u_1(a+b)+u_0(a+c))·m(0,1) - u_0c·m(0,2) - u_1b·m(1,2) = u_0u_1/s,
- (u_2(a+b)+u_0(b+c))·m(0,2) - u_0c·m(0,1) - u_2a·m(1,2) = u_0u_2/s,
- (u_2(a+c)+u_1(b+c))·m(1,2) - u_1b·m(0,1) - u_2a·m(0,2) = u_1u_2/s.

By Cramer's rule K - m(0,1) = u_2P/(s·e_1·D), where the determinant D is a polynomial with nonnegative coefficients, D > 0 because the two walks can reach the diagonal from every pair of states, and P is a polynomial with 57 terms. The expansion in `sim/three_states.py` shows that P is the sum of 45 monomials with positive coefficients and of

&emsp;ab²c[u_0u_1(u_0-u_1)² + u_1u_2(2u_0²-u_0u_1+u_1²)] + abc²[u_0u_1(u_0-u_1)² + u_0u_2(2u_1²-u_0u_1+u_0²)].

Both quadratic forms 2u²-uv+v² are positive, so P ≥ 0 and m(0,1) ≤ K. The masses and conductances are arbitrary, so the same holds for the other pairs by renaming the states. ∎

## 4. Proof of Theorem 4

Let Q_1+Q_2 act on functions of two variables. Since (Q_1+Q_2)m = -1 off the diagonal, the definition of ν says (Q_1+Q_2)m(x,y) = -1 + 1{x=y}ν_x/π_x². The mean of the left side under π×π is 0, so Σν_z = 1. Moreover ν_z ≥ 0, because m ≥ 0 and m(z,z) = 0. For fixed z

&emsp;(Q_1+Q_2)∫_0^∞(p_t(x,z)p_t(y,z)-1)dt = 1 - 1{x=y=z}/π_z².

So (Q_1+Q_2) applied to m(x,y) + Σ_z ν_z∫(p_t(x,z)p_t(y,z)-1)dt is 0. This function is therefore constant, and its mean under π×π is M:

&emsp;m(x,y) = M - Σ_z ν_z∫_0^∞(p_t(x,z)p_t(y,z)-1)dt.

Let e_x(z,t) = p_t(x,z) - 1, a function in the Hilbert space L²(ν×dt), with scalar product <.,.>. Taking the mean over y gives F(x) = M - Σ_z ν_z∫e_x(z,t)dt; this formula is also in the proof of [1, Proposition 4.3]. Since pq - 1 = (p-1) + (q-1) + (p-1)(q-1),

&emsp;m(x,y) = F(x) + F(y) - M - <e_x,e_y>.

For y = x this is 0, so |e_x|² = 2F(x) - M. Hence m(x,y) = ½|e_x|² + ½|e_y|² - <e_x,e_y> = ½|e_x-e_y|², which is the identity. The Cauchy-Schwarz inequality gives the bound. For two states the functions e_x(z,.) are multiples of e^(-λt), and e_x = -(π_y/π_x)e_y, so there is equality for x ≠ y. ∎

## 5. Proof of Theorem 3

We may take the rate to be 1, where a walk may also choose its present state. Then E_xH_y = 1/π_y for x ≠ y, so K = Σ_(y≠x) 1 = n - 1. We may assume x ≠ y. For n = 2 we have m(x,y) = K, and for n = 3 the claim is Theorem 2.

Let n ≥ 4. The first of two walks to choose a new state does so after a mean time of ½. So, with F and M as in Theorem 4, m(x,y) = ½(1 + F(x) + F(y)) for x ≠ y. Taking the mean over y with law π, where m(x,x) = 0, we get F(x)(1+2π_x) = 1 - π_x + M. We divide by 1 + 2π_x and take the mean over x. With S = Σπ_x²/(1+2π_x) we have Σπ_x/(1+2π_x) = 1 - 2S, so M = (1+M)(1-2S) - S, that is, 2SM = 1 - 3S. Hence F(x) ≤ 1 + M = 1/(2S) - ½. The function u²/(1+2u) is convex, so S ≥ 1/(n+2). It follows that F(x) ≤ (n+1)/2 and m(x,y) ≤ (n+2)/2 ≤ n - 1 = K. ∎

## 6. Scope

The proofs are not formalized. Four proofs use a computer. Theorem 2 uses the expansion of a polynomial with integer coefficients by computer algebra (`sim/three_states.py`). Theorem 5 uses `sim/certify.py`, which proves Proposition 11 of [GENERAL.md](GENERAL.md) in ball arithmetic with python-flint. Theorem 8 uses `sim/check4.py`, `sim/check5u.py` and `sim/check_trees.py` in exact arithmetic. Theorem 9 uses `sim/check_rates.py`, which computes 30 polynomials (two of the 28 cases are split into two parts) with python-flint and proves in integers that they are nonnegative. The other programs are tests in floating point on random chains, and the proofs do not depend on them: `sim/meeting.py` tests Theorems 1 and 4, `sim/general.py` tests Theorem 5 and the lemmas of its proof, `sim/stars.py` tests Theorem 6, and `sim/separation.py` tests Theorem 7. For general chains with 5 or more states the inequality m(x,y) ≤ K is not proved here. For the classes of Theorems 1 and 3 and of the first two cases of Theorem 6 equality holds for the chains with two states and x ≠ y. For birth-death chains and for general chains with 3 states, m(0,1)/K also tends to 1 if there are 3 states, the conductances are fixed and π_2 tends to 0. The classes of Theorem 8 are treated in [SMALL.md](SMALL.md). In the class of Theorem 9 there is equality for x ≠ y if there is one leaf, and for every larger number of leaves m(0,1)/K can be as close to 1 as we like ([RATES.md](RATES.md), Section 6). Theorem 3 is not tested separately.

## References

1. Z. Loevseth. The mean coalescence time of reversible random walks is less than the maximal commute time. Hexagon preprint 2612.06349, version 2, 2026.
2. S. Karlin. Total Positivity, Volume I. Stanford University Press, 1968.
3. D. Aldous, J. A. Fill. Reversible Markov Chains and Random Walks on Graphs. Unfinished monograph, 2002, recompiled 2014. https://www.stat.berkeley.edu/~aldous/RWG/book.html
