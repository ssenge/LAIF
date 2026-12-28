# Joint updates of several output neurons in a spike-timing learning rule

The rule is Algorithm 1 of arXiv:2505.10272v3 ("the source"). P(k) is its matrix of spike-triggering probabilities, and the goal is P(k) -> I.

## 0. The rule analysed

1. Line 5 as printed has no "+ w_j(k)". Read literally, w_1(k+1) = alpha_1 w_1(k) o (B+Z) has the signs of B+Z, so in general p_1
   is not a probability vector after one step. The text says that w_1 follows Eq. (1). We use w_j(k+1) = w_j(k) + D_j - sum_{i<j} (<D_j,w_i>/|w_i|^2) w_i,
   D_j = alpha_j w_j o (B_j+Z_j) (o = entrywise product, Z_j with independent Unif[-1,1] entries). For j = 1 this is Eq. (1), as the text says.
2. lambda_1 > ... > lambda_d > 0, as in the example of Figure 5 and in Appendix A.5 of the source. (Section 4 there writes the increasing order; with it
   neuron 1 would align with e_d, so we read this as a relabelling.)
3. w_i on the right is the old vector w_i(k), as printed. With the new vectors the step changes by O(alpha^2), and by
   O(alpha^2 V) near a limit (V in Section 5), so all statements hold for that version too, with other constants.
4. Signs. **Prop. 0.** For the rule in 1, all d >= 2, all lambda, all small alpha_1, alpha_2 > 0 and all positive initial
   weights, some weight of w_2 becomes negative with positive probability.
   Proof. Take B_1 = B_2 = e_1, Z_1 near -e_1, Z_2 near e_1. In the limit case w_1 is constant and D_2 = 2 alpha_2 w_21 e_1, so
   w_2i falls by 2 alpha_2 w_21 w_11 w_1i/|w_1|^2 per step (i >= 2) and w_21 does not fall. After finitely many steps
   w_2i < 0. By continuity this holds on an open set of (Z_1,Z_2), which has positive probability. []
   Then p_2 has a negative entry and the draw of B_2 is not defined.
   **Minimal change (pruning):** a weight that reaches a value <= 0 is set to 0 and stays 0. The base rule (1) is
   multiplicative, so there a zero weight stays zero as well. Up to the first pruning the two rules coincide.
   For neuron 2 the ODE limit is the same if a negative weight is set to 0 without absorption, or stays negative and counts as 0 in p_2:
   at w_2i = 0 the drift is -r_2 c_21 w_1i < 0, and a coordinate with p_2i = 0 does not enter c_21. Projecting the whole vector w_j + D_j
   instead of D_j is a different rule: from equal weights w_2 is orthogonal to w_1 after one step, so almost surely it has a negative entry at once, for every rate.
   All theorems are for the pruned rule. "Some w_jj is pruned" means for the rule without pruning: a weight became negative.

Small-rate ODE, alpha_j = alpha r_j, t = alpha k, g_j = w_j o p_j, p_j = lambda o w_j/<lambda,w_j>:
  w_j' = r_j ( g_j - sum_{i<j} c_ji w_i ),  c_ji = <g_j,w_i>/|w_i|^2,  zero coordinates stay zero.   (ODE)
It is homogeneous in each w_j, so directions evolve on their own; it is triangular (neuron j sees only i <= j).
g_j >= 0 and w_1 > 0 at all times, so at w_ji = 0 the free derivative is -r_j sum_l c_jl w_li < 0: zeros are hit transversally.

## 1. Theorem 1 (d = 2, exact)

rho = lambda_2/lambda_1 < 1, R = r_2/r_1, x = w_12/w_11, y = w_22/w_21, z = y/x. Assume rho x(0) < 1 (that is p_11 > p_12).
(a) y(0) >= x(0), R < 1, or y(0) > x(0), R = 1: the ODE converges to P = I.
(b) y(0) <= x(0), R > 1, or y(0) < x(0), R = 1: w_22 hits 0 in finite time, and p_2 = e_1 from then on.
(c) y(0) = x(0), R = 1: w_2 stays parallel to w_1, p_2 -> e_1.
**Equal initial weights (x = y = 1): the limit is I if and only if r_2 < r_1, for every lambda_1 > lambda_2.**

Proof. With H = (1-rho x)/(1+rho x) and G = (1+x^2 z)(1-rho x z^2)/((1+rho x z)(1+x^2)):
  x' = -r_1 x H,   y' = r_2 (1+xy)(rho y^2 - x)/((1+rho y)(1+x^2)),   z' = r_1 (z H - R G).
x decreases to 0, H increases to 1, and x >= x(0) e^{-r_1 t}. At z = 1, G = H; this gives (c).
*z <= 1:* (1-rho x z^2)/(1+rho x z) >= H, so G >= H(1+x^2 z)/(1+x^2), and
  z' <= r_1 H [ z - R(1+x^2 z)/(1+x^2) ] <= -r_1 H [ (1-z) + (R-1) ]/(1+x^2),
using z - (1+x^2 z)/(1+x^2) = -(1-z)/(1+x^2). In (b) z stays <= z(0) and the right side is bounded away from 0, so z = 0
at a time <= (1+x(0)^2) / (r_1 H(0) (R - z(0))). With w_22 = 0 we have g_2 parallel to e_1, so w_22 stays 0.
*z >= 1:* G <= H z, since (1+x^2 z)/(1+x^2) <= z and (1-rho x z^2)/(1+rho x z) <= H. Hence z' >= r_1(1-R) H z.
In (a) with R < 1, z -> infinity. With R = 1, z(0) > 1, z is nondecreasing, and as x -> 0, z' >= r_1(z - 1 - o(1)(1+z)), so
again z -> infinity. Suppose rho y^2 <= x for all t. Then y -> 0. From G <= (1+x^2 z)/(1+x^2) <= 1 + x^2 z,
z' >= r_1 [ z(H - R x^2) - R ], and int(1-H), int x^2 are finite, so z >= c e^{r_1 t} and y = xz >= c' > 0, a contradiction.
So rho y^2 > x at some time. This persists, since at rho y^2 = x we have y' = 0 > x'. From then on y' > 0, x -> 0, and
y' >= r_2 y (1-o(1)) once y is large. So y -> infinity, either as t -> infinity, or because w_21 hits 0 at a finite time.
In the second case p_2 = e_2 exactly from then on (w_21' <= 0 and w_22' > 0). []

## 2. Theorem 2 (any d, rates not decreasing)

Let w_1(0) be parallel to w_2(0), positive, with p_11(0) > p_1i(0) for i >= 2 (e.g. equal weights). If r_2 >= r_1, then
p_2 -> e_1 in the ODE. So for such starts r_2 < r_1 is necessary for the limit I.
Proof. z_i = w_2i/w_1i. Claim: z_1 = max z_i at all times. If z_i = z_1 = max, the projection terms in (log z_i)' and
(log z_1)' are equal, and with s = p_1i/p_11 = p_2i/p_21 < 1:
(log z_i)' - (log z_1)' = (s-1)(r_2 p_21 - r_1 p_11) <= 0, because z_1 = max gives p_21 >= p_11. Zeros only help. (For
r_2 = r_1 use r_2 + eta and let eta -> 0.) So w_2i/w_21 <= w_1i/w_11 -> 0. []

## 3. Theorem 3 (d >= 3: a wrong limit for decreasing rates, however slow)

Fix d >= 3, 0 < R = r_2/r_1 < 1 and a_1 < ... < a_d. Let lambda_i = exp(-s a_i), equal initial weights. There is
s_0(R,a) > 0 such that for 0 < s < s_0 the ODE has p_1 -> e_1 and **p_2 -> e_d**. With Theorem 5: for the stochastic
rule, P( p_2(k) -> e_d ) >= 1 - C exp(-c/alpha) (neurons 1 and 2 alone form a closed system, and the limit axes 1 and d are distinct).
The set of such (lambda, R) contains an open set.

Proof. *Step 1, absorbing order.* Let i < l with p_2l >= p_2i and w_1i >= w_1l. Then w_2l > w_2i, so w_1i/w_2i >= w_1l/w_2l and
  (log w_2i/w_2l)' = r_2 [ p_2i - p_2l - c_21 ( w_1i/w_2i - w_1l/w_2l ) ] <= -r_2 (p_2l - p_2i) <= 0.
From equal weights w_1i >= w_1l always holds. So once p_2l > p_2i, this holds for all later times.
*Step 2, the order flips.* Take r_1 = 1, tau = t/d, L_i = -s(a_i - mean a), log w_ji = eta_ji up to a common constant.
Expanding at equal weights and lambda,
  d eta_1/d tau = L + eta_1 + O(s^2),   d eta_2/d tau = R( L + 2 eta_2 - eta_1 ) + O(s^2)   on any fixed interval,
so eta_1 = (e^tau - 1)L + O(s^2) and eta_2 = f(tau) L + O(s^2) with f' = R(2 + 2f - e^tau), f(0) = 0:
  f = -1 + (R-1)/(2R-1) e^{2R tau} + R/(2R-1) e^tau   (R != 1/2),    f = -1 + (1 - tau/2) e^tau   (R = 1/2).
For every R in (0,1), f -> -infinity. Take tau_0 with f(tau_0) = -2. There, for all i < l,
  log(p_2i/p_2l) = (1+f)(L_i - L_l) + O(s^2) = -s(a_l - a_i) + O(s^2) < 0 for small s, with all weights positive.
*Step 3.* By Step 1, p_2d > p_2i for all i < d at all later times, with a gap that does not shrink; p_2d >= 1/d. So
p_2i/p_2d -> 0 exponentially. These are strict conditions at a finite time, hence open in (lambda, R). []

Mechanism: near equal weights the projection on w_1 removes the direction that w_1 is learning, and w_1 learns the order of
lambda. The remainder drives w_2 along the reversed order.

The source reports that slower rates reduce wrong alignments at lambda = (10,7.5,5); the ODE limit there is I (numerically), which agrees. Theorem 3
shows that this does not extend to all intensities. It concerns close intensities: for a = (0,1,2) neuron 2 goes to e_3 for s up to about
0.035, 0.065, 0.070, 0.058, 0.028 at R = .1, .3, .5, .7, .9 (numerical ODE). C, c, alpha_0 depend on lambda and R.

## 4. Theorem 4 (sufficient condition: separated time scales)

Let lambda_1 > ... > lambda_d and W(0) > 0 with lambda_j w_jj(0) > lambda_i w_ji(0) for all i > j (true for equal weights).
There is kappa_2 > 0 depending on lambda, W(0), and then kappa_j > 0 depending also on r_1..r_{j-1}, such that
r_j <= kappa_j for j = 2..d (r_1 = 1) implies P -> I in the ODE.
**Explicit for neuron 2, equal weights:** with S = sum lambda, D_1 = (lambda_1-lambda_2)/S, Lam = S/lambda_2,
  r_2/r_1 <= D_1 min( log(lambda_2/lambda_3)/(8 Lam), 0.69/(4 Lam + d - 1) )   implies p_2 -> e_2   (d >= 3).

Proof, neuron 2. x_i = w_1i/w_11 satisfies x_i' <= -r_1 D_1 x_i, so int x_i dt <= 1/(r_1 D_1). While w_2m <= 2 w_22 for all m,
  c_21 w_12/w_22 <= x_2 sum_m p_2m w_2m/w_22 = x_2 p_22 sum_m (lambda_m/lambda_2)(w_2m/w_22)^2 <= 4 Lam x_2.
For m >= 3: (log lambda_2 w_22/(lambda_m w_2m))' >= r_2[ p_22 - p_2m - 4 Lam x_2 ]. The total loss is
<= 4 Lam r_2/(r_1 D_1) <= half of the initial value, so p_22 > p_2m at all times and w_2m/w_22 <= e^{0.69} < 2.
For m = 1: c_21 w_11 >= g_21 w_11^2/|w_1|^2, so (log w_21/w_22)' <= r_2[ sum_{i>=2} x_i + 4 Lam x_2 - p_22 ], and
w_21/w_22 <= e^{0.69} < 2. This closes the bootstrap. Then p_22 is bounded below, the last display gives w_21/w_22 -> 0,
and the display for m >= 3 gives p_2m/p_22 -> 0, all exponentially. []
Neuron j. Neurons l < j do not depend on r_j. Suppose they converge to e_l exponentially, u_l = w_l/w_ll, |u_l - e_l| <= C e^{-g t}.
Up to a fixed time T, ratios of w_j change by a factor e^{O(r_j T)}. After T, for l < j,
w_jl' <= r_j g_jl (1 - 1/|u_l|^2) <= C r_j e^{-g t} w_jl, so w_jl grows by at most a bounded factor close to 1; the loss in
log( lambda_j w_jj/(lambda_i w_ji) ), i > j, and in log w_jj is <= C r_j int e^{-g t} |w_j|/w_jj dt = O(r_j/g) while |w_j|/w_jj is
bounded. For small r_j the initial gaps keep half their size and |w_j|/w_jj stays bounded, so p_jj >= p_0 > 0,
p_ji/p_jj -> 0 for i > j, w_jj grows exponentially while w_jl stays bounded, and p_jj -> 1 exponentially. []

## 5. Theorem 5 (from the ODE to the stochastic rule)

Z has independent Unif[-1,1] entries. Let the ODE from W(0) > 0 converge to p_j = e_{sigma(j)}, j = 1..d, with sigma injective
(sigma = id: the limit I). For every gamma < min r_j there are C, c, alpha_0 > 0 (depending on lambda, r, W(0), gamma) such that
for alpha <= alpha_0, with probability >= 1 - C e^{-c/alpha}:
  sum_j |p_j(k) - e_{sigma(j)}|_1 <= C e^{-gamma alpha k}   for ALL k >= 0.
So failure probability <= eps needs only alpha <= min(alpha_0, c/log(C/eps)), and error delta is reached after
k = log(C/delta)/(gamma alpha) steps. It also holds for the first m neurons alone (triangular system).
**Converse part.** If in the ODE some w_jj hits 0 in finite time, then P(P(k) -> I) <= C e^{-c/alpha}.
**Corollary (equal weights).** As alpha -> 0: for d = 2, P(P(k) -> I) -> 1 if r_2 < r_1; for every d >= 2, P(P(k) -> I) -> 0 if r_2 > r_1. Both
hold exponentially in 1/alpha.

Proof. *Local part.* m_ji = |w_ji|/w_{j,sigma(j)}, V = sum_j sum_{i != sigma(j)} m_ji. Relabel so that sigma = id (lambda is not used).
Let u_l = w_l/w_ll. For l < j, <D_j,u_l>/w_jj = alpha_j ( m_jl Y_jl + Y_jj u_lj ) + O(alpha V^2), |u_l|^2 = 1 + O(V^2). So before
pruning and division by 1 + alpha_j Y_jj + O(alpha V^2):
  i > j: m_ji (1 + alpha_j Y_ji) + O(alpha V^2);     l < j: m_jl - alpha_j Y_jj u_lj + O(alpha V^2).
In the second line the multiplicative term cancels: the coordinate is frozen and only decays relative to w_jj. When B_jj = 1,
Y_jj = 1 + Z >= 0, so the term -alpha_j Y_jj u_lj is <= 0; B_jj = 0 has probability O(V). With pruning at 0 and
E Y_jj = p_jj = 1 - O(V), E Y_ji = p_ji = O(V):
  |V+ - V| <= C alpha V,    E[V+ | past] <= V (1 - alpha min r_j + C alpha^2 + C alpha V).
Take V <= v_0 small, and s = c_0/alpha. By the pathwise bound, E[(V+/V)^s] <= exp( -s alpha gamma' + C s^2 alpha^2 ) <= e^{-s alpha gamma}
for gamma < gamma' < min r_j and small c_0. So (V_k e^{gamma alpha k})^s, stopped when V > v_0, is a supermartingale, and from
V <= v_0/4 the probability that V_k e^{gamma alpha k} ever exceeds v_0 is <= 4^{-c_0/alpha}.
*Finite time.* Normalise w_j to sum 1. On the product of simplices <lambda,w_j> >= lambda_d and |w_j|^2 >= 1/d, so away from prunings
M(k+1) = M(k) + alpha( F(M(k)) + xi_k ) + O(alpha^2), with F Lipschitz also slightly beyond the faces, and xi_k a bounded
martingale difference. Azuma and Gronwall give P( sup_{k <= T/alpha} |M(k) - m(alpha k)| > eta ) <= C e^{-c eta^2/alpha} up to the first
zero. All zeros are transversal (Section 0). In normalised variables the last positive coordinate of w_j equals 1, so at most d-1 coordinates of w_j are ever pruned, and the ODE has at most (d-1)^2 zeros. Let tau_1 < ... < tau_n be the distinct zero times up to T; several coordinates may share one. Since w_1 > 0 on [0,T], compactness gives delta, b > 0 such that every positive coordinate below delta of a neuron j >= 2, at any state within delta of the trajectory, has drift <= -b. Pruning one coordinate of w_j changes the drift of another coordinate w_ji only through the normalisation, by at most a constant times w_ji, and the drift of the other neurons is continuous there. So, for delta small enough, this holds whatever has been pruned already. Suppose the error is at most eta_a at time tau_a - K eta_a, with K = 4/b and eta_a small. The ODE coordinates that vanish at tau_a are then >= b K eta_a > eta_a, so their stochastic versions are not yet pruned. In the window their drift differs from the ODE drift at tau_a, which is some -b' <= -b, by O(eta_a). They start at most at b' K eta_a + eta_a + O(eta_a^2) and would lose 2 b' K eta_a + O(eta_a^2), and b' K eta_a >= 4 eta_a, so they are pruned by time tau_a + K eta_a, outside an event of probability C e^{-c eta_a^2/alpha}. In this window both processes move by O(eta_a), and all coordinates that do not vanish at tau_a stay above a fixed positive bound. After it the two sets of positive coordinates agree and the error is at most C' eta_a. Between windows the sets are equal and Gronwall applies. After at most (d-1)^2 windows the error is C'' eta_1, with C'' independent of alpha. Choose T, not a zero time, with V(m(T)) <= v_0/8, fixed (independent of eps), then eta.
*Converse.* The finite-time part shows that w_jj is pruned, and then p_jj = 0 forever. []

*Corollary, r_2 > r_1.* It remains to see that w_22 hits 0 in finite time. y = w_22/w_21, x = w_12/w_11. Theorem 2 gives
y <= x -> 0 (likewise all other ratios). For t >= T(eps), y' <= -r_2 (1-eps) x, since p_22 y = O(x^2), w_21'/w_21 = O(eps), y <= x. Also
x' >= -r_1 x. So y would fall by at least (r_2/r_1)(1-eps) x(T) > x(T) >= y(T) in total; hence y = 0 at a finite time. Apply the
converse part. The same argument with y_i = w_2i/w_21 <= x_i = w_1i/w_11 shows that every w_2i, i >= 2, hits 0 in finite time. By the finite-time
part all of them are pruned with probability >= 1 - C e^{-c/alpha}, and then p_2 = e_1 exactly (w_21 stays positive: from then on each step multiplies it by 1 + O(alpha)). []

Comparison. Theorem 2.2 of the source (one neuron) asks for alpha of order eps for failure probability eps, with explicit constants. Here alpha of order
1/log(1/eps) suffices as eps -> 0, with constants that are not explicit.

What "aligned" means near I: p_jj -> 1 at exponential speed, with no constant error left. The unnormalised w_jl (l < j) does not
go to 0 in general; it freezes, and only its ratio to w_jj vanishes. If w_jl is pruned, it is exactly 0 from then on.

## 6. Numerical observations and cases not covered

- lambda = (10,5,3), rate ratios (1,.75,.5), equal weights: numerically the ODE has the limit (e_1,e_2,e_2). w_31 hits 0 at t = 7.98 and w_33 at t = 12.75.
  Given these two zeros, the converse part of Theorem 5 applies. The zeros come from numerical integration, not from a validated enclosure.
- lambda = (10,7.5,5), the same ratios: numerically the limit is I. w_31 hits 0 at t = 9.21, so for small rates the rule without pruning reaches a
  negative w_31 with probability -> 1.
- d = 3, lambda = (1,.95,.9): on the grid r_2/r_1 = .01, ..., .99 neuron 2 goes to a wrong axis for the ratios .18 to .75. So the good ratios do not
  form an interval (0,R*) in general.
- Not covered: the exact region of (lambda, r) for d >= 3; explicit kappa_j for j >= 3; r_2 = r_1 for the stochastic rule; explicit C, c, alpha_0; d = 2 with
  starts outside Theorem 1. The explicit kappa_2 is far from sharp (about 0.002 for (10,7.5,5)).
