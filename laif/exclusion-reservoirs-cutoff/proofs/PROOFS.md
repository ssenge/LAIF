# Exclusion with reservoirs of different densities on general graphs: mixing time and cutoff

## Setting
Sites V, n = |V|. Edge e = {u,v} rings at rate eta_e and swaps the contents of u and v. Site v is refreshed at rate xi_v to an independent Bernoulli(h_v). Every component of the graph contains a site with xi_v > 0.
L = killed generator (symmetric), lambda = smallest eigenvalue of -L, u_t = e^{tL} 1, S(t) = |u_t|_2^2, tau = tau_hit = max_x E_x[killing time].
P_eta^t = law at time t from the deterministic start eta. dbar(t) = max over eta, zeta of TV(P_eta^t, P_zeta^t). d(t) = max over eta of TV(P_eta^t, pi). So d <= dbar <= 2d. t_mix(eps) = inf{t : d(t) <= eps}. T_s = inf{t : S(t) <= s}, t* = T_1.

Facts: S(t) = sum_x u_{2t}(x). S(t+s) <= e^{-2 lambda s} S(t). S is continuous and decreasing, S(0) = n.

## Results

**Theorem 1 (all rates, all densities in [0,1]).**
(a) S(t)/(1+S(t)) <= dbar(t) <= S(t/2), and d(t) >= S(t)/(4+S(t)).
(b) T_{4 eps/(1-eps)} <= t_mix(eps) <= 2 T_eps for 0 < eps < 1. With T = T_{1/4}: T/2 <= t_mix(1/4) <= 2T.
(c) d(t) >= (1/2) max_x u_t(x) >= (1/2) max(1 - t/tau, e^{-lambda t}). So t_mix(eps) >= (1-2 eps) tau for eps < 1/2, and t_mix(1/4) <= tau log(4n).
(d) Both orders tau and tau log n occur.

**Theorem 2 (densities away from 0 and 1).** Let h_v lie in [q/2, 1-q/2] whenever xi_v > 0, with 0 < q <= 1. Put r = q/2, v0 = (q/4)(1-q/4), K = 9/(2 v0), C = r^{-K}/(4.5 (1-r)^2). For every graph, all rates and all t, with S = S(t),

    dbar(t) <= sqrt(C S) + (10/3) C S.

C depends on q only.

**Corollary 3 (cutoff).** Under the condition of Theorem 2, for n >= 2 and s >= 0:

    d(t* - s) >= 1 - 4/(4 + e^{2 lambda s})  (s <= t*),      d(t* + s) <= sqrt(C) e^{-lambda s} + (10/3) C e^{-2 lambda s}.

Hence |t_mix(eps) - t*| <= c(q,eps)/lambda for each eps in (0,1). A sequence of such systems with q fixed has cutoff if and only if lambda t_mix(1/4) -> infinity. The cutoff is then at t*, with window O(1/lambda).

The density condition cannot be dropped for the location t*: for n isolated sites with rate 1 and h = 0, dbar(t) = 1-(1-e^{-t})^n falls at log n, while t* = (1/2) log n.

## Proof of Theorem 1
Graphical construction: the content of x at time t is traced back along a path that is a walk with generator L until it is refreshed. A = set of sites whose path reaches time 0. P(x in A) = u_t(x).

*Upper bound.* Use the same rings and refresh labels for both starts. They differ at most on A, so dbar(t) <= sum_x u_t(x) = <1, e^{tL} 1> = S(t/2).

*Strong Rayleigh property.* A deterministic start has generating polynomial prod z_x^{eta_x}, which is real stable. A swap with probability theta keeps stability (Borcea, Branden, Liggett). A refresh with probability theta is a swap with probability theta with a new site holding an independent Bernoulli(h_v) label, followed by setting the variable of the new site to 1; so it keeps stability. The time evolution is a limit of products of such steps (Trotter), and limits of stable polynomials are stable or 0. So P_eta^t and its limit pi are strongly Rayleigh, and labels at different sites are not positively correlated.

*Lower bound.* Let Z = sum_x u_t(x) sigma(x). For the starts all 1 and all 0 the means differ by sum_x u_t(x)^2 = S. By negative correlation each variance is at most S/4. For two laws P, Q with mean difference D and variances V, W, Cauchy-Schwarz for the integral of (Z - midpoint)(dP - dQ) gives D^2 <= 2 TV (V + W + D^2/2), so TV >= D^2/(D^2 + 2(V+W)). With D = S this is S/(1+S). The mean of Z under pi has distance at least S/2 from one of the two means, and Var_pi Z <= S/4, so d >= (S^2/4)/(S^2/4 + S) = S/(4+S).

*(b)* d(t) <= dbar(t) <= S(t/2) <= eps at t = 2T_eps. If d(t) <= eps, then S/(4+S) <= eps, so S <= 4 eps/(1-eps). For eps = 1/4 and t = t_mix(1/4): dbar(t) <= 1/2, so S(t) <= 1, and by (c) max u_t <= 1/2. Then u_{2t} = e^{tL} u_t <= u_t/2, so S(2t) <= S(t)/4 <= 1/4 and T <= 2t.

*(c)* The marginal at x for the starts all 1 and all 0 differs by u_t(x), so dbar >= max u_t. At the maximizer x, tau = E_x[killing time] <= t + u_t(x) tau. With the eigenfunction f >= 0 of lambda, u_t >= e^{tL} f/max f = e^{-lambda t} f/max f. For the upper bound, (-L)^{-1} has norm tau on l^infinity and is symmetric, so 1/lambda <= tau and S(t) <= n e^{-2t/tau}; hence 2 T_{1/4} <= tau log(4n).

*(d)* No edges, all xi = 1: tau = 1, S = n e^{-2t}, so t_mix(1/4) >= T_{4/3} = (1/2) log(3n/4). One site with xi = 1 and n-1 sites with xi = log n, no edges: tau = 1 and S(t) = e^{-2t} + (n-1) n^{-2t}, so T_{1/4} <= 2 for large n and t_mix(1/4) is of order tau. By continuity, edges of very small rate make both graphs connected. QED

## Proof of Theorem 2
Put h_v = 1/2 where xi_v = 0. "SR" means strong Rayleigh: the multiaffine generating polynomial is real stable.

### 1. Cited facts and three lemmas
(F1) [Borcea, Branden, Liggett, "Negative dependence and the geometry of polynomials", JAMS 2009] Real stability of multiaffine polynomials is
preserved by f -> (1-theta) f + theta f(z_a <-> z_b), 0 <= theta <= 1 (partial symmetrization).
(F2) [same] The symmetric homogenization of an SR law on {0,1}^n is SR on {0,1}^{2n} (total always n, first n coordinates have the given law).
(F3) [Branden 2007] A real multiaffine f is stable iff d_i f d_j f - f d_ij f >= 0 on all of R^n, for all i != j.
(F4) Elementary closure: products in disjoint variables, real specialization, coefficient extraction, limits, and the substitution
z -> phi(z) (times its denominator) for a Mobius map phi preserving the upper half-plane. SR passes to marginals and conditionings on coordinates, and
SR implies pairwise covariances <= 0.

**Refresh preserves stability.** During a short time v is refreshed with probability e. For f = A + z_v B the new polynomial is
A(1-eh+ehz) + B(e(1-h) + (1-e(1-h))z) = (1-eh+ehz)(A + phi(z)B), and phi has determinant 1-e > 0. So it is stable by (F4).
With (F1) and Trotter, P_t preserves stability; other variables may be carried along as spectators.

**Lemma 1.** Let the start xi have independent coordinates, P(xi_y=1) = rho_y. Then (1-xi, eta_t) is jointly SR.
*Proof.* At time 0 the polynomial is prod_y((1-rho_y) w_y + rho_y z_y), which is stable; now apply P_t to z. QED

**Lemma 2 (row sums).** For an SR law with variances v_x and covariances c_xz: sum_{x != z} |c_xz| <= v_z.
*Proof.* In the homogenization the total is constant, so the covariances of z with all other coordinates add up to -v_z, and all are <= 0. QED

**Lemma 3 (third cumulants).** For three coordinates of an SR law, kappa = E[(X1-m1)(X2-m2)(X3-m3)] satisfies kappa^2 <= 4 |c12 c13 c23|.
*Proof.* If some m_i is 0 or 1 both sides vanish. Otherwise E prod z_i^{X_i} = prod(1+(z_i-1)m_i) * e(w), w_i = (z_i-1)/(1+(z_i-1)m_i),
a Mobius map preserving the half-plane, so e(w) = 1 + c12 w1w2 + c13 w1w3 + c23 w2w3 + kappa w1w2w3 is stable. (F3) for the pair (1,2) at w1=w2=0, w3=s:
c13 c23 s^2 - kappa s - c12 >= 0 for all real s. The discriminant gives the claim. QED
(The check reaches 0.995 of the bound.)

### 2. Information at the fair start
Let mu_rho be the law of eta_t from the product start with means rho in [0,1]^V, and F(rho) = F_eta(rho) = mu_rho(eta). F is multiaffine in rho.
Write * = (1/2,...,1/2), g_y(rho) = d_y log F(rho), and for delta in [-1,1]^V: I_delta = E_{mu_*}[(sum_y delta_y g_y(*))^2].

**Proposition 4.** I_delta <= C S(t) for all delta in [-1,1]^V.

*Step 1 (splitting the noise).* Given the graphical construction, the labels eta(x) are independent: Bernoulli(h_v) if the backward path of x was last
refreshed at v, Bernoulli(rho_y) if it reaches y unrefreshed. Put r = q/2, h' = (h-r/2)/(1-r), rho' = (rho-r/2)/(1-r). Then h' in [q/4, 1-q/4], and *' = *.
So eta = X with each coordinate independently replaced by a fair coin with probability r, where X is the process at time t with h', rho'.
Hence eta is a randomized function of (R, X_R), R the set of sites that were not replaced. R is independent of X and contains each site with probability 1-r.
The score of eta is the conditional expectation of the score of (R, X_R), so I_delta <= the information of (R, X_R).

*Step 2 (the process along a revealing order).* Give the sites independent uniform clocks; R_p = sites with clock <= p. Reveal X_x at its clock. R_{1-r} has the law of R.
Given the revealed values zeta, the law of (1-xi, X_unrevealed) is SR (Lemma 1, conditioning). All quantities below are conditional on zeta, at rho = *:
m_x, v_x = m_x(1-m_x), c_xz, and U_x = (1-r)^{-1} sum_y cov(xi_y, X_x)/(1/4).
Each summand is >= 0, and U_x is the derivative of m_x at fixed zeta in the direction rho -> rho + s1. (Indeed d/drho'_y of the log weight is (xi_y - 1/2)/(1/4).)
For direction delta the derivative U_x^delta has |U_x^delta| <= U_x. Given zeta, X_x is a mixture of Bernoulli laws with means in [q/4,1-q/4] (condition also on the construction), so v_x >= v0.
Revealing x adds the score increment U_x^delta (X_x - m_x)/v_x. Increments are martingale differences, so with W(p) = E sum_{x not in R_p} U_x^2,

    I_delta <= int_0^{1-r} dp/(1-p) E sum_{x not in R_p} (U_x^delta)^2/v_x <= (1/v0) int_0^{1-r} W(p) dp/(1-p).

At p = 0, sum_y cov(xi_y,X_x)/(1/4) = u_t(x), so W(0) = S/(1-r)^2.

*Step 3 (one reveal).* Reveal z. For unrevealed x put b = |c_xz|/v_z. Then P(X_x=1 | X_z) = m_x + c_xz (X_z-m_z)/v_z; differentiate at fixed X_z:

    U_x' = U_x + b U_z + ((X_z-m_z)/v_z) (k_xz + b(1-2m_z) U_z),   k_xz = derivative of c_xz.

k_xz = (1-r)^{-1} sum_y kappa(xi_y, X_x, X_z)/(1/4). Lemma 3 for (1-xi_y, X_x, X_z), then Cauchy-Schwarz over y, gives

    |k_xz| <= 2 sqrt(|c_xz|) sqrt(U_x U_z).                                   (*)

Therefore E U_x'^2 - U_x^2 <= 2b U_xU_z + b^2 U_z^2 + (2/v_z)(4|c_xz| U_xU_z + b^2 U_z^2).
Sum over ordered pairs x != z, using 2U_xU_z <= U_x^2+U_z^2, Lemma 2 (also sum_x b^2 <= sum_x b <= 1) and v <= 1/4. With Sigma = sum U_x^2, the four terms are at most
Sigma/(2v0), Sigma, 2Sigma/v0, 2Sigma/v0. The revealed site itself drops out, which contributes -Sigma and cancels the second term.
Each unrevealed site is revealed at rate 1/(1-p), so W' <= (K/(1-p)) W with K = 4.5/v0, and W(p) <= W(0)(1-p)^{-K}.
Insert: I_delta <= (W(0)/(v0 K)) r^{-K} = S r^{-K}/(4.5(1-r)^2) = C S. QED

### 3. From the fair start to every start
Fix eta. The coefficient of z^eta in the joint polynomial of (1-xi, eta_t) from * is stable in w (Lemma 1). Its coefficients are real, so it also has no zeros with all w_y in the open lower half-plane. The map rho -> (1-rho)/rho sends the upper half-plane to the lower one. Substituting w_y = (1-rho_y)/rho_y and multiplying by prod rho_y
shows that **F is real stable in rho**. F(*) > 0, so F > 0 on (0,1)^V. Two consequences:

(a) By (F3), d_z g_y = (F F_yz - F_y F_z)/F^2 <= 0 for y != z, and d_y g_y = -g_y^2 <= 0. So every g_y is nonincreasing in every coordinate on (0,1)^V.
(b) s -> F(*+s1) is real-rooted and has no zero in |s| < 1/2, so F(*+s1) = F(*) prod_j (1+s tau_j), tau_j real, |tau_j| <= 2.

Put Q = sum_j tau_j^2 = -(d/ds)^2 log F(*+s1) at s=0. Since sum_eta F is constant, E_{mu_*} Q = I_1 (delta = 1).
Write g_y(0) and g_y(1) for the values of g_y at the corners (0,...,0) and (1,...,1). On {Q <= 1} all |tau_j| <= 1, hence F > 0 at both ends s = +-1/2, and

    sum_y [g_y(0) - g_y(1)] = sum_j [tau_j/(1-tau_j/2) - tau_j/(1+tau_j/2)] = sum_j tau_j^2/(1-tau_j^2/4) <= (4/3) Q.

Let xi be any start, h = xi - * (entries +-1/2). On the segment from * to xi, g_y lies between g_y(1) and g_y(0) by (a), as does g_y(*). Integrating,

    | log(F(xi)/F(*)) - sum_y h_y g_y(*) | <= (1/2) sum_y [g_y(0)-g_y(1)] <= (2/3) Q      on {Q <= 1}.

With l = F(xi)/F(*) and (1-l)^+ <= min(1,|log l|):
TV(mu_xi, mu_*) = E_{mu_*}(1-l)^+ <= P(Q>1) + E|sum h_y g_y(*)| + (2/3) E Q <= (5/3) I_1 + (1/2) sqrt(I_{2h}) <= (5/3) C S + (1/2) sqrt(C S).
Two starts: triangle inequality. This is Theorem 2. QED

## Proof of Corollary 3
S(t*) = 1 for n >= 2. S(t* - s) >= e^{2 lambda s} with Theorem 1(a), and S(t* + s) <= e^{-2 lambda s} with Theorem 2, give the two bounds and |t_mix(eps) - t*| <= c(q,eps)/lambda.
If lambda t_mix(1/4) -> infinity, then lambda t* -> infinity and t_mix(eps)/t* -> 1 for every eps. Conversely, if lambda t_mix(1/4) <= M along a subsequence, Theorem 1(c) gives t_mix(eps) >= log(1/(2 eps))/lambda >= (log(1/(2 eps))/M) t_mix(1/4). For small eps the ratio stays above 2, so there is no cutoff. QED

## Scope
- C is exp(O((1/q) log(1/q))) and is not optimized. Cutoff with densities equal or close to 0 or 1 is not covered.

## What check.py covers
Floating-point checks with matrix exponentials on random systems with 3 to 5 sites: the lower bound for dbar in Theorem 1(a), Lemmas 1 to 3, the change of W under one reveal, and the inequalities of Section 3.
