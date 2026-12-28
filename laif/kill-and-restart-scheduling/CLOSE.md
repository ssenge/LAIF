# Kill-and-restart scheduling: exact randomised ratio, and the deterministic constant is strictly between 5 and 5.24

## Results
| | statement | status |
|---|---|---|
| Theorems E, E', G | The optimal randomised ratio (oblivious adversary) is exactly rho = min_{g>0} (e^g - 1)(2 - e^{-g})/g^2 = 2.72837...; with recall factor gamma: inf_g (e^g - 1)(2 - (1+gamma)e^{-g})/g^2. Before: [2, 3.032]. The 2 is implied by ordinary preemption, which can simulate every kill-and-restart algorithm (short proof: Theorem G, case gamma = 1; original source: reference [3] of README.md, not read in the original) | proved |
| Theorem F | m identical machines, weighted: randomised: exactly rho = 2.72837... for every m <= 52; at most 2.7305 and at least rho for every m. Before: [2, 4.547] | proved |
| Theorem C | Deterministic: the best ratio is strictly larger than 5 (no explicit gap) | proved (one sign by interval arithmetic) |
| Theorem D | Deterministic: 5.239 (S_L with L = 17/10), so the best ratio is strictly below 5.24. Before: 6.196 in the literature, 5.31 in UPPER.md | proved (exact rational certificate) |
| | The exact deterministic constant | open; see the last section |
Scripts in sim/: check_close.py (C), check_close_upper.py + close_cert.json (D), check_random.py (E, E', F), check_rho.py (G). Order of the text: C, D, E, E', F, G, open points.

**Model.** All jobs are present at time 0. The number of jobs and the weights w_j > 0 are known to the algorithm, the lengths p_j > 0 are not; p_j is learned when job j completes. On m machines a job runs on at most one machine at a time.
c-competitive: (expected) ALG <= c OPT on every instance, without additive constant.
**Notation** is local to three parts: C, D, and the randomised part (E, E', F, G). In the randomised part: c(L), c(L,gamma) = ratio of the algorithm R_L; rho, rho(gamma) = best possible ratio; w_j = weight; v(t) = price of machine time (G);
X(t) = total weight of the jobs with ln(p_j/w_j) > t (E, F); H = log-range of the bad instances in E; M = largest length in G; m = number of machines; k = number of useful probes in the time window (proof of G).

---
# Theorem C: the exact deterministic constant is larger than 5

Status words: proved / sketched / conjectured / computed. PROOF5.md and UPPER.md are used.
Model, U, A, O, G, N(u), F(u), levels, useful probes, FAIL / FINISH: as in PROOF5.md, A.2.

**Theorem C (proved below).** There is a constant delta > 0 such that every deterministic kill-and-restart algorithm for 1 || sum C_j has, on some instance with unit
weights, ALG > (5 + delta) OPT. So the best ratio c* is strictly larger than 5; in particular "5 + eps for every eps" is impossible.
(With Theorem D below: 5 < c* <= 5.239.) The proof gives a tiny, non-explicit delta.

## C.0 Why 5 is not the end (explanation, not used in the proof)
Fluid view: U = unfinished mass, theta = processed mass (clock), U' = -q with q in [0,1] = share that finishes. For a first-in first-out rule with non-decreasing levels z(theta)
the difference ALG - c OPT is LINEAR in z: the level threshold passed at time theta contributes int_theta^inf U - U(theta)^2/2 - ((c-1)/2) U(theta + U(theta))^2.
So a random adversary path that depends only on the clock wins at ratio c if   E[2 int_theta^inf U - U(theta)^2 | past] >= (c-1) E[U(theta + U(theta))^2 | past]  for all theta.
Independent coins with rate q give c - 1 = 1/(q(1-q)). The adversary starts with small q and has to end with q near 1, so it must pass q = 1/2, value 4: this is the 5 of Theorem A.
But q may also fluctuate at random with a memory of about one round. To first order the fluctuation must satisfy E[q(end of round) - (mean of q over the round) | past] = 0; the
solutions are the oscillating modes 2^lambda (2 - lambda) = 2 (besides lambda = 0, a constant shift of q), the slowest being lambda = -2.545 +- 10.754 i. The second-order effect of a noise in this mode is a GAIN for the adversary (Fact 2 below).
The proof turns this into a potential with a complex mode variable x, which covers all algorithms, not only first-in first-out ones.

## C.1 The adversary
Constants, chosen in this order: s1, tau, g (C.3, (7)), M (C.3), eps, m (Lemma C2), delta with 0 < delta <= m, then K, zeta, U_1 (C.5, C.2), then n. All are fixed before the algorithm is seen. Put c = 5 + delta.
Mode: besides U the adversary keeps a complex number x with |x| <= (M+1) eps, start x = 0. For U_1 <= U <= n let
   pb_U = 9/10 - zeta sum_{i=U_1+1}^U 1/i,   n = the least integer with pb_n <= 1/6,   s = pb - 1/2,
   a(pb) = 1 + (1 - s^2)/(2 pb),   theta(pb) = 5(1 - pb) + 1/10.
So pb_{U-1} - pb_U = zeta/U and theta_U := theta(pb_U) is non-decreasing in U. Let chi(pb) be a smooth function with values in [0,1], = 1 for |s| <= s1, = 0 for |s| >= 2 s1; y := chi x.
 Potential: phi^{U,x}(N,F) = U^2 Phi_{pb_U,x}(N/U) + K N - theta_U (U-N) F, with (all functions of nu on [0,1] are defined in C.3)
   Phi_{pb,x}(nu) = a nu^2 - nu + Re(y om(nu)) + Re(y^2 al(nu)) + |y|^2 be(nu) + chi eps^2 ga(nu),
 finish probability  p(U,x) = pb + Re y + Re(k1 y^2) + k2 |y|^2.
 At a useful probe with finite length there are four options: FAIL or FINISH, and a sign +-. In all four the mode moves to  x+- = (1 + mu/U) x +- b/sqrt(U), where mu = mu(s) is a complex
 number with negative real part and b = eps b0 (|b0| = 1) if |s| <= s1 and |x| <= M eps, and b = 0 otherwise. For U large the mode stays in |x| <= (M+1) eps.
 Z = A - cO + int_0^inf phi^{U,x}(N(u),F(u)) du.

**Lemma C1.** With p = p(U,x):  sum_{+-} (1/2) [ (1-p) DeltaZ(FAIL,+-) + p DeltaZ(FINISH,+-) ] >= 0  for every useful probe with U_1 < U <= n.

## C.2 Theorem C follows from Lemma C1 (same scheme as PROOF5.md A.3 to A.5)
 Start: N(u) = n for u < 1: Z_0 = n^2 (a(pb_n) - 1) + K n - c n(n+1)/2. At pb = 1/6: a - 1 = (8/9) 3 = 8/3 > 5/2, so Z_0 > 0 for zeta small and n large (x = 0, chi = 0 there).
 End: at U = U_1: pb = 9/10, chi = 0, a = 1 + 0.84/1.8 < 1.467, so for 0 <= N <= U_1:  phi - G(N) <= (a - 1/2) N^2 - N U_1 + K N <= N (K - 0.033 U_1) <= 0 for U_1 large. As in Lemma A3,
  Z > 0 at U = U_1 gives A - cO + int G(N) > 0, and Lemma A2 (all remaining jobs have length = level) gives the win.
 Strategy: if the condition of Lemma A2 holds, stop and win. At a useful finite probe choose FINISH with a sign that leaves Z > 0, if there is one; else FAIL with the sign that gives the larger Z.
  In the second case both FINISH values are <= 0, so Lemma C1 gives max Z(FAIL,+-) >= Z/(1-p) >= (7/6) Z, as p >= 1/7. Infinite probes: as in A.4 (iii). Useless probes: x is not changed, Z does not decrease.
 No infinite FAIL phase: Lemma A4 with 7/6 in place of 1.23: T_k <= const (2cU)^{k/q}, q = floor(U/(2c)); and if A <= cO always, then Z <= int phi <= const(n) max level (for N = 0 one has
  phi = -theta U F <= 0, for 1 <= N <= n phi <= const(n)). So 7/6 <= (2cU)^{1/q}, false for all U >= U_1 if U_1 is large.
 The delta-correction A.5 is unchanged: only finitely many FINISH steps, all inequalities used are strict, Z depends continuously on the levels.   QED

## C.3 The mode functions
Fix s with |s| <= 2 s1, pb = 1/2 + s, a = a(pb), c = 5. Put D(nu) = 1 - pb + pb nu, e = 6 - 2a, T f = (nu - 1) f' - 2 f. For complex kappa let f_kappa be the solution of
   D f' + (kappa - 2 pb) f + e nu = 0,  f(0) = 0,        and     char_s(kappa) = (kappa - 2 pb) f_kappa(1) - 2(a-1).
 At s = 0 (pb = 1/2, a = 2, e = 2), with lambda = 2 kappa: f = A + B nu - A (1+nu)^{2-lambda}, A = 4/((lambda-1)(lambda-2)), B = -4/(lambda-1), and
   char_0 = 4 * 2^{-lambda} [ 2^lambda (2 - lambda) - 2 ] / (lambda - 1).                                                       (6)
 **Fact 1** (interval Newton in sim/check_close.py): 2^lambda (2-lambda) = 2 has a root lambda1 = -2.5453649... + 10.7539751... i. It is simple (the derivative 2^lambda ((2-lambda) ln 2 - 1) vanishes only
   at a real lambda). 2 lambda1 and 2 Re lambda1 are not roots.
 By the implicit function theorem there is for small |s| an analytic mu(s) with mu(0) = lambda1/2 and char_s(mu(s)) = 0; for s1 small Re mu(s) < 0 and char_s(2 mu), char_s(2 Re mu) are not 0. Put
   om = f_mu,                                                       so  D om' + (mu - 2pb) om + e nu = 0,  om(0) = 0,  (mu - 2pb) om(1) = 2(a-1);
   (al, k1):  D al' + (2 mu - 2pb) al + (1/2) T om + k1 e nu = 0,  al(0) = 0,   (2 mu - 2pb) al(1) - om(1) - 2(a-1) k1 = 0;
   (be, k2):  D be' + (2 Re mu - 2pb) be + (1/2) Re T om + k2 e nu = tau nu,  be(0) = 0,   (2 Re mu - 2pb) be(1) - Re om(1) - 2(a-1) k2 = tau.
 The last two systems are linear in (al, k1), (be, k2) and uniquely solvable: inserting al = al_0 + k1 f_{2 mu} leaves one linear equation for k1 with coefficient char_s(2 mu); same for k2 with char_s(2 Re mu).
 Noise term: Nn(nu) = Re(b0^2 al(nu)) + be(nu). The equations at nu = 0 give om'(0) = 0, so T om(0) = 0, so al'(0) = be'(0) = 0.
   ga:  D ga' - 2pb ga + Nn(nu) = g nu,  ga(0) = 0, i.e. ga(nu) = D(nu)^2 int_0^nu (g y - Nn(y)) D(y)^{-3} dy.   Then ga'(0) = 0.
 **Fact 2** (same script, interval arithmetic). Let G0 = Nn(1) - 2pb ga(1) for s = 0, tau = 0, g = 0, i.e. G0 = Nn(1) + 8 int_0^1 Nn(y) (1+y)^{-3} dy. For a suitable direction b0, |b0| = 1:  G0 in [0.01274119, 0.01274120], so G0 > 0.
 (G0 = |g1| + g2 with g1 = al(1) + 8 int al/(1+y)^3, g2 = the same for be; all integrals are in closed form.)
 By continuity in (s, tau, g) there are s1 > 0, tau > 0, g > 0 such that  Nn(1) - 2pb ga(1) >= g  for all |s| <= 2 s1.                                          (7)
 Choose M with  tau M^2 >= |Nn(nu)|/nu  for 0 < nu <= 1, |s| <= 2 s1 (possible: Nn(0) = 0 and Nn is smooth, so the right side is bounded). For |s| > 2 s1 the values of mu are irrelevant (y = 0); keep them
 constant there, so that Re mu < 0 everywhere. We also take 2 s1 < 1/4.

## C.4 The fluid inequalities
For a function f of (x, nu) let L f = Re-linear flow part plus noise: L Re(y om) = Re(mu y om), L Re(y^2 al) = Re(2 mu y^2 al) + Re(b^2 al), L |y|^2 be = 2 Re mu |y|^2 be + |b|^2 be, L ga = 0
 (b = 0 when the noise is off; b is only on where chi = 1). Define for 0 <= nu <= 1, Phi = Phi_{pb,x}, Phi' = d Phi/d nu, p = p(U,x)
   R = (1-p)(1 - c nu + Phi') + p (nu Phi' - 2 Phi) + L Phi,
   W = p (nu Phi' - 2 Phi) + L Phi,
   H = 1 + p [ (nu - 1) Phi' - 2 Phi - theta (1 - nu) ] + L Phi.
**Lemma C2.** For eps small there is m > 0 such that for every delta in [0, m]: R >= m nu, W >= m nu, H >= m for all nu in [0,1], pb in [1/7, 9/10], |x| <= (M+1) eps.
Proof. *Base part* (y = 0, eps = 0, c = 5), Phi_0 = a nu^2 - nu: R_0 = nu [(1-p)(2a-5) + p] = nu s^2 (3 + pb)/pb >= 3 s^2 nu;  W_0 = pb nu;  H_0 is linear in nu,
   H_0(1) = 1 - 2 pb (a-1) = s^2,  H_0(0) = 1 + pb (1 - theta) = 1 - 4.1 pb + 5 pb^2 >= 0.159.
 *Perturbation, c = 5.* Write p = pb + pi and Phi = Phi_0 + Phi_1 + Phi_2 (Phi_1 = Re(y om), Phi_2 = the rest). As R is affine in p and in Phi,
   R = R_0 + pi e nu + [D Phi_1' - 2pb Phi_1 + L Phi_1] + [D Phi_2' - 2pb Phi_2 + L Phi_2] + pi T(Phi_1 + Phi_2),
   H(1) = s^2 - 2(a-1) pi + [-2pb Phi_1 + L Phi_1](1) + [-2pb Phi_2 + L Phi_2](1) + pi T(Phi_1 + Phi_2)(1).
 First order in y: Re( y [D om' + (mu - 2pb) om + e nu] ) = 0 and Re( y [(mu - 2pb) om(1) - 2(a-1)] ) = 0. Second order: with Re y Re(y w) = (1/2) Re(y^2 w) + (1/2) |y|^2 Re w (w = T om) the terms with y^2 vanish and
 the terms with |y|^2 give tau |y|^2 nu in R and tau |y|^2 in H(1), by the definitions of (al,k1), (be,k2). The terms with eps^2 are chi eps^2 (g nu - Nn) + [noise on] eps^2 Nn in R, and
 chi eps^2 (-2pb ga(1)) + [noise on] eps^2 Nn(1) >= chi eps^2 (g - Nn(1)) + [noise on] eps^2 Nn(1) in H(1), by (7). All other terms are of order >= 3 in (y, eps). R and all its parts vanish at nu = 0, because
 Phi(0) = 0, Phi'(0) = -1. So the higher-order part of R is <= C eps^3 nu in absolute value, that of H(1) <= C eps^3, with C independent of eps.
  (i) |s| <= s1, |x| <= M eps (noise on, chi = 1): R >= (g eps^2 - C eps^3) nu, H(1) >= g eps^2 - C eps^3.
  (ii) |s| <= s1, |x| > M eps (noise off): R >= (tau M^2 eps^2 + g eps^2 - |Nn|/nu eps^2 - C eps^3) nu >= (g eps^2 - C eps^3) nu by the choice of M; H(1) likewise.
  (iii) s1 < |s| <= 2 s1 (noise off): R >= (3 s1^2 - C eps^2) nu, H(1) >= s1^2 - C eps^2.
  (iv) |s| > 2 s1: y = 0, only the base part: R >= 12 s1^2 nu, H(1) >= 4 s1^2.
 For eps small all four are >= 2m > 0. W = W_0 + O(eps) nu >= nu/8 (W vanishes at nu = 0 as well). H for nu < 1: H - H_0 =: E has |E'| <= C eps, so
   H(nu) >= H_0(0)(1-nu) + H_0(1) nu + E(1) - C eps (1-nu) >= (1-nu)(0.159 - 2C eps) + nu (H_0(1) + E(1)) >= min(0.1, 2m)     (|E(1)| <= C eps, H_0(1) + E(1) = H(1)).
 Changing c = 5 to 5 + delta changes only R, by -(1-p) delta nu >= -m nu, as delta <= m.   QED

## C.5 Proof of Lemma C1
Fix a useful probe (j; y0 -> z), state (U, x), and write N, F for the counts at u before the probe, nu = N/U. The left side of Lemma C1 is int h(u) du with
   u < y0 (1 <= N <= U):        h = U + (1-p) av[ phi^{U,x+-}(N,F) - phi^{U,x}(N,F) ] + p av[ phi^{U-1,x+-}(N-1,F+1) - phi^{U,x}(N,F) ],
   y0 <= u < z (0 <= N <= U-1): h = (1-p) ( U - c(N+F+1) + av[ phi^{U,x+-}(N+1,F) - phi^{U,x}(N,F) ] ) + p av[ phi^{U-1,x+-}(N,F) - phi^{U,x}(N,F) ],
   u >= z (0 <= N <= U-1):      h = (1-p) av[ phi^{U,x+-}(N,F) - phi^{U,x}(N,F) ] + p av[ phi^{U-1,x+-}(N,F) - phi^{U,x}(N,F) ],
 av = mean over the two signs. Write Phi(nu) = nu Psi(nu), Psi smooth in (pb, x, nu), so U^2 Phi(N/U) = N U Psi(N/U). C denotes constants that do not depend on K, zeta, U_1.
 (a) Mode change. x+- - x = mu x/U +- b/sqrt(U), Phi is a polynomial of degree 2 in x, xbar: av[Phi_{x+-} - Phi_x] = (1/U) L Phi + O(nu/U^2), i.e. N U av[Psi_{x+-} - Psi_x] = U (L Phi)(nu) + O(N/U).
 (b) U -> U-1 at fixed N <= U-1: N (U-1) Psi_{U-1}(N/(U-1)) - N U Psi_U(N/U) = N [ nu Psi' - Psi ] + N O(zeta + 1/U) = U (nu Phi' - 2 Phi)(nu) + N O(zeta + 1/U), because pb changes by zeta/U.
 (c) N -> N+1: U^2 [Phi(nu + 1/U) - Phi(nu)] = U Phi'(nu) + O(1).
 (d) (N,U) -> (N-1,U-1): (U-1)^2 Phi_{U-1}((N-1)/(U-1)) - U^2 Phi_U(N/U) = U [ (nu-1) Phi' - 2 Phi ] + U O(zeta) + O(1).
 (e) F-terms. FINISH with N fixed: theta_U (U-N) F - theta_{U-1} (U-1-N) F >= theta_{U-1} F >= 0, as theta_U >= theta_{U-1}. FAIL with N -> N+1: + theta_U F. FINISH with (N-1, F+1, U-1):
   - theta_{U-1} (U-N)(F+1) + theta_U (U-N) F >= - theta_U (U-N).
 *u >= z.* h >= U W(nu) - C N (zeta + 1/U) >= N (m - C zeta - C/U) >= 0.
 *y0 <= u < z.* h >= U R(nu) - C N (zeta + 1/U) + (1-p)(K - C) + F [ (1-p)(theta_U - c) + p theta_{U-1} ]. The first two terms are >= 0 as before, the third for K >= C, and the bracket is
   >= theta_U - c(1-p) - C zeta = 1/10 - 5(pb - p) - delta(1-p) - C zeta >= 1/20 - ... > 0, as |p - pb| <= C eps.
 *u < y0.* h >= U H(nu) - C zeta U - C - K >= U (m - C zeta) - C - K >= 0 for zeta <= m/(2C) and U >= U_1 large.
 (In the mode change of the FAIL step in the second range N+1 replaces N, which costs O(1) and is part of C.)   QED

## C.6 Checks
- sim/check_close.py, part 1: Facts 1 and 2 in interval arithmetic (40 digits, asserts). Part 2 (floating point, no proof): with eps = 1e-6, tau = 0.001, M = 40, |s| <= 0.03 all margins of Lemma C2 are positive,
  the smallest is 0.0055 eps^2, as predicted.
- The number G0 was found a second way, from the stochastic condition in C.0 (second-order expansion, covariance of the mode): both give 0.0127412.

---
# Better upper bound: S_L is 5.239-competitive with L = 17/10

**Theorem D (proved below, polynomial inequalities checked in exact rational arithmetic).** Algorithm S_L of UPPER.md with L = 17/10 is 5.239-competitive for 1 || sum w_j C_j, all weights, every number of jobs.
It uses B.1, B.2 (Lemma B1, re-derived here by hand, no error found) and equation (5) of UPPER.md; new is a better potential (a term int N(u)^2 du and a kernel that depends on D).

## D.1 Potential
Notation of UPPER.md B.3: scale e^s, U(t) = mass in the queue at scale e^t, l = level exponent of the front, D = s - l in (0, L], h(r) = U(s-r)/U >= 1 non-decreasing on (0,D), int_0^D h = L, nu = U/U(l) in (0,1],
C = L(c-1)/2, and  L (A_v - c OPT_v) = int U^2 e^s ds - 2C int U e^l (-dU).  Let N(u) = mass in the queue with level > u (N = U for u < e^l), k(r,D) and pi(D) polynomials, k(0,D) = 0, beta < 0. Put
   Pi = e^s [ U^2 (pi(D) - 1) - U int_0^D k(r,D) U(s-r) dr ] + beta int_0^inf N(u)^2 du.
As int N^2 du <= U^2 e^s, Pi -> 0 at both ends (as in B.3). So A_v <= c OPT_v follows if (T) d Pi/ds + U^2 e^s <= 0 while s grows and (F) d Pi/d(-U) - 2C U e^l <= 0 while U falls.
 *N^2-term.* (T): in ds the mass U ds/L moves from level e^l to e^s, so N grows by U ds/L on (e^l, e^s); with N(e^{s-r}) = (1/L) int_0^r U(s-t) dt this gives d/ds int N^2 = (2U/L) int_{e^l}^{e^s} N du = (2/L^2) e^s U^2 int_0^D h(t)(e^{-t} - e^{-D}) dt.
   (F): d/d(-U) int N^2 = -2 U e^l.
 *Other terms*, with dl/ds = nu, dD/ds = 1 - nu, dD/d(-U) = -L nu/U (B.3) and k_r, k_D = partial derivatives. After division by e^s U^2 resp. e^s U:
   (T')  pi + (1-nu) pi' + k(D,D) - k(0,D) <= int_0^D [ k + k_r + (1-nu) k_D - (2 beta/L^2)(e^{-r} - e^{-D}) ] h dr,
   (F')  2 - 2(C+beta) e^{-D} - 2 pi - L nu pi' + L k(D,D) + int_0^D [ k + L nu k_D ] h dr <= 0.
**Lemma D2.** (T') and (F') hold for all admissible (D, h, nu) if for 0 <= r, x <= D <= L (x < D) and for nu in {0, D/L} in (M1), (M2), (F'')
 (M1) k_r + L nu k_Dr <= 0,      (M2) k_r + k_rr + (1-nu) k_Dr + (2 beta/L^2) e^{-r} <= 0,
 (F'') 2 pi + L nu pi' + 2(C+beta) e^{-D} - 2 - L k(D,D) - (L/D) int_0^D (k + L nu k_D) dr >= 0,
 (T'') (L-x)[ k(0,D) - k(D,D) + V(x) + (L-x) (V(D)-V(x))/(D-x) - pi ] + (L-D)[ J(x) + (L-x)(J(D)-J(x))/(D-x) - pi' ] >= 0,
  where V(x) = int_0^x [ k + k_r - (2 beta/L^2)(e^{-r} - e^{-D}) ] dr and J(x) = int_0^x k_D dr.
Proof. h <= 1/nu gives L <= D/nu, so 0 < nu <= D/L; (M1), (M2), (F'') are affine in nu, so they hold for all nu in [0, D/L]. (F'): by (M1) k + L nu k_D is non-increasing in r and h is non-decreasing, so by Chebyshev
 int (k + L nu k_D) h <= (L/D) int (k + L nu k_D), and (F'') gives (F'). (T'): by (M2) the bracket B(r) in (T') is non-increasing in r. Let D < L, H = 1/nu >= L/D > 1, x = (HD - L)/(H - 1) in [0,D), h_x = 1 on (0,x), = H on (x,D).
 Then int h_x = L = int h, h >= h_x on (0,x), h <= h_x on (x,D), so int B (h - h_x) >= B(x) int (h - h_x) = 0. With H = (L-x)/(D-x) and 1 - nu = (L-D)/(L-x) the inequality for h_x, times L - x, is (T'').
 For D = L: h = 1, nu = 1 outside isolated moments, and (T') is (T'') divided by L - x.   QED

## D.2 Certificate (sim/close_cert.json, sim/check_close_upper.py)
L = 17/10, c = 5239/1000, C = L(c-1)/2 = 3.60315, beta = -0.8831,
   k(r,D) = r (-2.0491 + 1.3910 D - 0.3410 D^2) + r^2 (0.4853 - 0.0924 D) - 0.1271 r^3,
   pi(D) = 3.3298 - 13.2853 D + 16.5685 D^2 - 10.1035 D^3 + 3.1663 D^4 - 0.4193 D^5.
In (F'') and (M2) e^{-D}, e^{-r} are replaced by the Taylor polynomial of degree 11 (lower bound; the coefficients 2(C+beta) and -2 beta/L^2 are positive), in V: e^{-r} by degree 11 (lower bound), e^{-D} by degree 12 (upper bound), again with
a positive factor and h >= 0. With r, x = tD all conditions are polynomials in (D,t) with rational coefficients on [0,L] x [0,1]; all Bernstein coefficients on a finite subdivision are >= 0. So A_v <= 5.239 OPT_v and, by Lemma B1, ALG <= 5.239 OPT.   QED
Remarks. - c enters only (F''). With the same L, k, pi, beta the exact check fails at 5.238.
 - Computed, not proved: with higher degrees the same linear program stops near 5.22. Periodic bursts against S_L with L = 17/10 give about 5.169 (fluid limit); the largest ratio found in actual runs is 5.08 (n = 20000).

---
# Randomised algorithm: ratio 2.7284 against an oblivious adversary (before: 3.032)

**Theorem E (proved below).** For L > 0 let c(L) = 4 (e^{L/2} - 1)(2 - e^{-L/2}) / L^2. Algorithm R_L is c(L)-competitive in expectation for 1 || sum w_j C_j against an oblivious adversary (lengths fixed before
the random choice), and c(L) is the exact ratio of R_L. For L = 2.63: c(L) = 2.72838 (interval arithmetic: < 2.7284).
**Algorithm R_L (independent phases).** Draw theta_j in [0, L) uniformly and independently for each job. Job j has a planned probe at every position s in theta_j + L Z, of length w_j e^s. Carry out the planned probes of
all jobs in increasing order of the position s and skip the probes of completed jobs. (Randomised b-scaling, b = e^L, uses ONE common random phase and a random order of the jobs; its exact ratio is (2b + sqrt b - 1)/(sqrt b ln b), at best 3.032.)
As for b-scaling, infinitely many short probes near time 0 are allowed; the total time of all probes before a position s is at most sum_j w_j e^s/(1 - e^{-L}).

Proof. Put r_j = p_j/w_j, l_j = ln r_j. Job j completes in its first planned probe with position >= l_j; this position S_j is uniform in [l_j, l_j + L). The own processing time of j up to its completion is p_j + sum_{i>=1} w_j e^{S_j - iL},
 with expectation p_j + w_j r_j ((e^L - 1)/L)/(e^L - 1) = p_j (1 + 1/L).
 *Two jobs.* Let k != j, D_jk = time spent on k at positions < S_j. So C_j = own time + sum_{k != j} D_jk. Job k has a carried-out probe in [s, s + ds) with probability ds/L for s < l_k (failing, length w_k e^s) and for
 l_k <= s < l_k + L (the completing probe, length w_k r_k), none later. As theta_j, theta_k are independent,
   E D_jk = int P(S_j > s) (w_k/L) g_k(s) ds,   g_k(s) = e^s (s < l_k), r_k (l_k <= s < l_k + L), 0 (s >= l_k + L).
 Let U(s) = sum_j w_j P(S_j > s) and T(s) = sum_k (w_k/L) g_k(s). Adding and subtracting the terms j = k:
   E ALG = int U(s) T(s) ds + sum_j [ w_j p_j (1 + 1/L) - w_j^2 I_j ],   I_j = int P(S_j > s) g_j(s) ds / L = r_j [ 1/L + (1/L) int_0^L (1 - x/L) dx ] = r_j (1/L + 1/2),
 so E ALG = int U T ds + (1/2) sum_j w_j p_j.
 *The integral.* Let X(t) = total weight of the jobs with l_j > t and Q(t) = X(t) e^{t/2}. Then
   U(s) = (1/L) int_0^L X(s - x) dx,      T(s) = (1/L) [ e^{s-L} X(s-L) + int_{s-L}^s X(t) e^t dt ]
 (first: P(S_j > s) = share of x in [0,L] with l_j > s - x; second: for one job the bracket is e^s if l_k > s, r_k if s - L < l_k <= s, 0 if l_k <= s - L). Therefore
   e^{s/2} U(s) = (1/L) int_0^L e^{x/2} Q(s-x) dx,     e^{-s/2} T(s) = (1/L) [ e^{-L/2} Q(s-L) + int_0^L e^{-x/2} Q(s-x) dx ].
 Both are convolutions of Q with a non-negative measure, of total mass a_1 = (2/L)(e^{L/2} - 1) and a_2 = (1/L)[e^{-L/2} + 2(1 - e^{-L/2})] = (1/L)(2 - e^{-L/2}). By Cauchy-Schwarz and Young's inequality (L^2 norm)
   int U T ds <= a_1 a_2 int Q^2 dt = a_1 a_2 int X(t)^2 e^t dt = a_1 a_2 sum_{j,k} w_j w_k min(r_j, r_k).
 As OPT = (1/2) sum_{j,k} w_j w_k min(r_j, r_k) + (1/2) sum_j w_j p_j and c(L) = 2 a_1 a_2 >= 1 (see below), E ALG <= c(L) OPT.
 [With z = L/2: c(L) = (e^z - 1)(2 - e^{-z})/z^2, 2 - e^{-z} >= 1 and (e^z - 1)/z^2 >= 1/z + 1/2 + z/6 >= 1/2 + 2/sqrt 6 > 1.]
 *Exactness.* Take X(t) = e^{-t/2} for 0 <= t < H, X(t) = 1 for t < 0, 0 for t >= H, and approximate it by n -> infinity jobs with weights -> 0 (then sum w_j p_j / OPT -> 0). Q = 1 on [0, H), so int Q^2 = H + O(1) and, as e^{s/2}U = a_1 and
 e^{-s/2} T = a_2 for L <= s < H, int U T >= a_1 a_2 (H - L). For H -> infinity the ratio tends to c(L).   QED
Remarks. - Why it is better: with a common phase all jobs of a round are probed with the same length, so a job waits for as many longer as shorter probes; independent phases put the shorter ones first.
 - Checked: sim/check_random.py (Monte Carlo of the algorithm against the expectation formula, 4 random instances, within 5 standard errors; truncated power laws approach c(L): 2.39, 2.57, 2.65, 2.69 for log-range 4, 10, 20, 40).

**Theorem E' (recall factor, proved).** Model of arXiv 2612.06462v1 (an interrupted job with progress Y keeps gamma Y, 0 <= gamma <= 1). R_L with the same planned probe levels is c(L,gamma)-competitive for 1 || sum w_j C_j,
   c(L,gamma) = 4 (e^{L/2} - 1)(2 - (1+gamma) e^{-L/2}) / L^2.
 Best over L: gamma = 0 / 0.2 / 0.4 / 0.6 / 0.8: 2.728 / 2.639 / 2.540 / 2.425 / 2.281, against 3.031 / 2.897 / 2.750 / 2.583 / 2.378 for randomised b-scaling (exact ratio (sqrt b (1-gamma) + 2b - 1 - gamma)/(sqrt b ln b), Thm 13 there); both tend to 2 for gamma = 1.
Proof. A failing probe at position s now costs w_k (e^s - gamma e^{s-L}), the completing one w_k (r_k - gamma e^{s-L}). So T(s) = (1/L)[ (1-gamma) e^{s-L} X(s-L) + int_{s-L}^s X e^t dt ], and a_2 becomes (1/L)[(1-gamma) e^{-L/2} + 2(1 - e^{-L/2})]
 = (1/L)(2 - (1+gamma) e^{-L/2}). The expected own time is p_j (1 + (1-gamma)/L), and I_j = r_j [ (1 - gamma e^{-L})/L + 1/2 - gamma J ], J = (1/L) int_0^L (1 - x/L) e^{x-L} dx = (1 - e^{-L}(1+L))/L^2. So
   E ALG = int U T ds + sum_j w_j p_j [ 1/2 - gamma ( (1-e^{-L})/L - J ) ] <= int U T ds + (1/2) sum_j w_j p_j,
 because L (1 - e^{-L}) - 1 + e^{-L}(1+L) = L - 1 + e^{-L} >= 0. The rest is as above.   (c >= 1: (e^z - 1)/z^2 >= 1/z + 1/2 + z/6 and 2 - (1+gamma)e^{-z} >= 2(1 - e^{-z}); with z = L/2 the product is
 >= 2 (e^z - 1)(1 - e^{-z})/z^2 = 2 (2 sinh(z/2)/z)^2 >= 2.)   QED

**Theorem F (identical parallel machines, proved).** Assign each job independently and uniformly to one of m machines and run R_L on each machine. For P || sum w_j C_j (also against the preemptive optimum), every m and all weights, the expected ratio is at
 most max( c(L), c(L)/2 + 1 + 1/L ), i.e. 2.7305 for L = 2.74. (Before: 4.547, Theorem 16 of arXiv 2612.06462v1, which loses the factor 3/2 of random assignment on top of the single-machine ratio. That loss is not needed.)
 For every m <= 52 the ratio is exactly rho = 2.72837..., reached with the best L of Theorem E (L = 2 g, g between 1.3125 and 1.313).
 With recall factor gamma: max( c(L,gamma), c(L,gamma)/2 + 1 + (1-gamma)/L ).
Proof. Machine choices are independent of the phases, so two different jobs share a machine with probability 1/m, and with W = sum w_j p_j and
 B = (1/2) sum_{j,k} w_j w_k min(r_j, r_k) = (1/2) int X^2 e^t dt the computation of Theorem E gives sum_{j != k} w_j E D_jk = int U T ds - (1/L + 1/2) W <= c B - (1/L + 1/2) W, hence
   E ALG = (1 + 1/L) W + (1/m) sum_{j != k} w_j E D_jk <= (1 + 1/L) W + (c/m) B - (1/m)(1/L + 1/2) W.                                                        (F1)
 Lower bound: OPT >= B/m + W/2, also for preemptive schedules. Let M_j be the mean time at which job j is processed. As j runs on one machine at a time, C_j >= M_j + p_j/2. For u > 0 let P(u) = total length of the jobs with
 r_j <= u; by time t at most m t of it is done, so the sum of p_j M_j over these jobs is at least P(u)^2/(2m). With 1/r_j = int_{r_j}^inf du/u^2,
   sum_j w_j M_j = int (du/u^2) sum_{r_j <= u} p_j M_j >= (1/(2m)) int P(u)^2 du/u^2 = (1/(2m)) sum_{j,k} p_j p_k/max(r_j, r_k) = B/m,      as p_j p_k/max(r_j,r_k) = w_j w_k min(r_j,r_k).
 Also OPT >= W. So (F1) gives E ALG <= c OPT + [ 1 + 1/L - c/2 - (1/L + 1/2)/m ] W.                                                                              (F2)
 Dropping the last term, E ALG <= max(c, c/2 + 1 + 1/L) OPT for every m.
 For the best L of Theorem E, 0.3808 < 1/L < 0.3810 and c = rho = 2.72837..., so 1 + 1/L - c/2 < 0.01682 and (1/L + 1/2)/52 > 0.01693. The bracket in (F2) is negative for every m <= 52, so E ALG <= rho OPT there, and Theorem G has the
 matching lower bound for every m. (With this argument the bracket is positive from m = 53 on.)   QED
 Numbers (interval arithmetic): L = 2.74: c = 2.73046..., c/2 + 1 + 1/L = 2.73019... . Monte Carlo of m = 2, 3 and gamma = 0, 0.5, 1 against the exact expectation: agreement within 5 standard errors.

---
# The randomised problem is solved exactly: optimal ratio rho = 2.72837...

For 0 <= gamma <= 1 let   rho(gamma) = inf_{g > 0} (e^g - 1)(2 - (1+gamma) e^{-g}) / g^2.   rho(0) = 2.72837..., attained near g = 1.3125; rho(1) = 2. With g = L/2 this is inf_L c(L,gamma), so R_L reaches it (Theorems E, E'; for gamma = 1 in the limit L -> 0).

**Theorem G (proved below).** No randomised kill-and-restart algorithm for 1 || sum C_j has an expected competitive ratio below rho(0) against an oblivious adversary, even if all p_j >= 1 is known. With recall factor gamma: none below rho(gamma).
So the optimal randomised ratio is exactly rho(gamma), for 1 || sum C_j and for 1 || sum w_j C_j. For gamma = 1, ordinary preemption, this is the classical value 2. The same lower bound rho(gamma) holds on m identical machines for every fixed m
 (so there the best ratio for gamma = 0 is rho for m <= 52 and lies in [2.7283, 2.7305] for larger m, Theorem F).

**Reach of Theorem G.** The lower bound is purely asymptotic. Inequality (8) loses the constant 6 against (1/2) ln M: with it a lower bound of 2.7 (gamma = 0) needs ln M of about 1250, and n far above M. Part of this is not due to the proof:
on this family of random instances the best possible ratio itself grows slowly with M; for n -> infinity it is about 2.34 at ln M = 8 and 2.53 at ln M = 14 (computed with a linear program over all fluid policies, not proved).

Proof for gamma < 1 (gamma = 1: see the end). *Random instance.* n unit-weight jobs, lengths independent with P(p > x) = x^{-1/2} for 1 <= x < M and P(p = M) = M^{-1/2}. If a randomised algorithm is c'-competitive, then averaging over the instance some deterministic
 algorithm has E ALG <= c' E OPT. So fix a deterministic (adaptive) algorithm. Write rho for rho(gamma). We show for fixed M
     liminf_{n -> inf} E ALG/n^2 >= rho ( (1/2) ln M - 6 ),        while   E OPT / n^2 -> (1/2)(1 + ln M)                                               (8)
 (OPT = sum p_j + sum_{j<k} min(p_j,p_k), E p <= 2 sqrt M, E min(p,p') = 1 + int_1^M dx/x). M -> infinity gives c' >= rho.
 *One job.* Fix j and condition on the lengths p_{-j} of the other jobs. As long as j is unfinished, the algorithm only learns that its probes of j fail, so the start times and the planned lengths of all probes of j are then a fixed sequence
 (the "failing path"). Only useful probes matter (planned length z above all earlier ones, z <= M w.l.o.g.; start level 1). Each of them takes at least z - gamma (level before) > 1 - gamma time units if it fails, so there are finitely many in bounded time;
 let a_1 < a_2 < ... be their start times, z_i the lengths, q_i = sqrt(z_i), q_0 = 1. With probability 1/q_{i-1} job j is still
 unfinished at a_i, and the expected time (0 if j has finished before) spent by probe i is
     at least E[(min(p_j,z_i) - gamma z_{i-1}) 1(p_j > z_{i-1})] = (1-gamma) z_{i-1}/q_{i-1} + int_{z_{i-1}}^{z_i} x^{-1/2} dx = 2 q_i - (1+gamma) q_{i-1}      (9)
 (the interval that reaches the new maximum z_i starts with at most gamma z_{i-1} units of kept progress; equality for gamma = 0).
 For a_i <= t < a_{i+1} job j is unfinished at time t with probability >= P(p_j > z_i) = 1/q_i if z_i < M (for z_i = M we use >= 0).
 *Price.* Let v(t) = rho n^2/t for n <= t <= n sqrt M and v = 0 otherwise. The machine works on one job at a time, so with T_j(t) = time spent on j up to t:  sum_j int v dT_j <= int v dt = (rho/2) n^2 ln M. Hence
     E ALG >= sum_j E[ C_j + int v dT_j ] - (rho/2) n^2 ln M.                                                                                             (10)
 *Lower bound for one job.* Put s_i = a_i + M and use the window n + M <= s <= n sqrt M =: S, Lambda = ln(S/(n+M)). Renumber: let q_0 be the root of the level of the failing path at time n (all useful probes with a_i < n are counted
 in it), s_0 = n + M, and let 1, ..., k be the useful probes with s_0 <= s_i <= S; s_{k+1} = S; g_i = ln(s_{i+1}/s_i), sum_{i=0}^k g_i = Lambda, u_i = n q_i/s_i. First let q_k < sqrt M. Then
   E[C_j | p_{-j}] >= sum_{i=0}^k (s_{i+1} - s_i)/q_i = n sum_i (e^{g_i} - 1)/u_i,
 and probe i >= 1 runs inside [a_i, s_i], a subset of [n, S], where v >= rho n^2/s_i, so by (9)
   E[int v dT_j | p_{-j}] >= sum_{i=1}^k (rho n^2/s_i)(2 q_i - (1+gamma) q_{i-1}) = rho n [ sum_{i=1}^k 2 u_i - (1+gamma) sum_{i=0}^{k-1} u_i e^{-g_i} ] >= rho n [ sum_{i=0}^k u_i (2 - (1+gamma) e^{-g_i}) - 2 u_0 ].
 For each i:  (e^g - 1)/u + rho u (2 - (1+gamma) e^{-g}) >= 2 sqrt( rho (e^g - 1)(2 - (1+gamma) e^{-g}) ) >= 2 rho g, by the definition of rho(gamma). So
   E[C_j + int v dT_j | p_{-j}] >= 2 rho n (Lambda - u_0 - lambda_j),                                                                                        (11)
 with lambda_j = 0. If q_i = sqrt M occurs for some probe with a_i + M <= S (the last useful one; start a_f, s_f = a_f + M), drop all terms from that index on: the same computation gives (11) with lambda_j = ln(S/s_f). [If s_f < s_0, (11) is trivial, since then
 lambda_j > Lambda.]
 *The two corrections are O(n) in total.* By (9) the expected time spent on j by the first b useful probes of the failing path is sum_{i <= b} (2 q_i - (1+gamma) q_{i-1}) >= 2 q_b - 2 (counted from the start of the run, q_0 = 1).
  (a) Probes started before n are over at time n + M. So for the level at time n: q <= 1 + E[T_j(n+M) | p_{-j}], u_0 <= q, and sum_j E u_0 <= n + (n + M) = 2n + M.
  (b) Let F_j(s) = 1 if s_f <= s. If F_j(s) = 1, then E[T_j(s) | p_{-j}] >= 2 sqrt M - 2 >= sqrt M (M >= 4). So sqrt M * sum_j E F_j(s) <= s, and sum_j E lambda_j = sum_j E int_0^S F_j(s) ds/s <= int_0^S ds/sqrt M = n.
 *Sum.* (10), (11), (a), (b) give  E ALG >= 2 rho n (n Lambda - 3n - M) - (rho/2) n^2 ln M, with Lambda = (1/2) ln M - ln(1 + M/n). Divide by n^2 and let n -> infinity: liminf >= rho ln M - 6 rho - (rho/2) ln M. This is (8).   QED
 *m machines.* z_i is now the length reached on the failing path: a completion on another machine may cut a probe short, but for given p_{-j} at a fixed time. Replace the time unit n by N = n/m: v(t) = rho N^2/t on [N, N sqrt M], S = N sqrt M, u_i = N q_i/s_i. Then sum_j int v dT_j <= m int v dt = (rho/2) m N^2 ln M; (a) becomes sum_j E u_0 <= n + m (N + M) = 2n + mM; (b): sqrt M sum_j E F_j(s) <= m s, so
  sum_j E lambda_j <= m S/sqrt M = n; the sum is E ALG >= 2 rho N (n Lambda - 3n - mM) - (rho/2) m N^2 ln M = (n^2/m) rho ((1/2) ln M - 6 - o(1)). Shortest-first list scheduling gives E OPT <= (1/m) sum_{j<k} E min(p_j,p_k) + n E p. The ratio tends to rho again.
 *Case gamma = 1* (ordinary preemption, rho(1) = 2; the discrete list of probes above is not available, as infinitely many tiny ones fit into bounded time). On m >= 1 machines let p_j = 1 + h Y_j with a constant h > 0 and Y_j independent, P(Y_j > x) = e^{-x}.
 Given the past, an unfinished job completes at rate at most 1/h per unit of its processing (rate 0 during its first unit; afterwards the law of Y_j has no memory). So at every time the total completion rate is at most m/h, and the expected time from
 one completion to the next is at least h/m. With i unfinished jobs the cost grows at rate i, so E ALG >= (h/m) sum_{i=1}^n i = h n(n+1)/(2m), while shortest-first list scheduling gives E OPT <= (1/m) (n(n-1)/2)(1 + h/2) + n(1 + h).
 For n -> infinity the ratio of the two bounds tends to h/(1 + h/2), and for h -> infinity to 2. By Yao's argument no randomised algorithm has a ratio below 2.
 An algorithm with recall factor gamma < 1 can be simulated with gamma = 1 (jobs only finish earlier; then wait), so 2 is a lower bound for every gamma. This is the earlier bound named in the table.   QED

Why it works: for lengths with P(p > x) = x^{-1/2} the problem separates into single jobs with a price 1/t for machine time, and the price only sees the product (delay) x (machine time), which is scale-free. The extremal instance for the upper bound (power law with exponent 1/2) is the
 extremal prior for the lower bound.
Checks: sim/check_rho.py: rho(0) in [2.72837, 2.72838] (interval subdivision); on the power-law prior the staggered fluid schedule with K = 5 / 20 / 80 classes costs 2.74383 / 2.72935 / 2.72844 per unit of log-scale, K = 1 gives 3.0311
 (randomised b-scaling), and a random search over periodic schedules (up to 6 classes, 12 steps) finds nothing below 2.739.
Remark (deterministic algorithms with recall). rho(gamma) is also a lower bound for deterministic algorithms. For gamma between about 0.54 and 1 it is larger than 3 - gamma, the bound of arXiv 2612.06462v1, Theorem 1 with k = 1: 2.425 against 2.4 at gamma = 0.6, 2.281 against 2.2 at 0.8,
 2.184 against 2.1 at 0.9 (values computed). For gamma <= 2/5 Theorem A' in PROOF5.md is stronger than both.

---
# Open: the exact deterministic constant
- What is known now: 5 < c* <= 5.239. *Conjectured:* c* is the value of the fluid first-in first-out game of C.0; the lower bound carries over to all algorithms as in Lemma C2 (conditions W and H), the upper bound by Lemma B1.
- Obstacle: in that game the adversary's state is a whole function Phi on [0,1] (its promised future value for every share nu of jobs above a threshold), moved by a transport equation, and it may split Phi at random into Phi + psi, Phi - psi. Near finish rate 1/2 the only
  restriction on psi are the oscillating modes of 2^lambda (2 - lambda) = 2. For the first six of them (all with Re lambda > -6, 0.05 < Im lambda < 60) the second-order gain was computed: 0.01274, 0.00285, 0.00118, 0.00063, 0.00038, 0.00026, all positive (floating point, except the first, which is Fact 2;
  no proof for all modes; not used in Theorem C). This suggests that the optimum is not reached near finish rate 1/2 but at large amplitudes (finish rate 0 or 1), a convex problem over functions with no visible closed form.
- Size of the gain, rough heuristic only: 5 + 2 G0 eps^2 = 5.034 if the stationary variance of the finish rate is set to its maximum 1/4 (eps^2 = 1.32). This uses a second-order expansion where the amplitude is not small, so it is neither a bound nor evidence for the value of c*.
- Upper side (computed, floating point): the loss of S_L to periodic bursts is at least about 5.168 for every tried L, with the best values near L = 1.7 to 1.8: 5.340 (L = 1.2), 5.227 (1.4), 5.185 (1.55), 5.1715 (1.65), 5.1687 (1.7), 5.1696 (1.8), 5.193 (2.0), 5.271 (2.3).
  This suggests that a ratio below about 5.168 needs another algorithm. A rule with feedback from the recent finish rate loses 5.138 to the patterns tried (incomplete search, several runs stopped early; not a bound).
- Growth rates that depend on the spread D of the queue do not improve the certificate (local linear programs, slope 0 to 0.5: 5.233 is best at slope 0).
- The randomised problem is solvable because the adversary there is oblivious and jobs separate; an adaptive adversary couples all jobs through U.
