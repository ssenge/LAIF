# A sharp planar free logarithmic Sobolev inequality, and the constant of the Ginibre gas at order n^2

Notation. Points of the plane are complex numbers z or vectors; a.b is the real scalar product. For a probability measure mu with bounded density and compact support ("nice" mu):
L(mu) = double integral of log|z-w|, C(z) = int dmu(w)/(z-w), U(z) = int log|z-w| dmu(w), A(mu) = int |C|^2 dmu, m2(mu) = int |z|^2 dmu, I(mu) = m2(mu) - L(mu).
So grad U = conj C, Delta U = 2 pi mu. The uniform law of the unit disk is called omega; L(omega) = -1/4, m2(omega) = 1/2, I(omega) = 3/4, and omega is the unique minimiser of I (classical, [A]).
Normalisation of the gas: dmu_n = c_n^{-1} exp(-n sum|z_k|^2) prod_{j<k}|z_j-z_k|^2 dz, E_n(f,f) = (1/n) int |grad f|^2 dmu_n (real gradient on R^{2n}),
and C_n is the best constant in Ent_{mu_n}(f^2) <= C_n E_n(f,f) for symmetric f. Known: C_n >= 1 (from the sharp Poincare inequality).

## Results
**Theorem 1 [PROVED].** For every nice mu:   A(mu) exp(2 L(mu)) >= (1/2) exp(-1/2).   (1)
Equivalent form: A(mu) + L(mu) >= 1/4, that is I(mu) - I(omega) <= int |C(z) - conj z|^2 dmu(z).   (2)
**Theorem 2 [PROVED].** Let nu be the image of mu under z -> conj C(z). For every nice mu:   L(mu) + L(nu) >= -1/2.   (3)
**Theorem 3 [PROVED].** (a) Equality in (1), (2) and (3) holds for the image of omega under T(z) = z + conj(p(z)), p holomorphic near the closed unit disk with |p'| < 1 on the closed disk (p linear: ellipses).
(b) Equality in (2) holds if and only if nu = omega and equality holds in (3). Equality in (1) holds if and only if nu is a uniform disk centred at 0 (of any radius) and equality holds in (3).
(c) Inequality (3) has more equality cases: every nice radial mu for which M(r)/r, with M(r) = mu(|z| <= r), is nondecreasing on the support. Example: density proportional to |z|^2 on a disk, where nu is not a uniform disk.
We do not know all equality cases of (1), (2) or (3).
**Theorem 4 [PROVED, using cited facts].** Let phi be real, C^2, compactly supported and independent of n, f_n = exp((n/2) sum_k phi(z_k)) normalised in L^2(mu_n). Then lim n^{-2} [E_n(f_n,f_n) - Ent(f_n^2)] exists and is >= 0.
So at order n^2 exponentials of such fixed linear statistics do not contradict C_n = 1. The limit can be 0 for phi != 0 (Section 8, Remark): there the sign of E_n - Ent is decided by lower orders, which are not treated here.
**Theorem 5 [PROVED].** C_2 <= 4 (so 1 <= C_2 <= 4).
**Corollary 6 [PROVED].** With c(x,y,z) the reciprocal of the circumradius (Menger curvature), triple integral of c^2 dmu dmu dmu >= 3 exp(-1/2 - 2 L(mu)) for nice mu.
**Open [not proved].** Whether C_n = 1 for finite n >= 2, for all symmetric f or for all linear statistics.

## 1. Theorem 2 implies Theorem 1; equivalence of (1) and (2)
A(mu) = int |p|^2 dnu(p) = m2(nu) >= 3/4 + L(nu) (minimality of I(omega)) >= 3/4 - 1/2 - L(mu) = 1/4 - L(mu). This is A + L >= 1/4.
Virial identity: 2 Re int z C dmu = double integral of Re (z-w)/(z-w) = 1, so int |C - conj z|^2 dmu = A - 1 + m2, and (2) is the same as A + L >= 1/4.
The image of mu under z -> s z has A/s^2 and L + log s. Minimising A/s^2 + L + log s over s (s^2 = 2A) gives 1/2 + L + (1/2) log(2A) >= 1/4, which is (1); conversely (1) gives
A + L >= min over s > 0 of the left side >= 1/4.
Equality in (2) means that both steps are equalities: I(nu) = I(omega), that is nu = omega, and equality in (3). Equality in (1) for mu is equality in (2) for the image of mu under z -> s z with s^2 = 2A,
whose field image is that of nu under p -> p/s. So nu is the centred uniform disk of radius s = sqrt(2A). Equality in (3) is not changed by dilations. This is Theorem 3(b).

## 2. Reduction of Theorem 2 to unions of disks
Class D: mu = sum_j (q_j/pi) 1_{D_j}, finitely many pairwise disjoint closed disks D_j (centre a_j, radius s_j), q_j > 0, sum q_j s_j^2 = 1.
A nice mu with density rho is approximated by mu_N in D with uniformly bounded densities, supports in a fixed ball, and densities converging in L^1: take step functions on small squares, fill each square
up to small area by disjoint closed disks (Vitali), normalise. Then C_N -> C uniformly, L(mu_N) -> L(mu), nu_N -> nu weakly with supports in a fixed ball, and limsup L(nu_N) <= L(nu) because log|x| is upper
semicontinuous and bounded above on bounded sets. So (3) for D gives (3) for mu. From now on mu is in D.

## 3. The maps for mu in D
C is Lipschitz; inside D_j, C = q_j conj(z-a_j) + f_j(z), f_j holomorphic near D_j; outside the disks C is a rational function, C = 1/z + O(1/z^2). H = D^2 U (bounded), trace H = Delta U = 2 q_j inside D_j, 0 outside;
det H = q_j^2 - |f_j'|^2 inside, -|C'|^2 outside. If there is one disk, f_1 = 0; otherwise f_j' is a non-constant holomorphic function. So {det H = 0} has dimension <= 1.
On bounded sets U and C are piecewise real-analytic on closed disks and complements, so all sets below (with |p| >= delta) are subanalytic; "generic point of an arc" means: all but finitely many.
For p != 0 put g_p(z) = p.z - U(z). Its critical points are the solutions w of grad U(w) = p. Put phi(w) = w.grad U(w) - U(w) = g_p(w), and s(w) = sign det H(w).
- g_p is superharmonic, so it has no local minimum on an open set unless constant there, and every critical point with det H != 0 is a strict maximum (s = 1) or a nondegenerate saddle (s = -1).
- The fibre {w: grad U(w) = p} is finite for all p outside a finite set: an infinite fibre contains a curve in {det H = 0} or on circles; if there were infinitely many such p, their fibres would fill a set of dimension 2.
- Bad set Z: the image of the circles, of {det H = 0} and of the zeros of C'. It has dimension <= 1. Off Z and 0 the solutions are w_1(p), ..., w_k(p), locally real-analytic in p. With phi_i(p) = phi(w_i(p)):
  grad_p phi_i = w_i,  Delta_p phi_i = trace H^{-1} = (Delta U / det H)(w_i): it is >= 0 for maxima and <= 0 for saddles.   (4)
- phi_i = phi_j on an open set is impossible (the gradients w_i, w_j differ). Adding the curves {phi_i = phi_j} to Z we get finitely many cells (with |p| >= delta) on which k is constant and all critical values are distinct.
- No solutions exist for |p| > max|C|.

**Lemma 1 (large z).** For p != 0 and every large r, theta -> g_p(r e^{i theta}) = r|p| cos(theta - arg p) - log r + O(1/r) is, on the region where |g_p| <= r|p|/2, strictly monotone in |theta - arg p|.
So for each t, and r large, {g_p > t} and {g_p < t} meet |z| = r in one arc each. Hence {g_p > t} has exactly one unbounded component, denoted D_inf(t), and:
**Lemma 2.** {g_p < t} is connected; every bounded component D of {g_p > t} is simply connected.
Proof. A bounded component of {g_p < t} would contradict the minimum principle. So all components are unbounded and meet the single arc on a large circle. A hole of D would contain a bounded component of
{g_p < t}, or a closed set where g_p = t with g_p > t around it, that is an interior minimum; both are impossible.  QED
Let K_t(p) be the set of bounded components of {g_p > t}. Each contains a local maximum, so K_t(p) is finite when the fibre is finite.

## 4. The function F
For p off Z put F(p) = sum_i s(w_i) phi(w_i).
**Lemma 3.** F(p) = V(p) - log|p| for almost every p, V(p) = int log|p-q| dnu(q).
Proof. Let eta be a test function. By the area formula int F Delta eta dp = int phi(z) (Delta eta)(grad U) det H dz. The cofactor matrix cof H is divergence free, H cof H = det H, grad phi = H z, and
det H (Delta eta)(grad U) = div( cof H (grad eta)(grad U) ), det H (grad eta)(grad U) = cof H grad_z( eta(grad U) ).
Two partial integrations over |z| < R (the first boundary term contains phi = O(log R) and cof H = O(R^-2), so it is O(log R / R)) give int F Delta eta = - int det H z.(grad eta)(grad U) dz + o(1) = int eta(grad U) Delta U dz - oint eta(grad U) z.cof H n + o(1).
For large |z|, H is that of log|z| up to O(|z|^-3), with radial entry of cof H equal to 1/|z|^2, so the last integral tends to 2 pi eta(0). Hence Delta F = 2 pi (nu - delta_0).
F has compact support and V - log|p| tends to 0 at infinity, so the harmonic difference is 0.  QED
nu has a density (det H != 0 almost everywhere). The number of w_i is bounded; near p = 0 exactly one solution, w_inf(p) = conj(1/p) + O(1), is large, all others are bounded, and with
phi_inf(p) = 1 + log|p| + h(p), h harmonic near 0 with h(0) = 0:   (5)
indeed phi_inf is harmonic for small p != 0 by (4), and w.grad U - U = 1 - log|w| + O(1/|w|). It is a saddle. So F = -log|p| + O(1), V is bounded near 0, V(0) = int log|p| dnu is finite.
**Lemma 4.** L(mu) + L(nu) + 1/2 = int [ F(p_w) - phi(w) + log|p_w| + 1 ] dmu(w), p_w = grad U(w).
Proof. int z.grad U dmu = 1/2 (virial), so L(mu) = int U dmu = 1/2 - int phi dmu. L(nu) = int V dnu, and Lemma 3 holds nu-almost everywhere.  QED

## 5. The connection level
For p != 0 and w in the plane let l(p,w) be the supremum over continuous paths from w to infinity along which g_p -> +infinity of the minimum of g_p on the path. Always l(p,w) <= g_p(w).
If t > l(p,w) and g_p(w) > t then the component of w in {g_p > t} is in K_t(p); if t < l(p,w) then w is in D_inf(t).
By Lemma 1 paths may be kept in a fixed ball for p near p_0, and g_p - g_{p_0} is linear and small there; so l is continuous in (p,w), p != 0.

**Lemma 5 (door).** Let the fibre of p_0 be finite, t* = l(p_0,w) < g_{p_0}(w). Then there are a critical point sigma of g_{p_0} with g_{p_0}(sigma) = t* and a closed Jordan curve Gamma through sigma with w inside,
such that g_{p_0} < t* on Gamma \ {sigma}. Consequently l(p,w) <= t* + (p - p_0).sigma + o(|p - p_0|) as p -> p_0.   (6)
Proof. Write g = g_{p_0}. Near an isolated critical point z_0 with g(z_0) = t*, the set {g = t*} is z_0 with finitely many arcs ending there; the sign of g - t* changes across each arc (otherwise the arc would consist
of critical points). So there are m >= 0 positive and m negative sectors, alternating; m = 0 means a strict maximum (minima are excluded). At a regular point of {g = t*} there is one positive side.
The component X of {g >= t*} (in a large ball) containing w also reaches the arc of the large circle in D_inf, as a decreasing limit of connected compact sets. X is connected, so it contains no isolated point; hence X is the union
of closures of components of {g > t*}, finitely many, and two closures meet only at critical points with m >= 2. The component D_0 of w in {g > t*} is bounded (otherwise l > t*). So there is a chain
D_0, sigma_1, D_1, ..., D_inf without repetition of components, sigma_1 in the closures of D_0 and D_1, D_0 != D_1.
Put sigma = sigma_1. The positive sectors at sigma belonging to D_0 and D_1 are separated, on both sides, by negative sectors; choose N_1, N_2, one on each side. {g < t*} is connected (Lemma 2), so N_1 and N_2 are joined by a
simple arc b in {g < t*}, which stays away from sigma. Take arcs a_1 in N_1, a_2 in N_2 from sigma to the ends of b, cut them at their first hit with b, and join: this is a Jordan curve Gamma, equal to a_1 and a_2 near sigma, so D_0 and D_1
have points on different sides of it. Components of {g > t*} do not meet Gamma.
Take the chain with the fewest components; then no sigma_i with i >= 2 equals sigma. So D_1, sigma_2, ..., D_inf form a connected set that does not meet Gamma, and D_inf is unbounded: D_1 is outside Gamma, D_0 and w are inside.
Every path from w to infinity crosses Gamma, so l(p,w) <= max over Gamma of g_p, and g_p(z) = g(z) + (p-p_0).z. On Gamma with |z - sigma| <= r this is at most t* + (p-p_0).sigma + r|p-p_0|;
on the rest of Gamma g <= t* - d(r) with d(r) > 0, which is smaller when |p-p_0| is small. As r is arbitrary, (6) follows.  QED

**Lemma 6 (cells).** Let p be in a cell (so off Z, all critical values distinct). For each i, l_i = l(p,w_i) equals phi(sigma_i) for exactly one saddle sigma_i, and i -> sigma_i does not change inside the cell. For every map v
from saddles to a vector space, and s_i = s(w_i):
   sum_i s_i phi_i v(sigma_i) = int dt sum_{D in K_t(p)} v(sigma(D)),   (7)
where sigma(D) is the saddle whose value is the level l(p,w), the same for all w in D. In particular (v = 1) F(p) = int #K_t(p) dt, and Phi_sigma := sum over {i: sigma_i = sigma} of s_i phi_i is >= 0.
Proof. If w_i is a maximum it is isolated in {g_p >= phi_i}, so l_i < phi_i, and Lemma 5 gives the saddle. If w_i is a saddle, either l_i = phi_i (then sigma_i = w_i) or l_i < phi_i and Lemma 5 applies. Continuity of l and distinct values give constancy.
Fix a saddle sigma with value c and the set S = {i: sigma_i = sigma}. If S is not empty: exactly one component D* of {g_p > c} is bounded and has sigma in its closure with the other sector at sigma in D_inf(c)
(sigma is the only critical point on its level, so the chain of Lemma 5 is D*, sigma, D_inf). So S consists of sigma and of all critical points in D*.
For a regular value t and D in K_t(p): D is simply connected with C^1 boundary and grad g_p points inwards, so the sum of the indices is 1; the index of grad g_p at w_i is sign det(-H) = s_i. Hence sum of s_i over w_i in D is 1.   (8)
D* contains only finitely many critical points; join them by paths in D*. For t > c below the minimum of g_p on these paths they lie in one component of {g_p > t}, and this is the only component
of {g_p > t} in D*, because every such component contains a maximum. So (8) for such a regular t shows that the s_i of the critical points in D* add up to 1, and the sum of s_i over S is 1 - 1 = 0. So sum over S of s_i phi_i = int_c^inf ( sum of s_i over i in S with phi_i > t ) dt, and for regular t > c the points of S with phi_i > t lie in the
components D in K_t(p) contained in D*, which are exactly those with sigma(D) = sigma, each contributing 1. This gives Phi_sigma = int #{D in K_t(p): sigma(D) = sigma} dt >= 0; multiply by v(sigma) and add over sigma.  QED
**Lemma 7.** For p off the bad curves and every i: F(p) - phi_i + l_i >= 0.
Proof. For t in (l_i, phi_i) the component of w_i in {g_p > t} is in K_t(p), so F(p) >= phi_i - l_i by Lemma 6.  QED

By Lemmas 4 and 7, L(mu) + L(nu) + 1/2 >= - int f dmu with f(w) := l(p_w, w) - log|p_w| - 1.   (9)
So Theorem 2 follows from
**Proposition 8.** int f dmu <= 0.

## 6. Proof of Proposition 8
**Step 1: near p = 0.** For |p| < delta (small) every solution w other than w_inf(p) lies in a fixed ball B, and l(p,w) = phi_inf(p) for all solutions w (including w_inf).
Proof: phi_inf(p) -> -infinity, so B is inside {g_p > phi_inf(p)}. Both sectors at the saddle w_inf belong to different components (Lemma 2 gives a Jordan curve through w_inf in {g_p < phi_inf} as in Lemma 5). The one inside
the curve is bounded, contains a maximum, hence meets B, hence contains B. The other one is unbounded: a bounded component would contain a maximum, so it would also contain B.
So f(w) = h(p_w) when |p_w| < delta; f extends continuously by 0 to {grad U = 0}, and f(z) = h(grad U(z)) = O(1/|z|), grad f = O(1/|z|^2) at infinity.
**Step 2: f is Lipschitz.** f is continuous; the plane is a finite union of curves and of open pieces that grad U maps locally diffeomorphically into cells. There, for |p| >= delta, f(z) = phi_{sigma}(p) - log|p| - 1 with
p = grad U(z), so by (4) grad f = H (sigma(z) - p/|p|^2), which is bounded (saddles stay in a bounded set for |p| >= delta). For |p| < delta, grad f = H grad h(p). So f is Lipschitz.
**Step 3: back to the p-plane.** Delta U = div(cof H z), so
2 pi int f dmu = int f div(cof H z) dz = - int z.cof H grad f dz  (the boundary term at |z| = R is O(1/R))
= - int det H  z.(sigma(z) - p/|p|^2) dz = - int dp sum_i s_i w_i.(sigma_i - p/|p|^2).
Everything is absolutely integrable: for large |z| the second factor is grad h, bounded, and det H = O(|z|^-4).
Define Y(p) = sum_i s_i phi_i (sigma_i - p/|p|^2) = sum_i s_i phi_i sigma_i - F(p) p/|p|^2. In a cell, by (4), div sigma_i = Delta phi_{sigma_i} <= 0 and div(p/|p|^2) = 0, so
   div Y = sum_i s_i w_i.(sigma_i - p/|p|^2) + sum_sigma Phi_sigma Delta phi_sigma <= sum_i s_i w_i.(sigma_i - p/|p|^2).   (10)
For |p| < delta, Y = F grad h, F = O(log 1/|p|), and div Y = grad F.grad h is the full first sum (h harmonic); there is no contribution of the point 0, since the flux of Y through |p| = r is O(r log 1/r).
Y vanishes for |p| > max|C|. So it is enough to show that the flux of Y out of all cells, added over the cells, is >= 0: then int sum_i s_i w_i.(sigma_i - p/|p|^2) dp >= 0 and int f dmu <= 0.
(The divergence theorem is used in this form: cut the cells into regions between two graphs over an interval, shrink these slightly, and let them grow; Y is bounded for |p| >= delta and has limits from each side at generic boundary points,
the boundary curves have finite length, and the function on the right of (10) is integrable.)
**Step 4: the jumps.** Let p_0 != 0 be a generic point of an arc between two cells V-, V+ (or of the circle |p| = delta), n the unit normal from V- to V+. The flux contributed is (Y^- - Y^+)(p_0).n.
F is continuous at p_0 (F = V - log|p|; or by the count below), so the terms with p/|p|^2 cancel. For the rest use (7) with v(sigma) = sigma. The fibre of p_0 is finite. Let t be different from the critical values of g_{p_0}.
For p near p_0 the components in K_t(p) correspond one to one to those in K_t(p_0) (t is a regular value of g_{p_0}, g_p - g_{p_0} is small in C^1 on bounded sets, Lemma 1 outside), and a fixed point w_D of D stays in the component.
In each cell sigma(D) is the gradient in p of the function p -> l(p,w_D). So, by dominated convergence in t,
   (Y^- - Y^+)(p_0).n = int dt sum_{D in K_t(p_0)} [ d_n^- l(.,w_D) - d_n^+ l(.,w_D) ](p_0),
where d_n^-, d_n^+ are the derivatives in direction n taken from the side V-, V+. Let sigma be the door of Lemma 5 for (p_0,w_D). By (6), for r > 0:
l(p_0 + r n, w_D) <= l(p_0,w_D) + r n.sigma + o(r), so d_n^+ l <= n.sigma; and l(p_0 - r n, w_D) <= l(p_0,w_D) - r n.sigma + o(r), so d_n^- l >= n.sigma. Hence every bracket is >= 0.  QED
This proves Theorem 2 for the class D, hence for every nice mu, and Theorem 1.

## 7. Theorem 3 (extremals)
Let |p'| <= k < 1 on the closed disk, q = p(z) - p(w), so |q| <= k|z-w|: T is injective, its image measure has density at most 1/(pi(1-k^2)) and is nice. With dw/pi the uniform law,
C(T(z)) = int 1/(z-w+conj q) = sum_{j>=0} (-1)^j J_j(z), J_j = int conj(q)^j (z-w)^{-j-1}, absolutely convergent (terms at most k^j/|z-w|).
Let b(w) be the primitive of (p(z)-p(w))^j vanishing at w = z, B = conj b. By Green's formula outside a disk of radius e around z, J_j is (1/(2 pi i)) oint_{|w|=1} B(w)(z-w)^{-j-1} dw + O(e).
On |w| = 1, B(w) = conj( b(1/conj w) ) extends holomorphically to |w| > 1, bounded at infinity. For j >= 1 the integrand is O(|w|^-2), so J_j = 0. For j = 0, J_0 = conj z. Hence C(T(z)) = conj z, nu = omega, A = 1/2.
Similarly L = L(omega) + Re sum_{j>=1} ((-1)^{j+1}/j) int int conj(q)^j (z-w)^{-j}. For j >= 2 the inner integral is 0; for j = 1 it is, up to a constant factor, conj( int_0^z (p(z)-p(s)) ds ), the conjugate of a holomorphic function
vanishing at 0, whose mean over the disk is 0. So L = -1/4 and (1), (2), (3) are equalities. This is (a); (b) is in Section 1.
(c) For radial mu, U'(r) = M/r and L(mu) = int log r d(M^2). Take two independent points with masses M, M' and field sizes s = M/r, s' = M'/r'. Averaging over the angles, L(nu) = E log max(s,s') >= E log(s of the point
with the larger M) = int log(M/r) d(M^2), with equality if s is a nondecreasing function of M. Adding, L(mu) + L(nu) >= int_0^1 log M d(M^2) = -1/2. For density proportional to |z|^2 on the unit disk, M = r^4, M/r = r^3,
L(mu) = -1/8, L(nu) = -3/8.  QED

## 8. Theorem 4 (exponentials of linear statistics)
Let V = |z|^2 - phi, mu_V the minimiser of int V dmu - L(mu). Since V is C^2 with quadratic growth, mu_V has compact support and bounded density (regularity of the obstacle problem, [A], [B]); and 2U = V + const on its support (up to capacity zero), so C = dV/dz = conj z - dphi/dz mu_V-almost everywhere.
Known facts for weight n V (large deviation principle at speed n^2, [C], [D]): n^{-2} log of the partition function tends to -(int V dmu_V - L(mu_V)), and the mean of (1/n) sum psi(z_k) tends to int psi dmu_V for bounded continuous psi. The law f_n^2 dmu_n is the gas with potential V. So
n^{-2} E_n(f_n,f_n) = (1/4) mean of (1/n) sum |grad phi(z_k)|^2 -> int |dphi/dz|^2 dmu_V = int |C - conj z|^2 dmu_V,
n^{-2} Ent(f_n^2) = mean of (1/n) sum phi - n^{-2} log int exp(n sum phi) dmu_n -> int phi dmu_V - 3/4 + int V dmu_V - L(mu_V) = I(mu_V) - I(omega).
The limit of the difference is >= 0 by (2).  QED
**Remark (the limit can vanish).** For small t > 0 let mu be uniform on the ellipse E with half axes 1+t and 1-t. In E, C = (conj z - t z)/(1-t^2), so 2U + const = (|z|^2 - t Re z^2)/(1-t^2) =: W there.
Let phi = chi (|z|^2 - W) with a smooth cut-off chi, chi = 1 on |z| <= 2, chi = 0 on |z| >= 3, and V = |z|^2 - phi. Then V = 2U + const in E and V > 2U + const outside E if t is small: near E because Delta(V - 2U) = 4/(1-t^2)
outside E and V - 2U - const vanishes with its gradient on the boundary; farther away because for t = 0 the difference is |z|^2 - 1 - 2 log|z| > 0 for |z| > 1, and phi and U depend continuously on t. So mu_V = mu, and by Theorem 3
the limit in Theorem 4 is 0. Theorem 4 decides nothing about the sign of E_n - Ent for this phi.

## 9. Theorem 5 (n = 2)
With v = (z_1+z_2)/sqrt 2, w = (z_1-z_2)/sqrt 2, mu_2 is the product of c exp(-n|v|^2)dv and c'|w|^2 exp(-n|w|^2)dw (n = 2), and symmetric functions are those even in w. By tensorisation it is enough to bound the constant for
even functions of w; for v it is Ent <= (1/n) int |grad|^2. Write f(w) = u(r,b), w = r e^{ib/2}, u 2pi-periodic in b; |grad f|^2 = u_r^2 + 4 u_b^2/r^2; the law is r^3 exp(-n r^2)dr times db.
On R^4 with density proportional to exp(-n|x|^2) let r = |x|, t in [0,pi] the polar angle on S^3 (density (2/pi) sin^2 t), b(t) = 4 int_0^t sin^2. Then b(t) is uniform on [0,2pi], independent of r, b' = 4 sin^2 t <= 4.
F(x) = u(|x|, b(t)) has |grad F|^2 = u_r^2 + b'^2 u_b^2/r^2 <= 4|grad f|^2. The Gaussian inequality Ent(F^2) <= (1/n) int |grad F|^2 gives the constant 4.  QED

## 10. Corollary 6
int int int 1/((x-y) conj(x-z)) is absolutely convergent for bounded density and equals A. Adding the six permutations of x,y,z gives c(x,y,z)^2 (Melnikov's identity), so the triple integral of c^2 is 6A; use (1).  QED

## 11. Checks (floating point or Monte Carlo, not part of the proof)
sim/patch.py: (1) for 1200 random uniform domains given by polynomial conformal maps, no violation; ellipses give 0. sim/mc.py: (3) for unions of disks, no violation beyond the sampling error.
sim/check_independent.py: a separately written check of (1), (3), Lemma 3 and Theorem 3.

## Sources of the cited facts
None of [A] to [D] was read in full text for this work; [B] and [C] are known to us from their abstracts, [A] and [D] by title.
[A] Logarithmic Potentials with External Fields. Springer, 1997. (Equilibrium measures; uniqueness of the minimiser and the case |z|^2.)
[B] Coulomb gas ensembles and Laplacian growth. Proceedings of the London Mathematical Society, 2012. arXiv 1106.2971. (Droplet as coincidence set of an obstacle problem, density proportional to Delta V.)
[C] First-order global asymptotics for confined particles with singular pair repulsion. The Annals of Applied Probability, 2014. arXiv 1304.7569. (Large deviation principle.)
[D] Large deviations from the circular law. ESAIM: Probability and Statistics, 1998. doi 10.1051/ps:1998104.
