# Conditional entropy and fidelity: proofs
Natural logarithms, finite dimensions; x between operators or spaces is the tensor product. Marks: PROVED (computer-assisted where stated), CONJECTURED, NUMERICAL, OPEN.
H(A|B)_rho = S(rho_AB) - S(rho_B), d = dim A. Angle: Lambda(rho,sigma) = arccos ||sqrt(rho) sqrt(sigma)||_1, in [0, pi/2].
L_rho = log rho_AB - log(1 x rho_B), so H(A|B) = -Tr rho L_rho, and Var(rho) = Tr rho L_rho^2 - (Tr rho L_rho)^2.
Dbar_d(t) = supremum of |H(A|B)_rho - H(A|B)_sigma| over all B, dim A = d, Lambda <= t.
C_D(t) = the same supremum when B = Y is classical and dim A = D (A may be classical or quantum).

## 0. Results
z = arccosh d = ln(d + sqrt(d^2-1)).

Known bounds that are used here.
(K1) |H(A|B)_rho - H(A|B)_sigma| <= 2 z Lambda, and Var(rho) <= z^2, for every B: arXiv 2610.25299, Theorem 1 and Corollary 1.
(K2) |H(A|B)_rho - H(A|B)_sigma| <= 2 z sin Lambda, and with arccosh(sqrt d) in place of z if both states are classical on A. This is a consequence of
  arXiv 2610.25299, Appendix B, Corollary 4 (eq. 100): divide by |q| and let the order alpha tend to 1. The limit is not written down there. A short direct proof is in Section 2 as a remark.
(K3) The optimal linear constant for classical B is known from the unreviewed preprint [N] = "The sharp angular Lipschitz constant for entropy with classical conditioning"
  (6 December 2026, github.com/GhoulRabbit/conditional-entropy-angle): it is 2 sqrt(N_D), given there as a one-variable minimum, reached with at most two labels; for all sufficiently large D
  two labels are better than one. The nonlinear modulus and quantum B are named there as further questions.
(K4) The largest variance of log rho in dimension D (no B): arXiv 1304.0036, Theorem 8.
(K5) The exact change without B at every angle, which has the form f(a+t) - f(a) in Theorem 5: doi:10.5281/zenodo.25551646 (preprint).

Theorem 1 (lower bound at all angles). PROVED. Dbar_d(t) >= ln(d^2-1) sin t for 0 <= t <= pi/2. With (K2): Dbar_d(t) = 2 ln d sin t + O(1), uniformly in t and d; the two
  bounds differ by at most 1.54 sin t. For states classical on A, ln(d-1) sin t is reached.
Theorem 2 (small angles, quantum B). PROVED. lim_{t->0} Dbar_d(t)/t = sup_{t>0} Dbar_d(t)/t = 2 sqrt(V*_d), V*_d = sup over B and rho_AB of Var(rho).
Theorem 3 (commuting states). PROVED. If rho_AB commutes with 1 x rho_B, then Var(rho) <= N_D with D = d^2, and this is reached. So these states are no worse than a classical B with dim A = d^2.
Theorem 4 (isotropic states are not the worst case at small angles). PROVED, computer-assisted: interval arithmetic for five explicit states, d = 2,...,6; for d >= 7 only through the sign g(47) > 0 in Lemma 5. For every d >= 2, V*_d is larger than the variance of every
  isotropic state: by commuting states for d >= 7, by non-commuting states with dim B = d for d = 2, 3, 4 and with dim B = d+1 for d = 5, 6. For d <= 6 also V*_d > N_{d^2}.
Theorem 5 (classical B, positive angles). PROVED; the integer threshold 46/47 is computer-assisted (two signs, interval arithmetic). For 3 <= D <= 46 there is an explicit t_D > 0 such that for t <= t_D
  C_D(t) = f(a+t) - f(a), f(a) = h2(sin^2 a) + sin^2 a ln(D-1), a the solution of f'(a) = f'(a+t) with a >= 0 and a+t <= arccos(D^{-1/2}) (any such a if t = 0). For D = 2 this holds for all t <= pi/4.
  For D >= 47 it is false for all small t. Always Dbar_d(t) >= C_{d^2}(t). (h2 = binary entropy.)
In closed form: N_D = delta^2 - 1 for D <= 46, delta > 1 the root of e^{2 delta}(delta-1)/(delta+1) = D-1; N_D = (ln D + c*)^2 > delta^2 - 1 for D >= 47, c* from Section 4.

## 1. Tools
Lemma 1 (speed). Let Psi_s be a C^1 path of unit vectors on ABC with <Psi, Psi'> = 0 and full-rank marginals w_s on AB. Then
|d/ds H(A|B)| <= 2 ||Psi'|| sqrt(Var(w_s)).
Proof. The terms from differentiating the logarithms are Tr w' = 0 and Tr w'_B = 0, so dH/ds = -Tr w' L = -2 Re <Psi', (L x 1) Psi>.
For real l = Tr w L we may replace L by L - l, since <Psi',Psi> = 0. Cauchy-Schwarz, and ||(L-l)Psi||^2 = Var(w_s). QED

Lemma 2 (classical picture). Let rho_AB have full rank, rho = sum_i lam_i |u_i><u_i|, 1 x rho_B = sum_j mu_j |v_j><v_j|.
Put P(i,j) = lam_i |<u_i|v_j>|^2 and Z(i,j) = ln(lam_i/mu_j). P is a probability law and
  E Z = Tr rho L = -H(A|B),   E Z^2 = Tr rho L^2,   E e^{-Z} = d,   E e^{Z} <= d;  and E e^Z <= 1 if rho is classical on A.
Proof. rho commutes with ln rho, so Tr rho L^2 = Tr rho ln^2 rho - 2 Tr rho ln rho ln(1 x rho_B) + Tr rho ln^2(1 x rho_B) = E Z^2; E Z is similar.
E e^{-Z} = sum mu_j |<u_i|v_j>|^2 = Tr(1 x rho_B) = d. E e^Z = Tr rho^2 (1 x rho_B)^{-1}.
With the d^2 Weyl unitaries W on A, sum_W W rho W* = d 1 x rho_B, and one W is 1, so rho <= d 1 x rho_B and
Tr rho^{1/2} [rho^{1/2}(1 x rho_B)^{-1} rho^{1/2}] rho^{1/2} <= d, because X <= dY gives X^{1/2} Y^{-1} X^{1/2} <= d.
If rho = sum |a><a| x rho_a, then rho_a <= rho_B, so rho <= 1 x rho_B and the bound is 1. QED

Lemma 3 (second moment). For every full-rank rho_AB: Var(rho) + H(A|B)^2 <= z^2, z = arccosh d.
If rho is classical on A: Var(rho) + (H(A|B) - (1/2) ln d)^2 <= arccosh^2(sqrt d).
Proof. G(y) = arccosh^2 y is concave and increasing on [1, inf): with y = cosh x, x > 0, G'(y) = 2x/sinh x decreases in x.
Since Z^2 = G(cosh Z), Jensen gives E Z^2 <= G(E cosh Z) <= G(d) by Lemma 2. In the second case use Z + (1/2) ln d:
E cosh(Z + (1/2) ln d) = (1/2)(sqrt d E e^Z + E e^{-Z}/sqrt d) <= sqrt d, and E(Z + (1/2)ln d)^2 = Var + (H - (1/2) ln d)^2. QED
(Used only for the remark in Section 2 and for the finiteness of V*_d. The variance bound is (K1); keeping the additional term H^2 is also the method of Appendix B there.)

## 2. Proof of Theorem 1
Isotropic states: dim B = d, spectrum (cos^2 a, sin^2 a/(d^2-1), ...), the first eigenvector maximally entangled, the eigenvectors fixed. rho_B is maximally
mixed, H(A|B) = f(a) - ln d with f(a) = h2(sin^2 a) + sin^2 a ln(d^2-1), and the angle between the states a and a' is |a-a'|. Take a = pi/4 - t/2 and a' = pi/4 + t/2.
Then cos^2 a' = sin^2 a = (1 - sin t)/2, the two values of h2 are equal, and the difference is ln(d^2-1)(sin^2 a' - sin^2 a) = ln(d^2-1) sin t.
Classical A of size d with trivial B gives in the same way ln(d-1) sin t. QED
Gap to (K2): 2 z - ln(d^2-1) = 2 ln(1 + d/sqrt(d^2-1)) <= 2 ln(1 + 2/sqrt 3) < 1.54. Trivially also Dbar_d(t) <= 2 ln d.

Remark (a direct proof of the known bound (K2)). Let theta = Lambda(rho,sigma) <= t, theta > 0. By Uhlmann there are purifications with real overlap cos theta; let Psi_s, 0 <= s <= theta, be the great
circle between them: unit speed, <Psi,Psi'> = 0. For 0 < e < 1 add an orthogonal flag in the purifying system: sqrt(1-e) Psi_s + sqrt(e) Pi, where Pi purifies
the maximally mixed state on AB. The marginals w_s^e = (1-e) w_s + e 1/(dn) have full rank, the speed is sqrt(1-e) <= 1, and velocity and vector stay orthogonal.
Lemmas 1 and 3 give |H'| <= 2 sqrt(z^2 - H^2). As |H| <= ln d < z, phi = arcsin(H/z) is C^1 with |phi'| <= 2. So the end values satisfy |phi_1 - phi_0| <= 2 theta and
|H_1 - H_0| = 2z |cos((phi_1+phi_0)/2)| |sin((phi_1-phi_0)/2)| <= 2z sin theta <= 2z sin t   (theta <= t <= pi/2).
Let e -> 0; H is continuous in finite dimension. If both states are classical on A, rho = sum |a><a| x rho_a, use purifications sum_a |a>|psi_a>|a>_{C'} with
optimal psi_a for each a. The overlap sum_a ||sqrt(rho_a) sqrt(sigma_a)||_1 is the fidelity, and the copy C' keeps every w_s classical on A; so does the
added maximally mixed state. The second part of Lemma 3 and phi = arcsin((H - (1/2) ln d)/arccosh sqrt d) finish as before.

## 3. Proof of Theorem 2
Upper: Lemma 1 along the regularised great circle (Section 2, Remark) gives Dbar_d(t) <= 2 t sqrt(V*_d); V*_d is finite by Lemma 3. In V*_d the supremum may be taken over full-rank states:
on the support of 1 x rho_B a mixture with a small multiple of 1 x rho_B/d changes Tr rho L^2 and Tr rho L continuously.
Lower: let rho have full rank, L, l = Tr rho L, v = Var(rho) > 0. In the Hilbert-Schmidt picture sqrt(rho) is a purification. The path
X_s = (1 + s(L-l)) sqrt(rho)/norm has X_0 = sqrt(rho), velocity (L-l) sqrt(rho) at 0, orthogonal to X_0, of norm sqrt v. So the angle between w_0 and w_s = X_s X_s* is at
most s sqrt v + O(s^2), and dH/ds at 0 is -Tr({L-l, rho} L) = -2v. So Dbar_d(t)/t has lower limit at least 2 sqrt v. Take the supremum over rho. QED

## 4. The two-level curve
Lemma 4 and the use of the second moment about a centre c are the method of [N], where max N below appears as 2 sqrt(max N) = the sharp linear constant. We give short proofs to keep this file complete.
New here are the shape of the curve at fixed entropy, the closed forms and the threshold (Lemmas 5 and 6).
Fix D >= 2. For r in [1/D, 1] let b = (1-r)/(D-1) and let tau_r be the spectrum (r, b, ..., b) with D entries; h(r) its entropy, e(r) = r ln^2 r + (1-r) ln^2 b.
For real c put phi_c(x) = x (ln x - c)^2, phi_c(0) = 0, and G_D(c) = max over r in [1/D,1] of e(r) + 2c h(r) + c^2 (the value of sum phi_c on tau_r).
Lemma 4. For every probability vector p with D entries, sum phi_c(p_i) <= G_D(c).
Proof. With l = ln x - c: phi_c' = l^2 + 2l, phi_c'' = 2(l+1)/x. So phi_c is strictly concave on [0,x0] and strictly convex on [x0, inf), x0 = e^{c-1}. Take a maximiser.
Two entries above x0 could be moved apart with gain, so at most one is above x0. The others lie in [0,x0] and are equal by strict concavity. So p = tau_r with r >= 1/D
(if no entry is above x0, all are equal). QED

Shape of the curve. dh/dr = -(ln r - ln b), de/dr = (ln r - ln b)(ln r + ln b + 2). So on (1/D,1)
  de/dh = -2 c(r),   c(r) = 1 + (1/2) ln(r b).                                                          (1)
r b = r(1-r)/(D-1) falls for r > 1/2 and rises for r < 1/2. As a function of h, e is therefore strictly concave on [0, h(1/2)] and strictly convex on [h(1/2), ln D].
Let E be the least concave majorant of e on [0, ln D]. For D = 2: E = e. For D >= 3: de/dh -> +inf as h -> 0, so there is exactly one tangent from the end point
(ln D, ln^2 D) to the concave part; it touches at r* in (1/2,1), h* = h(r*); E = e on [0,h*] and E is affine with slope -2c*, c* = c(r*), on [h*, ln D].
Put N(h) = E(h) - h^2. N is C^1 on (0, ln D), positive there, N(ln D) = 0, and N(h(r)) = V(r) := r(1-r) ln^2(r/b) for r >= r*.
With X = ln(r/b): V'(r) = X((1-2r)X + 2). (2r-1)X increases on [1/2,1) from 0 to infinity, so V rises up to a unique r^ in (1/2,1) with (2r^-1) X(r^) = 2 and falls after it.
With delta = X(r^)/2: 2r^ - 1 = 1/delta, V(r^) = 4 r^(1-r^) delta^2 = delta^2 - 1, and r^(D-1)/(1-r^) = e^{2 delta} reads
  e^{2 delta}(delta-1)/(delta+1) = D - 1.                                                             (2)
This is the maximum of the variance without B; it agrees with arXiv 1304.0036, Theorem 8, where the equation reads (1-2r) ln((1-r)(D-1)/r) = 2 with r in place of 1-r^.

Lemma 5 (threshold). For integers D >= 3: r* < r^ if D <= 46, and r* > r^ if D >= 47.
Proof. For r in (1/2,1) let T(r) = e + 2c(r)(h(r) - ln D), the value at ln D of the tangent at r. dT/dr = 2 c'(r)(h - ln D) > 0 as c' < 0. T(r*) = ln^2 D, so
r* < r^ iff T(r^) > ln^2 D iff e(r^) + 2c^ h(r^) + c^^2 > (ln D + c^)^2, c^ = c(r^). With ln r^ = c^ - 1 + delta, ln b^ = c^ - 1 - delta the left side is
r^(delta-1)^2 + (1-r^)(delta+1)^2 = 1 + delta^2 - 2 delta(2r^-1) = delta^2 - 1. And c^ = 1 + ln r^ - delta, r^ = (delta+1)/(2 delta).
ln D + c^ is positive: it equals g + sqrt(delta^2-1) with g from (3), at D = 2 (delta = 1.1997) it is 0.40, and it increases because g does, see (4).
So r* < r^ iff g < 0, r* > r^ iff g > 0, where
  g = ln D + 1 + ln((delta+1)/(2 delta)) - delta - sqrt(delta^2-1),   D = 1 + e^{2 delta}(delta-1)/(delta+1).           (3)
g increases with delta. Write w = sqrt(delta^2-1). Differentiating (3) and using d ln D/d delta = (1-1/D) 2 delta^2/w^2 gives
  w^2 g'(delta) = delta/(delta+w) + 1/delta - q(delta),   q = 2 delta^2/D.                              (4)
delta/(delta+w) and 1/delta decrease. q decreases as well: q'/q = 2/delta - (1-1/D) 2 delta^2/w^2 <= 2/delta - delta^2/w^2 < 0, because D >= 2 and
delta^3 - 2 delta^2 + 2 >= 0.81 for delta > 0. At D = 2, delta0 = 1.1997 and q = delta0^2 < 1.4394. Comparing the first two terms at the right end with q at the left end:
  [delta0,1.22]: 1.455 > 1.4394;  [1.22,1.28]: 1.396 > 1.394;  [1.28,1.45]: 1.269 > 1.267;  [1.45,2]: 1 > 0.970;  [2,inf): 1/2 > 0.417.
So g' > 0, and delta increases with D. Interval arithmetic (Arb through python-flint, sim/check_arb.py; also mpmath.iv, sim/check_intervals.py) gives g(46) in (-0.000766,-0.000765) and g(47) in (0.000631,0.000632). QED
(The real threshold is D = 46.54.)

Lemma 6. N_D := max of N equals delta^2 - 1 for 2 <= D <= 46, and (ln D + c*)^2 > V(r^) = delta^2 - 1 for D >= 47.
Proof. D = 2: N = V. D <= 46: at h* the function N falls in h (r* < r^, V rises in r, h falls in r). On [h*, ln D] N is concave, so it keeps falling.
On [0,h*] the maximum is V(r^). D >= 47: N rises up to h*, and on the affine part N = ln^2 D - 2c*(h - ln D) - h^2 is largest at h = -c*, with the value (ln D + c*)^2; this
point lies in (h*, ln D), since N'(h*) > 0 and N is concave with N >= 0 = N(ln D). It is larger than N(h*), and by concavity of E it is larger than every V(r). QED

Lemma 7. For a joint law w_y p(x|y), D values of x, with conditional entropy h = H(X|Y): the variance of ln p(X|Y) is at most N(h). Every value N(h) is reached.
Proof. Lemma 4 for each y gives E (ln p(X|Y) - c)^2 <= G_D(c), so E ln^2 p(X|Y) <= G_D(c) - 2ch - c^2 for every real c. The infimum over c is E(h), as E is the least concave
majorant of a continuous function. Reached: E(h) is a mixture of at most two points of the curve; let y label them. QED
For A quantum and Y classical, replace p(.|y) by the spectrum of rho_y.

## 5. Proof of Theorem 5
Setting. States sum_y w_y |y><y| x rho_y with dim A = D. H(A|Y) = sum w_y S(rho_y) depends only on w and the spectra. By the trace inequality
||sqrt(rho_y) sqrt(rho'_y)||_1 <= sum_i sqrt(p_i p'_i) with both spectra in decreasing order, equality for commuting ordered pairs. So C_D(t) is the largest difference of H(X|Y)
for two classical laws P, P' on (y,x) whose unit vectors (sqrt P), (sqrt P') form an angle at most t.
Speed. On the great circle between the two unit vectors every coordinate is identically zero or positive inside. As in Lemma 1, with Lemma 7, |dh/dt| <= 2 sqrt(N(h)).
Integrating gives the known linear bound (K3). Here we keep the dependence on h. If h goes from h0 to h1 > h0 within the angle theta <= t,
  int_{h0}^{h1} dh / (2 sqrt(N(h))) <= t.                                                              (5)
(Use the part of the path between the last visit of h0 and the first later visit of h1; N > 0 inside.)
The family. For x(a) = (cos a, sin a/sqrt(D-1), ...), 0 <= a <= a_D = arccos(D^{-1/2}), the entropy is f(a) = h(cos^2 a), the speed is 1 and
f'(a) = sin(2a) ln((D-1)/tan^2 a) = 2 sqrt(V(cos^2 a)). So for h <= h* the integral of dh/(2 sqrt N) is the difference of the angles a.
Let D <= 46 (D = 2: put a* = a_D, N = V everywhere). Let a* = arccos sqrt(r*) and a^ = arccos sqrt(r^) < a*. f' rises on [0,a^] from 0 and falls on [a^, a*]. Let a_1 < a^ be the point with
f'(a_1) = f'(a*), and t_D := a* - a_1 > 0. For 0 < t <= t_D there is exactly one a with f'(a) = f'(a+t) and a+t <= a*. (D = 2: t_D = pi/4, a_1 = 0.)
Let I0 = [f(a), f(a+t)] and k = f'(a)/2. By Lemma 6 and its proof sqrt N >= k on I0 and sqrt N <= k outside I0. If I = [h0,h1] is longer than I0, then
|I \ I0| > |I0 \ I| and int_I - int_{I0} >= (|I \ I0| - |I0 \ I|)/(2k) > 0, while int_{I0} = t. This contradicts (5). (For D = 2, t = pi/4, k = 0, but I0 is the whole range [0, ln 2] and nothing is to be proved.) So C_D(t) <= f(a+t) - f(a), and the
pair x(a), x(a+t) attains it.
D >= 47: the law with variance N_D of Lemma 7 and the lower-bound argument of Section 3 (classical, commuting) give C_D(t)/t -> 2 sqrt(N_D) as t -> 0, the upper bound being |dh/dt| <= 2 sqrt(N_D); this limit is (K3).
But (f(a+t) - f(a))/t <= max f' = 2 sqrt(delta^2-1) < 2 sqrt(N_D) by Lemma 6. So the formula is false for all small t.
Dbar_d(t) >= C_{d^2}(t): let B = B'Y with dim B' = d and replace the spectrum of rho_y, D = d^2 entries, by a state on AB' that is diagonal in a fixed maximally entangled basis.
Its marginal on B' is maximally mixed, so H(A|B'Y) = sum w_y S(rho_y) - ln d, and the angles do not change. QED

NUMERICAL (sim/numerics.py, all D from 3 to 50, 50 values of t each): for D <= 46 the formula seems to hold for every t < a_D. For D >= 47 it seems to fail only below an angle t_c(D), and there a flag with the
maximally mixed state in both laws improves it. CONJECTURED, not used anywhere.

## 6. Proof of Theorem 3
Let rho_AB commute with 1 x rho_B =: 1 x sum mu_k Q_k (distinct mu_k > 0). Then rho = sum_k w_k rho_k with rho_k on A x Q_k, dim Q_k = n_k, marginal 1/n_k, w_k = mu_k n_k.
With J_k = n_k rho_k: J_k >= 0, Tr_A J_k = 1, and Tr rho (L - c)^2 = sum_k (w_k/n_k) Tr phi_c(J_k).
Claim: if J >= 0 on C^d x C^n and Tr_A J = 1, then (1/n) Tr phi_c(J) <= G' := G_D(c - ln d), D = d^2.
Given the claim, E(Z-c)^2 <= G_D(c - ln d) for all c, and as in Lemma 7 Var(rho) <= N(h) with h = H(A|B) + ln d, so Var <= N_D. It is reached by
the flagged isotropic states at the end of Section 5.
Proof of the claim. The set of J is compact and Tr phi_c(J) is continuous, so take a maximiser J. J > 0: otherwise (1-e)J + e 1/d is allowed, and its eigenvalues e/d on the kernel give
a gain of order e ln^2 e, against changes O(e) elsewhere. So for every Hermitian K with Tr_A K = 0: Tr phi_c'(J) K = 0, that is phi_c'(J) = 1 x M with M Hermitian on C^n.
J commutes with 1 x M. On an eigenspace R of M (dimension m, eigenvalue nu) J restricts to A x R, has marginal 1 there, and all its eigenvalues solve
l^2 + 2l = nu, l = ln x - c. So there are at most two: x >= y, J = xP + y(1-P) on A x R, and if x > y their l-values are -1+k and -1-k with k > 0.
If x = y, then x = 1/d and the block gives d phi_c(1/d), a value of sum phi over the uniform spectrum: d phi_c(1/d) = sum_{D} phi_{c - ln d}(1/D) <= G'.
If x > y: (x-y) Tr_A P = (1 - dy) 1, so Tr_A P = s 1. For a unit vector u in the range of P, s 1 >= Tr_A |u><u|, whose largest eigenvalue is at least 1/d. So 1/d <= s < d.
The value of the block divided by m is W(tau,s) = tau (ln(tau/s) - c)^2 + (1-tau)(ln((1-tau)/(d-s)) - c)^2, tau = sx.
Suppose W(tau0,s0) > G' for some s0 in [1/d,d), s0/d <= tau0 <= 1. On the compact set {1/d <= s <= s0, s/d <= tau <= 1} let (tau,s) maximise W. W(.,1/d) <= G', since
W(tau,1/d) is the sum of phi_{c-ln d} over tau_r with r = tau. So s > 1/d. tau = s/d means x = y = 1/d and W = d phi_c(1/d) <= G', excluded. tau = 1 is excluded since
dW/dtau -> -inf there. So dW/dtau = phi_c'(x) - phi_c'(y) = 0 and x > y, the l-values are -1+k, -1-k, and
  dW/ds = -2 (x l_x - y l_y) = -2 e^{c-1} [e^k(k-1) + e^{-k}(k+1)] = -4 e^{c-1} (k cosh k - sinh k) < 0.
Then a slightly smaller s gives a larger W; the constraint s/d <= tau stays true. Contradiction. QED

## 7. Proof of Theorem 4
An isotropic state has the spectrum (r, b, ..., b) with D = d^2 entries, 0 <= r <= 1, and a maximally mixed marginal; its variance is r(1-r) ln^2(r/b).
For r >= 1/2 the maximum is delta^2-1. For r < 1/2 it is not larger: r -> 1-r keeps r(1-r), and |ln((D-1)r/(1-r))| <= ln((D-1)(1-r)/r) for r <= 1/2 because D >= 2.
For d >= 7 the claim is Lemma 6 with Theorem 3.
For d = 2, 3, 4 take dim B = d, basis |jk>, Phi = sum_{j>=1} |jj>/sqrt(d-1), u1 = sqrt(q)|00> + sqrt(1-q) Phi, u3 = -sqrt(1-q)|00> + sqrt(q) Phi, and
rho = l1 |u1><u1| + l3 |u3><u3| + l2 sum_{j>=1} |j0><j0| + l4 (projector on the remaining d(d-1)-1 dimensions).
rho_B is diagonal: mu_0 = l1 q + l3 (1-q) + (d-1) l2 for |0>, mu_1 = (1-mu_0)/(d-1) for the others. For the variable Z of Lemma 2 the table (probability; lambda; mu) is
 (l1 q; l1; mu0), (l1(1-q); l1; mu1), (l3(1-q); l3; mu0), (l3 q; l3; mu1), ((d-1) l2; l2; mu0), ((d(d-1)-1) l4; l4; mu1).
 d=2: l1 = 0.885, l2 = 0.0885, l3 = 0.0165, l4 = 0.01, q = 0.81:   Var = 1.045172...  against N_4  = 1.023490...
 d=3: l1 = 0.815, l2 = 0.0614, l3 = 0.019, l4 = 27/3125, q = 0.64: Var = 1.934193...  against N_9  = 1.922840...
 d=4: l1 = 0.768, l2 = 0.04, l3 = 0.0204, l4 = 229/27500, q = 0.467: Var = 2.720218... against N_16 = 2.718725...
Each number is a finite expression in logarithms of rationals; both sides are enclosed by interval arithmetic (sim/check_arb.py with Arb, sim/check_intervals.py with mpmath.iv, 30 digits).
For d = 5, 6 take dim B = d+1 with basis |0>, |x>, |1>, ..., |d-1>, Phi as above, and rho block diagonal:
 on span(|00>, |0x>, Phi) eigenvalues l1, l3, l5 with the rows of a rational rotation R as eigenvectors; on each span(|j0>, |jx>), 1 <= j <= d-1, eigenvalues l2, m2 with
 eigenvectors (p,q), (-q,p), p^2+q^2 = 1 rational; eigenvalue l4 on the other d(d-1)-1 dimensions of A x span(|1>,...,|d-1>).
rho_B is the sum of a real 2 x 2 block on span(|0>,|x>) and a multiple of 1 on the rest (Phi has a maximally mixed marginal there, and the terms between |00>, |0x> and Phi have
partial trace 0). So its spectrum needs one square root, and Var is again a finite expression. Data (T gives four rotations in this order: |00>-|0x> plane, |00>-Phi plane, |0x>-Phi plane, multiplied in this order to R, and the last one is (p,q); the program sim/check_arb.py fixes all signs;
rotation parameter T means cos = (1-T^2)/(1+T^2), sin = 2T/(1+T^2); l4 follows from trace 1):
 d=5: (l1,l3,l5,l2,m2) = (727822, 157, 18763, 34189, 164)/10^6,   T = (2981, -4701, -1771, -73137)/10^4;
 d=6: (l1,l3,l5,l2,m2) = (16318, 709277, 180, 24716, 182)/10^6,  T = (2843, -139, 8881, 485)/10^4;  enclosures:
 d=5: Var = 3.451740... against N_25 = 3.433017...;   d=6: Var = 4.097985... against N_36 = 4.082135...   QED
NUMERICAL lower values for V*_d (gradient search, sim/numerics.py, largest dim B tried in brackets): d=2: 1.1453 (20), d=3: 2.0879 (12), d=4: 2.7816 (8), d=5: 3.4647 (8), d=6: 4.1042 (8);
upper bounds arccosh^2 d: 1.7344, 3.1073, 4.2578, 5.2553, 6.1400. For d=2 the values grow slowly with dim B. The exact V*_d is OPEN.
Hence, by Theorem 2, for every d the optimal modulus is strictly larger than the isotropic one for all small t.
At large angles this fails: for t >= arccos(1/d) the isotropic states a = 0 and a = arccos(1/d) (the maximally mixed state) differ by f(arccos(1/d)) - f(0) = 2 ln d, the largest possible value since |H(A|B)| <= ln d.
