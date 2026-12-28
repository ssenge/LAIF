# When does the centre of mass stop being optimal? Planar log-gas with pair exponent a

Marks: PROVED = complete proof here; PROVED, computer-assisted = the proof also uses exact rational integrals from a program and, where stated, interval arithmetic; NUMERICAL = floating point only; CONJECTURED = no proof.

## 0. Setting and results
n >= 2, a > 0, N = n(n-1)/2, V(z) = prod_{i<j}(z_i - z_j), z in C^n = R^{2n}.
mu_a has density proportional to exp(-|z|^2) |V(z)|^a. (The weight exp(-n|z|^2) is a dilation: constants get a factor 1/n.)
E(f) = int |grad f|^2 dmu_a, domain = closure of the smooth functions with compact support off the collision set {V=0}. That set has real
codimension 2 and the weight is bounded near it, so it has capacity zero and bounded Lipschitz functions lie in the domain (logarithmic cut-offs). For the same reason this domain equals the closure of
all smooth compactly supported functions, which is the domain used in [1, 3].
C_n(a) = best constant in Var(f) <= C E(f) for SYMMETRIC f. Real and complex f give the same constant.
Testing with Re(z_1+...+z_n) gives C_n(a) >= 1/2. "Optimal" below means C_n(a) = 1/2, i.e. the centre of mass is an optimiser.
Known: optimal for 0 < a <= 2, every n [1, 2].

Put kappa = kappa_a = 2n-2 + aN, s(a) = (sqrt(a^2+16) - a)/2.

- **Theorem 1 (criterion), PROVED.** Let lambda = lambda_n(a) be the first nonzero eigenvalue, on symmetric functions, of the sphere
  S = {y in C^n: sum y_i = 0, |y| = 1} (dimension 2n-3) with weight |V|^a, and s_1 >= 0 the root of s(s+kappa-2) = lambda.
  Then 1/C_n(a) = 2 min(1, s_1). So optimal iff lambda >= kappa - 1.
- **Theorem 2 (two particles), PROVED.** C_2(a) = 1/(2 min(1, s(a))). Optimal iff a <= 3.
  In R^d, d >= 2, weight exp(-|x_1|^2-|x_2|^2)|x_1-x_2|^a, a >= 0: C = 1/(2 min(1,s)), s^2+(a+d-2)s-2d = 0; optimal iff a <= d+1.
- **Theorem 3 (beyond 2), PROVED.** Optimal for all a <= 2 + g_n/(N(n-1)), g_n = min(2, (n+2)(n-1)/(2(n+1))).
  For n >= 5 this is a <= 2 + 4/(n(n-1)^2). For n = 4 it is a <= 2.1. For n = 3 it holds for a <= 2 + (11.75 - 6 sqrt 3)/6 = 2.2262...
- **Theorem 4 (failure).** Not optimal (a) for a >= 2n(n-1), every n >= 2: PROVED. (b) For n = 3 and every a >= 3.54: PROVED, computer-assisted (exact rationals and interval arithmetic).
  (c) For n = 4, 5, 6 at a = 4: PROVED, computer-assisted (exact rationals).
- **Theorem 5 (uniform failure), PROVED.** Not optimal for every n >= 2 and every a >= 255.
- **Corollary 6 (logarithmic Sobolev), PROVED;** its parts for n = 3, 3.54 <= a < 12 and for n = 4, 5, 6, a = 4 are computer-assisted, as they rest on 4(b), 4(c). See Section 6.
- NUMERICAL: for n = 3 the switch is near a = 3.067. CONJECTURED: for every n one single switch point a_c(n), and a_c(n) -> 4 (Section 7).

## 1. Proof of Theorem 1
*Splitting.* z = (c, y) with c = (z_1+...+z_n)/sqrt n and y in Y = {sum y_i = 0} = C^{n-1}. V depends on y only, so mu_a = gamma(dc) x nu_a(dy), gamma with
density e^{-|c|^2}/pi and Poincare constant 1/2. If f is symmetric, then f(c,.) is symmetric in y for each c. Var f = E_c Var_y f + Var_c E_y f <=
max(C(nu_a), 1/2) E(f), where C(nu_a) is the constant of nu_a on symmetric functions. Both values are attained as lower bounds, so C_n(a) = max(1/2, C(nu_a)).

*Sphere.* On S with surface measure weighted by |V|^a, let X = grad_S log|V|, F = |V|^{a/2} f. By (3.1) below (with base weight 1, b = a/2)
the energy of f is at least int |grad_S F|^2 - const int F^2. So sets bounded in energy norm are precompact (Rellich) and the spectrum is discrete.
The set {V != 0} in S is connected, so the kernel is the constants.

*Radius.* D = 2n-2 is the real dimension of Y; in polar coordinates nu_a is r^{kappa-1}e^{-r^2}dr times the weighted sphere. Expand f = sum R_j(r)Y_j in
eigenfunctions with eigenvalues lambda_j. With s_j(s_j+kappa-2) = lambda_j, s_j >= 0, and R = r^{s_j}T, integration by parts gives
int (R'^2 + lambda_j R^2/r^2) r^{kappa-1}e^{-r^2} dr = int (T'^2 + 2 s_j T^2) r^{2s_j+kappa-1}e^{-r^2} dr >= 2 s_j int R^2 r^{kappa-1}e^{-r^2}dr,
with equality for T = 1. For lambda_j = 0 and R orthogonal to 1 the Laguerre operator gives the factor 4. As s_j increases with lambda_j, 1/C(nu_a) = 2 min(s_1, 2).
(On functions with s_1 > 2 the radial value 4 decides, which does not matter because of the 1/2.) Finally s_1 >= 1 iff lambda >= kappa-1. QED

## 2. Proof of Theorem 2
n = 2, or two particles in R^d: y runs in R^d with weight |y|^a, constant on the sphere S^{d-1}; symmetric means even. kappa = d+a. The first even spherical
harmonics have degree 2, lambda = 2d (d >= 2). s(s+a+d-2) = 2d, and s >= 1 iff 2d >= a+d-1. For d = 2: s^2 + a s - 4 = 0 and a <= 3. The proof of Theorem 1 applies
word for word (a = 0 is the Gaussian case, where points have zero capacity as well). QED
The optimisers beyond the threshold are the second-order harmonics times |y|^{s-2}; for d = 2, Re (z_1-z_2)^2 |z_1-z_2|^{s-2}.

## 3. Proof of Theorem 3
**3.1 Changing the exponent.** On S let X = grad_S log|V|. On Y, log|V| is harmonic off {V=0} and equals N log r plus a function of y/|y|, so
Delta_S log|V| = -N(D-2) = -N(2n-4). For f smooth with support off {V=0}, base exponent a', b real, F = f|V|^b, integration by parts gives

int |grad_S f|^2 |V|^{a'+2b} = int { |grad_S F|^2 + (b^2 + a'b)|X|^2 F^2 - bN(2n-4) F^2 } |V|^{a'}, and int f^2|V|^{a'+2b} = int F^2|V|^{a'}.   (3.1)

Take a' = 2, b = (a-2)/2 > 0 and drop the |X|^2 term. By min-max for the second eigenvalue on symmetric functions, lambda(a) >= lambda(2) - bN(2n-4).
Also kappa_a - 1 = kappa_2 - 1 + 2bN. So a is optimal as soon as b N(2n-2) <= g with g := lambda(2) - (kappa_2 - 1), i.e. a <= 2 + g/(N(n-1)).
It remains to show g >= g_n. From here on a = 2, kappa = kappa_2 = n^2+n-2 = (n+2)(n-1).

**3.2 Phase sectors.** The rotation y -> e^{it}y commutes with everything. Let Y_0 be a symmetric eigenfunction on S, not constant, with f(e^{it}y) = e^{imt}f(y);
by conjugation m >= 0. Let s be its exponent and f = |y|^s Y_0(y/|y|) on Y, so E(f) = 2s ||f||^2 by 3.1/Section 1 (T = 1). We bound s from below for each m.

Use orthonormal complex coordinates y_1,...,y_{n-1} of Y obtained by a real orthogonal map, d_k = d/dy_k, db_k = d/d(conj y_k).
E(f) = 2||df||^2 + 2||db f||^2. With G = Vf and the Gaussian weight e^{-|y|^2}, ||db f||_nu = ||db G|| (up to the common normalisation) and
||db G||^2 = sum_{j>=0} j ||Pi_j G||^2, Pi_j the Landau levels, Pi_0 the projection to holomorphic functions. In the same way, with conj(V) f,
||d f||^2 = sum_j j ||Pi'_j (conj(V) f)||^2, Pi'_0 the projection to antiholomorphic functions. (G vanishes near {V=0} on the core, then pass to the closure.)

The Pi_j commute with permutations and phases. An antisymmetric holomorphic function on Y is V times a symmetric one. So Pi_0(Vf) = V h with h in
H_m = symmetric holomorphic polynomials on Y, homogeneous of degree m. For m >= 1, Pi'_0(conj(V) f) = conj(V k) with k of degree -m, hence 0.
- m = 0: H_0 = constants and f is orthogonal to 1, so both level-0 parts vanish and E(f) >= 4||f||^2: s >= 2.
- m >= 1: let P be the projection to H_m, P' = conj(V)^{-1} Pi'_1 conj(V). Then ||db f||^2 >= ||f - Pf||^2 and ||df||^2 >= ||f||^2 + ||f - P'f||^2. Since
  ||P+P'|| = 1 + ||PP'|| for two orthogonal projections, E(f) >= 2||f||^2 (2 - c_m) with c_m = ||P'|_{H_m}||. Hence **s >= 2 - c_m** (c_m = 0 if H_m = 0). H_1 = 0.

**3.3 The levels of h conj(V).** Write A_k = y_k - db_k (this is the adjoint of d_k). It commutes with db_l, and y_k = A_k + db_k. So for h in H_m, by Taylor,
h conj(V) = sum_beta (1/beta!) A^beta (d^beta h)(db) conj(V). The terms with |beta| = j span level j, terms with different beta are orthogonal, and
||A^beta q||^2 = beta! ||q||^2 for antiholomorphic q. Let T_j be the squared norm of the level j part.
- T_0 = 0 for m >= 1: h(db)conj(V) is antisymmetric of degree N-m < N.
- T_1 = sum_l ||g_l||^2, g_l = (d_l h)(db) conj(V).   T_2 = (1/2) sum_{k,l} ||q_{kl}||^2, q_{kl} = (d_k d_l h)(db) conj(V).
- c_m^2 = max over h of T_1/(T_1+T_2+...).

*m = 2.* H_2 is spanned by h = sum y_k^2. T_1 = 4 sum ||db_k conj(V)||^2 = 4N||V||^2 (the sum counts the degree), T_2 = 2(n-1)||V||^2. So c_2^2 = n/(n+1).

*m >= 3.* Euler's identity for d_l h gives (m-1) g_l = sum_k db_k q_{kl}. On antiholomorphic functions the adjoint of db_k is multiplication by conj(y_k), and
sum_k ||conj(y_k) g_l||^2 = (deg g_l + n-1)||g_l||^2 = (N-m+n)||g_l||^2. By Cauchy-Schwarz
(m-1) T_1 = sum_{k,l} <q_{kl}, conj(y_k) g_l> <= (2T_2)^{1/2} ((N+n-m)T_1)^{1/2}, so (m-1)^2 T_1 <= 2(N+n-m) T_2 (if m-1 > N then T_1 = 0). Hence
1 - c_m^2 >= (m-1)^2/((m-1)^2 + 2(N+n-m)) >= 4/(4+2(N+n-3)) = 4/(n^2+n-2) = 4/kappa.

**3.4 End.** lambda - (kappa-1) = s(s+kappa-2) - (kappa-1) = (s-1)(s+kappa-1) >= (s-1)kappa when s >= 1, and s-1 >= 1-c_m >= (1-c_m^2)/2.
So lambda - (kappa-1) >= kappa/(2(n+1)) for m = 2, >= 2 for m >= 3, and >= kappa+1 for m = 0. The minimum is at least g_n. With N(n-1) = n(n-1)^2/2 the theorem follows.
For n = 3 (kappa = 10): m = 2 gives s >= 2 - sqrt(3)/2, lambda >= s(s+8) = 20.75 - 6 sqrt 3. m = 3: h = u^3+v^3 with V = u^3-v^3 gives T = (0, 648, 648, 144), c_3^2 = 9/20,
s >= 1.329. m >= 4: 1-c_m^2 >= 9/13, s >= 1.44. The minimum is at m = 2, so g >= 11.75 - 6 sqrt 3. QED
Check: sim/gapcheck.py confirms sum T_j = ||h V||^2, T_0 = 0 and the inequality in exact arithmetic for n = 3, 4.

Remark (not used in the theorems). lambda is continuous in a > 0. Take base exponent 0 and b = a/2 in (3.1), and put t = a^2/4. On the fixed core of smooth symmetric functions supported off {V=0}, the form
q_t(F) = int |grad_S F|^2 + t int |X|^2 F^2 is affine in t, and its two lowest eigenvalues are aN(n-2) and lambda(a) + aN(n-2). The sum of the two lowest eigenvalues is an infimum of affine functions of t (the trace of q_t
over two-dimensional subspaces), so lambda(a) + aN(2n-4) is concave in t, finite, hence continuous for t > 0. So the first loss of optimality happens at a point where lambda = kappa-1.

## 4. Proof of Theorem 4
**(a)** On S write V = |V|e^{i theta}, X as in 3.1, and test with g = |V|^q cos(2 theta) = Re(V^2)|V|^{q-2}, q > 0. It is symmetric, has mean zero (phase rotation) and
finite energy (near a collision it is bounded and tends to 0; replace it by its truncation at small |g|).
On Y the gradients of theta and log|V| have equal length and are orthogonal; theta has no radial derivative and log|V| has radial derivative N. So on S
|grad_S theta|^2 = |X|^2 + N^2. Averaging over the phase, int |grad_S g|^2|V|^a = (1/2) int |V|^{a+2q} {(q^2+4)|X|^2 + 4N^2}, int g^2|V|^a = (1/2) int |V|^{a+2q}.
For A > 0, 0 = int div_S(|V|^A X) = int |V|^A (A|X|^2 - N(2n-4)) (no boundary term, since the flux through a tube of radius r is O(r^A)). Hence

lambda <= 4N^2 + N(2n-4)(q^2+4)/(a+2q).   (4.1)

The minimum over q is at q^2+aq-4 = 0, q = s(a), where the last fraction equals s(a). So lambda <= 4N^2 + N(2n-4)s(a). For a >= 4N we have s(a) < 4/a <= 1/N and
lambda < 4N^2 + 2n-4 < aN + 2n-3 = kappa - 1 for n >= 3; for n = 2, lambda <= 4 < a+1. By Theorem 1 the centre of mass is not optimal. 4N = 2n(n-1). QED

**(b)** For h symmetric holomorphic, homogeneous of degree m >= 1 on Y, test on S with Re h. Averaging over the phase:
lambda <= (2 int |dh|^2|V|^a - m^2 int |h|^2|V|^a)/int |h|^2|V|^a. So optimality fails if 2 int|dh|^2|V|^a < (kappa-1+m^2) int |h|^2|V|^a.   (4.2)
n = 3: orthonormal coordinates u, v diagonalising the cyclic shift give V = const (u^3 - v^3) and the symmetric h = u^3+v^3, |dh|^2 = 9(|u|^4+|v|^4), kappa = 4+3a. Put
e(a) = avg 18(|u|^4+|v|^4)|u^3-v^3|^a, y(a) = avg |u^3+v^3|^2|u^3-v^3|^a. Failure holds if e(a) < (3a+12) y(a).
At even a both are rational numbers (sim/exact.py: monomials are orthogonal on S with avg |u^i v^j|^2 = i!j!/(i+j+1)!).
Both are log-convex in a (Hoelder). So between even l and l+2, log e is at most its chord, and log y is at least the chord through l-2, l extended to the right and the chord
through l+2, l+4 extended to the left. log(3a+12) is concave. So each lower bound for log((3a+12)y/e) is concave in a, and it is enough to check its two end points on a piece.
sim/intervals.py does this with rigorous interval enclosures of the logarithms of the exact rational values: the margin is at least 0.000307 on [3.54, 4] and at least 0.0923 on [4, 14].
The separately written program sim/check_independent.py (part A) gives the same bounds. For a >= 12 use (a). QED (computer-assisted)

**(c)** For h = p_2 = sum y_k^2 we have |dh|^2 = 4|y|^2, and (4.2) in Gaussian form reads: failure if int |p_2|^2 dnu_a > 2 kappa(kappa+2)/(kappa+3)
(int |y|^2 dnu_a = kappa/2 and int |p_2|^2 dnu_a = (kappa/2)(kappa/2+1) avg_S). At a = 4 the exact values of int |p_2|^2 are
n = 3: 344/11, n = 4: 4650/79, n = 5: 5665848/59941, n = 6: 209558300/1516387; divided by the right side: 1.0316, 1.0117, 1.0043, 1.0008. All four exceed 1. QED (computer-assisted: the fractions come from exact expansions of V^2 in sim/exact.py)

## 5. Proof of Theorem 5
By 4(a) we may assume a >= 255 and n >= 12. Put eta = 0.04, s = sqrt(a) e^{-1/2-eta} (a length, not the exponent above), rho = s/3, j = 2.4048... the first zero of J_0.

**5.1 Close pairs are rare.** Let P = expected number of pairs with |z_i-z_j| < s. Then P <= 0.00043 n.
Fix all points except z_1, z_2, let G be the log-density, u = z_1-z_2, |u| < s. Move z_1 -> z_1+xi, z_2 -> z_2-xi with xi uniform on the circle |xi| = sqrt(a)/2.
On average |z_1|^2+|z_2|^2 grows by 2|xi|^2 = a/2; each log|z_i - z_k| does not decrease (subharmonic); log|u+2xi| has average log sqrt(a) as |u| < sqrt(a). So
G(z_1,z_2) <= avg G(z_1+xi,z_2-xi) + a/2 - a log(sqrt(a)/|u|) <= avg G(z_1+xi, z_2-xi) - a eta. By Jensen e^G <= e^{-a eta} avg e^{G(z_1+xi,z_2-xi)}. Integrate over |u| < s
and substitute (the shift preserves Lebesgue measure): with v = u+2xi, a given v is reached only from xi with |v-2xi| < s, a fraction at most arcsin(s/sqrt a)/pi < 0.199 of the
circle, and |v| < sqrt(a)+s. Hence P <= 0.199 e^{-a eta} P_L, P_L = expected number of pairs with distance < L = sqrt(a)+s.
Tile the plane by half-open squares of side s/sqrt 2; two points in one square have distance < s. Squares containing points at distance < L from a point of a given square lie in a disc of
radius L+1.5s about its centre, so there are at most M = 2 pi (sqrt(a)/s + 2.5)^2 < 112 of them. With N_c points in square c, P_L <= (M/2) E sum N_c^2 <= 56 (n + 2P).
So P <= 11.2 e^{-10.2}(n+2P) <= 0.00042(n+2P), which gives P <= 0.00043 n. (P <= n^2 is finite, so it may be absorbed.)

**5.2 Test functions.** phi(w) = J_0(j|w|/rho) for |w| < rho, 0 otherwise; 0 <= phi <= 1, int |grad phi|^2 = (j/rho)^2 Phi, Phi = int phi^2, int phi = (2/(j J_1(j))) Phi < 1.603 Phi.
For x in the plane let f_x(z) = N(x) = sum_i phi(z_i - x), a symmetric Lipschitz function. If the centre of mass were optimal, 2 Var(f_x) <= E(f_x) for all x. Integrating over x,
2 int Var(f_x) dx <= n (j/rho)^2 Phi.   (5.1)
E f_x depends only on |x| because mu_a is rotation invariant. For a fixed configuration let Nbar(x) be the average of N over the circle of radius |x|; it is the best radial approximation. So
int Var(f_x) dx >= E int (N - Nbar)^2 dx.   (5.2)

**5.3 Separated points.** Claim: for points z_1..z_k with mutual distances >= s, int (N-Nbar)^2 >= (1/3)(k-1) Phi.
The discs B(z_i, s/2) are disjoint and rho < s/2, so N(x)^2 = sum phi(z_i-x)^2 and int N^2 = k Phi. Fix R > 0, let 2 alpha_i(t) be the angle of the part of the circle |x| = R in B(z_i,t).
If the circle is not contained in B(z_i, s/2) and meets B(z_i,rho), then with r = |z_i|, sin^2(alpha_i(t)/2) = (t^2-(R-r)^2)/(4Rr) for t = rho and t = s/2.
The quotient of the two sines is at most rho/(s/2) = 2/3, and x/sin(x/2) increases on (0,pi], so alpha_i(rho) <= (2/3) alpha_i(s/2). If this holds for all i, disjointness gives
that N is nonzero on at most 2/3 of the circle, and by Cauchy-Schwarz Nbar^2 <= (2/3) avg N^2 on it. If the circle lies in B(z_i,s/2), then 0 is in that disc,
so i is the same for all such R, N = phi(z_i - .) on the circle, and Nbar^2 <= avg phi(z_i-.)^2. Together int Nbar^2 <= (2/3) k Phi + (1/3) Phi. This is the claim.

**5.4 All configurations.** Let B be the set of points having another point at distance < s, b = |B|, E b <= 2P <= 0.00086 n. Write N = N_G + N_B for the points outside and inside B, Q = 1 - (angular average).
||QN||^2 = ||QN_G||^2 + 2<N_G,N_B> - 2<Nbar_G,Nbar_B> + ||QN_B||^2 >= (1/3)(n-b-1)Phi - 2 int Nbar_B, because N_G <= 1 (at most one term is nonzero). int Nbar_B = b int phi < 1.603 b Phi. So
E int (N-Nbar)^2 >= Phi {(n-1)/3 - 3.54 E b} >= Phi {(n-1)/3 - 0.00305 n}.

**5.5 End.** (5.1) would give 2{(n-1)/3 - 0.00305 n} <= 9 j^2 n/s^2 = 9 j^2 e^{1.08} n/a < 153.3 n/255 < 0.6012 n, i.e. 0.0593 n <= 2/3, n <= 11.3. This contradicts n >= 12. All bounds improve with a. QED

Remark. The same proof gives failure for a >= 240 once n >= 60. The main term alone cannot give less than (27/2) e j^2 = 212.2...; this value itself is not reached, because the pair term in 5.1 needs a eta large.

## 6. Corollary 6 (logarithmic Sobolev constant), PROVED
Let K_n(a) be the best constant in Ent(f^2) <= K E(f) for symmetric f. Inserting 1 + eps f gives K_n(a) >= 2 C_n(a). So:
- K_n(a) >= 1 always, and K_n(a) > 1 strictly whenever the centre of mass is not optimal: n = 2 and a > 3; n = 3 and a >= 3.54 (computer-assisted for a < 12); n = 4, 5, 6 and a = 4 (computer-assisted); every n and a >= min(2n(n-1), 255).
- K_2(a) >= max(1, 1/s(a)), which grows like a/4. For every n, by (4.1) and s_1 <= lambda/(kappa-2), K_n(a) >= (aN+2n-4)/(4N^2+N(2n-4)s(a)), so K_n(a) grows at least linearly in a.
The value 1 is the constant of the centre of mass alone (Gaussian). Whether K_n(a) = 1 in the range of Theorem 3 is OPEN, also for n = 2.

## 7. What is not proved
- NUMERICAL (sim/n3.py, Rayleigh-Ritz on S^3): n = 3, s_1 = 1.174 at a = 2, 1.0085 at a = 3, 0.95 at a = 3.5; the first crossing is in the sector m = 2 near a = 3.067 (basis degrees 8, 10, 12: 3.0698, 3.0674, 3.0673); from about a = 3.4 on m = 3 is lowest.
  The interval 2.226 < a < 3.54 is open for n = 3. A certified lower bound of lambda on S^3 would be needed.
- CONJECTURED: a_c(n) -> 4. Heuristic: for large n all functions Re sum z_i^m tie with the centre of mass at leading order. For m = 2 the next order of int |p_2|^2 - 2 kappa(kappa+2)/(kappa+3) is (a-4)n,
  if one uses the standard large-n expansion of the free energy (order n^2 and n terms). At a = 4 the exact ratios in 4(c) fall to 1.0008 at n = 6, so a term of order sqrt(n) with negative sign is to be expected.
- Theorem 3 has a range that shrinks with n. Whether some a > 2 is optimal for ALL n is open.
- It is not shown for n >= 3 that the optimal set of a is an interval.

## References
[1] arXiv 2608.19358 (a = 2, open problem 1.15). [2] arXiv 2608.24863 (Proposition 4.6: 0 < a <= 2). [3] arXiv 2608.17437 (a = 2).
