# The l^p Stam inequality for finite free additive convolution

Marks: PROVED (complete proof here, using the cited facts F1 to F7), CONJECTURED, NUMERICAL.

## 0. Setting and results
f, g, h = f [+]_n g are monic real-rooted polynomials of degree n >= 2 with ordered root vectors alpha, beta, gamma; h(x) = (1/n!) sum_pi prod_j (x - alpha_j - beta_pi(j)).
Score: s(f)_i = sum_{j != i} 1/(alpha_i - alpha_j) (simple roots). Phi_p(f) = sum_i |s(f)_i|^p and I_p(f) = Phi_p(f)^{-1/(p-1)}, with I_p(f) = 0 if f has a multiple root. Always 1 < p <= 2.
The inequality in question is

    (S)   I_p(f [+]_n g) >= I_p(f) + I_p(g).

A vector u is *centred* if sum u_i = 0, and *balanced* if the multisets {u_i} and {-u_i} agree. Scores are centred. The score of a polynomial whose roots are symmetric about a point is balanced.
For centred u and s > 0 put

    T_s(u) = sum_j (u_j/s)/(1+u_j^2/s^2),    S_s(u) = sum_j (u_j/s)^2/(1+u_j^2/s^2),    rho(u) = sup_{s>0} |T_s(u)|/S_s(u)   (u != 0).

**Theorem 1 (PROVED).** (S) holds for all pairs in every degree n <= 5, and it is strict if p < 2 and f, g have simple roots.
**Theorem 2 (PROVED).** (S) holds in every degree n if the score of f is balanced, in particular if f is symmetric about a point; g is arbitrary. It is strict if p < 2 and f, g have simple roots.
More generally (S) holds if rho(s(f)) rho(s(g)) <= 1/2. It also holds if g(x) = (-1)^n f(c - x) for some real c.
**Theorem 3 (PROVED).** For all n, all pairs and 1 < p <= 2: I_p(f [+]_n g) >= (I_p(f) + I_p(g))/(1 + eta_p), where

    eta_p = sup_{x>0} [ sinh x - sinh((p-1)x)/(p-1) ] / sinh(px) < 1,   eta_2 = 0.

**Theorem 4 (PROVED).** Phi_p(f') <= ((n-1)/n)^{2-p} ((n-2+eta_p)/n)^{p-1} Phi_p(f) for n >= 3 and simple roots; eta_p can be replaced by 0 if the score of f is balanced.
**Theorem 5 (PROVED).** The inequality of Theorem 3, and (S) if one conjugate variable has a symmetric law or for a law and its mirror image, hold (without a strictness claim) for free convolution of compactly supported measures (Section 7).
**Theorem 6 (PROVED).** The stronger statement ||Ju + J'v||_p^p <= ||u||_p^p + ||v||_p^p for ALL centred u, v (J, J' the Jacobians below) holds for n <= 5 and fails for n = 12, p = 1.7; for each fixed p in (1,2) it fails for all large n.
**Theorem 7 (PROVED).** The stronger superadditivity of ||s(f)||_p^{-2}, conjectured in [4] for all n and p in (1,2], fails for n = 4, p = 3/2 at f = g = x(x-1)(x-2)(x-3).

Known before: p = 2 for all n [1]; n = 2 [4]; n = 3 [3, 4]; failure for p > 2 [2]. For n = 3 the proof below needs no computer.

## 1. Facts used
For simple alpha, beta let A = d gamma/d alpha, B = d gamma/d beta and J(u+v) := Au + Bv for (u,v) in R^n x R^n (complex vectors by linearity).
- F1 [1, Lemma 3.2]: A s(f) = B s(g) = s(h). Hence s(h) = J(t s(f), (1-t) s(g)) for every real t.
- F2 [1, Lemma 3.4, Theorem 2.14]: A, B are doubly stochastic, and h has simple roots if f or g has.
- F3 [1, Prop. 5.3]: ||Au+Bv||_2^2 <= ||u||_2^2 + ||v||_2^2 for centred u, v.
- F4 (Helton-Vinnikov, [1, Theorem 2.11]): a polynomial q(x,s,t), homogeneous of degree n, monic in x and hyperbolic in the direction (1,0,0) is det(x - sG - tW) with Hermitian n x n matrices G, W.
- F5 (Hadamard-type bound for permanents, [5, Theorem 1.1]): |per F| <= n! n^{-n/2} prod_j ||F_j||_2 for a complex n x n matrix with rows F_j (or columns F_j).
- F6 [1, Lemmas 3.3, 3.5, 5.4, 5.5]: the Jacobian D of alpha -> roots of f' is nonnegative, (n-1) x n, row sums 1, column sums (n-1)/n, D s(f) = s(f'), and ||Du||_2^2 <= ((n-2)/n) ||u||_2^2 for centred u.
- F7 [6]: subordination for free convolution, see Section 7.

**Lemma 1.1 (reduction).** Let f, g have simple roots, t = I_p(f)/(I_p(f)+I_p(g)), u = t s(f), v = (1-t) s(g). Then N := ||u||_p^p + ||v||_p^p = (I_p(f)+I_p(g))^{-(p-1)}.
So ||Au+Bv||_p^p <= K^{p-1} N implies I_p(h) >= (I_p(f)+I_p(g))/K.
Proof. t^p Phi_p(f) = I_p(f)^p I_p(f)^{-(p-1)} (I_p(f)+I_p(g))^{-p} = I_p(f) (I_p(f)+I_p(g))^{-p}, the same for g, and add. By F1, Au+Bv = s(h). []

**Multiple roots.** If both f and g have multiple roots, (S) is trivial. If only f has, take f_m -> f with simple roots. By F1, F2 and convexity Phi_p(f_m [+] g) <= Phi_p(g), and h has simple roots,
so the limit gives I_p(h) >= I_p(g) (this monotonicity is also [4, Remark 6.1]). This is (S). From now on all roots are simple.

## 2. From the Jacobian to the roots of a convolution
For real vectors u, v let Omega(u,v) be the root vector of P_u [+]_n P_v, where P_u(x) = prod(x - u_j).

**Lemma 2.1 (PROVED).** For all simple alpha, beta, all real u, v and p >= 1: ||Au+Bv||_p <= ||Omega(u,v)||_p.
Proof. q(x,s,t) = (1/n!) sum_pi prod_j (x - s(alpha_j+beta_pi(j)) - t(u_j+v_pi(j))) is the convolution of the polynomials with roots s alpha + t u and s beta + t v. It is homogeneous, monic in x, and real-rooted in x for all real s, t.
By F4, q = det(x - sG - tW). In a basis where G is diagonal, G = diag(gamma) with distinct entries. The eigenvalues of G + tW are Omega(alpha+tu, beta+tv); first order perturbation at t = 0 gives (Au+Bv)_i = W_ii.
With s = 0, t = 1: the eigenvalues of W are Omega(u,v). The diagonal of a Hermitian matrix is majorised by its eigenvalues (Schur), and y -> sum |y_i|^p is convex and symmetric. []

**Lemma 2.2 (PROVED).** For 0 < p < 2 there is C_p > 0 with |y|^p = C_p int_0^oo log(1+y^2/s^2) s^{p-1} ds for real y.
Hence, for every monic real-rooted P with roots y_i: sum_i |y_i|^p = 2 C_p int_0^oo log( |P(is)| / s^n ) s^{p-1} ds.
Proof. The integral converges (integrand O(s^{p-3}) at infinity, O(s^{p-1}|log s|) at 0); substitute s = |y| r. And |P(is)|^2 = prod(s^2+y_i^2). []

**Lemma 2.3 (PROVED).** Let u, v be real, s > 0, tau = u/s, sigma = v/s, H = P_u [+]_n P_v. Put

    E_s(u,v) = |H(is)| s^n / ( |P_u(is)| |P_v(is)| ),    m_j = (2 tau_j T_s(v) - tau_j^2 S_s(v)) / (n (1+tau_j^2)).

Then 1 + m_j > 0, E_s(u,v)^2 <= prod_j (1+m_j), sum_j m_j = (2 T_s(u)T_s(v) - S_s(u)S_s(v))/n, and the same holds with u and v exchanged.
Proof. With a = u_j/(is-u_j), b = v_k/(is-v_k): (is-u_j)(is-v_k)(1-ab) = (is-u_j)(is-v_k) - u_j v_k = is(is-u_j-v_k).
So (is)^n H(is) = P_u(is) P_v(is) (1/n!) per(M), M_jk = is(is-u_j-v_k)/((is-u_j)(is-v_k)). By F5 for rows, E_s^2 <= prod_j (1/n) sum_k |M_jk|^2. Finally

    |M_jk|^2 = (1+(tau_j+sigma_k)^2)/((1+tau_j^2)(1+sigma_k^2)) = 1 + (2 tau_j sigma_k - tau_j^2 sigma_k^2)/((1+tau_j^2)(1+sigma_k^2)) > 0,

and averaging over k gives 1+m_j; the sum over j is immediate. []

**Proposition 2.4 (criterion, PROVED).** Let u, v be centred, not both 0. If E_s(u,v) <= 1 for all s > 0, then for 1 <= p <= 2 and all simple alpha, beta: ||Au+Bv||_p^p <= ||Omega(u,v)||_p^p <= ||u||_p^p + ||v||_p^p.
The second inequality holds for 0 < p < 2 too, and it is strict for 0 < p < 2 if u != 0 and v != 0.
The hypothesis E_s <= 1 is satisfied for each s with 2 T_s(u) T_s(v) <= S_s(u) S_s(v).
Proof. For p < 2 use Lemma 2.1 and Lemma 2.2 for H, P_u, P_v: ||Omega||_p^p - ||u||_p^p - ||v||_p^p = 2C_p int log(E_s) s^{p-1} ds <= 0; p = 2 by continuity.
Last claim: log(1+m) <= m, so 2 log E_s <= sum m_j <= 0. Strictness: for centred u, sum tau_j = 0 gives T_s(u) = -sum tau_j^3/(1+tau_j^2) = O(s^{-3}),
while S_s(u) ~ ||u||_2^2/s^2. So 2 T_s(u)T_s(v) - S_s(u)S_s(v) < 0 for all large s, thus E_s < 1 there. []

**Proof of Theorem 2.** By Lemma 1.1 with K = 1 we need the hypothesis of 2.4 for u = t s(f), v = (1-t) s(g).
(i) Balanced: T_s(u) = 0 for all s since y/(1+y^2) is odd. (ii) rho(cu) = rho(u) for c > 0, so rho(s(f)) rho(s(g)) <= 1/2 gives 2|T_s(u)T_s(v)| <= S_s(u)S_s(v).
(iii) Mirror image: the entries of s(g) are the negatives of those of s(f), I_p(f) = I_p(g), t = 1/2, so T_s(v) = -T_s(u) and the product is <= 0. Strictness from 2.4. []

## 3. Degrees n <= 5
Theorem 1 follows from Lemma 1.1, Proposition 2.4 and

**Proposition 3.1 (PROVED).** If n <= 5 and u, v are centred, then E_s(u,v) <= 1 for all s > 0.

Notation for a centred tau in R^n, k > 0: T = sum tau_j/(1+tau_j^2), S = sum tau_j^2/(1+tau_j^2). Let x_1, ..., x_m (m = n-1) be the positive entries, padded by zeros, and y_1, ..., y_r the absolute values of the negative entries;
if tau != 0, there is at least one negative entry, so at most m positive ones. X := sum x_i = sum y_l. With

    pi(x) = (x - k x^2)/(1+x^2) = (x+k)/(1+x^2) - k,     nu(y) = (y + k y^2)/(1+y^2) = k + (y-k)/(1+y^2):    T - kS = sum pi(x_i) - sum nu(y_l).

Facts (elementary calculus):
(a) max_{x>=0} pi = M_k := (sqrt(1+k^2) - k)/2, at x* = sqrt(1+k^2) - k; pi decreases on [x*, oo). Also pi(x) <= x.
(b) pi is concave where x^3 + 3k x^2 - 3x - k <= 0. On x >= 0 this set is an interval [0, c_k], because the cubic has exactly one positive zero (one sign change of the coefficients).
(c) sum_l nu(y_l) >= min(X, nu(X)). Proof: y - nu(y) = y w(y), w(y) = y(y-k)/(1+y^2). w <= 0 on [0,k], and w is increasing on [k,oo), as its derivative has the sign of k y^2 + 2y - k >= 0 there.
So w(y_l) <= max(0, w(X)), and sum (y_l - nu(y_l)) <= X max(0, w(X)) = max(0, X - nu(X)).
If the minimum in (c) is X, then T - kS <= sum x_i - X = 0. So for T <= kS it is enough to show sum pi(x_i) <= nu(X), and only for X > k (for X <= k, nu(X) >= X).
(d) If all x_i <= c_k, then sum pi(x_i) <= m pi(X/m) by concavity. And m pi(X/m) <= nu(X) for all X >= 0 as soon as k >= (m-1)/(2 sqrt m).
Proof of the second part, z = X/m: the claim is (1-kz)(1+m^2z^2) <= (1+mkz)(1+z^2), i.e. (m-1) z <= k + m k z^2 after dividing by (m+1)z; the discriminant (m-1)^2 - 4mk^2 is <= 0.

**Lemma 3.2 (n <= 4, PROVED).** |T| <= S/sqrt 2 for centred tau in R^n, n <= 4.
Proof. Adding zeros changes nothing, so n = 4, m = 3; by tau -> -tau it is enough to show T <= kS, k = 0.70711. (m-1)/(2 sqrt m) = 0.5774 < k. The cubic in (b) at 0.83 is 0.572+1.462-2.49-0.708 < 0, so c_k > 0.83.
M_k = (1.22475-0.70711)/2 < 0.2589.
Case X <= 0.83: all x_i <= c_k; use (d). Case 0.83 < X <= 13: sum pi <= 3 M_k < 0.7767. nu(X) = k + (X-k)/(1+X^2), and (X-k)/(1+X^2) increases then decreases, with values 0.0727 at 0.83 and 0.0723 at 13, so nu(X) >= 0.779.
Case X > 13: some x_i > 4.3 with pi(4.3) = (4.3-13.074)/19.49 < -0.45, so sum pi < 0.52-0.45 < k <= nu(X). []

So for n <= 4: 2|T_s(u)T_s(v)| <= S_s(u)S_s(v), and Proposition 3.1 follows from the last claim of 2.4.

**Lemma 3.3 (n = 5, PROVED).** |T| <= (3/4) S for centred tau in R^5.
Proof. m = 4, k = 3/4 = (m-1)/(2 sqrt m), M_k = (1.25-0.75)/2 = 1/4. The cubic in (b) at 1.09 is 1.2951+2.6733-3.27-0.75 < 0, so c_k > 1.09. If all x_i <= 1.09, use (d).
Otherwise X > 1.09 and one x_i > 1.09, with pi(x_i) <= pi(1.09) = 0.1989/2.1881 < 0.0910; so sum pi < 0.8410. For 1.09 < X <= 10: (X-k)/(1+X^2) >= min(0.34/2.1881, 9.25/101) > 0.0915, so nu(X) > 0.8415.
For X > 10 some x_i > 2.5 with pi(2.5) = -2.1875/7.25 < -0.30, so sum pi < 0.75-0.30 < k <= nu(X). []

**Lemma 3.4 (n = 5, PROVED).** If tau in R^5 is centred, tau != 0 and T >= (2/3) S, then some negative entry -y of tau has 0.92 <= y <= 10, and omega(y) := (y^2 + 4y/3)/(1+y^2) satisfies omega(y)^2 > 1.25.
Proof. k = 2/3, M_k = (1.20185...-0.66667)/2 < 0.2677. Assume no negative entry has y in [0.92, 10].
(A) Some y_l > 10. Then sum nu >= nu(y_l) >= k > 0.66, X > 10, some x_i > 2.5 with pi(2.5) = (2.5-4.1667)/7.25 < -0.22, so sum pi < 0.804-0.22 < 0.59. So T < kS, a contradiction.
(B) All y_l < 0.92. If all y_l <= 2/3 then nu(y_l) >= y_l and sum nu >= X > sum pi, since pi(x) < x for x > 0. So some y_l > 2/3 and X > 2/3.
nu(y)/y = (1+ky)/(1+y^2) first increases and then decreases on y >= 0, so on [0,0.92] it is at least min(1, 1.6133/1.8464) > 0.8737. Hence sum nu >= 0.8737 X.
The cubic in (b) at 1.13 is 1.4429+2.5538-3.39-0.6667 < 0, so c_k > 1.13.
 - Four positive entries: one negative entry, X < 0.92, all x_i < c_k. By (d)'s computation 4 pi(X/4) <= nu(X) iff 3z <= k + 4kz^2, z = X/4 < 0.23. The function 3z - 4kz^2 is increasing for z < 9/16, and at 0.23 it is 0.549 < k. So 4 pi(X/4) < nu(X) = sum nu.
 - At most three positive entries, all <= 1.13: sum pi <= 3 pi(X/3) = X (1-kz)/(1+z^2) with z = X/3 > 2/9; this factor decreases in z on [0, oo) while 1-kz > 0 (beyond that it is <= 0), so it is < 0.812 < 0.8737.
 - At most three positive entries, one, x_1, > 1.13: pi(x_1) <= pi(1.13) = 0.2788/2.2769 < 0.1225, the others satisfy pi(x) <= x, so sum pi <= 0.1225 + X - 1.13. X <= 4 * 0.92 = 3.68, so 0.1263 X < 0.47 < 1.0075, i.e. sum pi < 0.8737 X.
In each case T < kS, a contradiction. For the last claim: omega(y) > 1.1181 iff 0.1181 y^2 - (4/3) y + 1.1181 < 0, a convex quadratic; its values are -0.0086 at 0.92 and -0.40 at 10. And 1.1181^2 > 1.25. []

**Proof of Proposition 3.1 for n = 5.** Fix s; let (T,S), (T',S') belong to tau = u/s, sigma = v/s. If 2TT' <= SS', done by 2.4. Otherwise TT' > 0; replacing (u,v) by (-u,-v) (which conjugates H(is), P_u(is), P_v(is) up to sign) we may take T, T' > 0.
By Lemma 3.3 T <= 3S/4 and T' <= 3S'/4, so T > SS'/(2T') >= (2/3) S and likewise T' > (2/3) S'. By symmetry of Lemma 2.3 assume S <= S'. Take the entry tau_j = -y of Lemma 3.4. Then

    m_j = -(2yT' + y^2 S')/(5(1+y^2)) <= -S' omega(y)/5,   so  m_j^2 >= S'^2 omega(y)^2/25 > S'^2/20 >= SS'/20.

Since log(1+m) <= m for all m > -1 and log(1+m) <= m - m^2/2 for -1 < m <= 0,

    2 log E_s <= sum_i m_i - m_j^2/2 < (2TT' - SS')/5 - SS'/40 <= (9/8 - 1) SS'/5 - SS'/40 = 0. []

## 4. All pairs with an explicit constant (Theorem 3)
Let theta = 2(p-1)/p, so 1/p = 1 - theta/2; 1 < p < 2 (p = 2 is [1]). For a, b > 0, a != b: M(a,b) = (ab)^{p/2} sinh((p-1)x)/sinh(px/2) with x = log(a/b); M(a,a) = theta a^p, M(a,0) = M(0,b) = 0. Put

    Q(u,v) = sum_{i,j} sgn(u_i v_j) M(|u_i|,|v_j|),    eps(u)^2 = Q(u,u)/(n theta ||u||_p^p).

**Proposition 4.1 (PROVED).** For centred real u, v, N = ||u||_p^p + ||v||_p^p > 0 and simple alpha, beta: ||Au+Bv||_p^p <= N (1 + 2Q(u,v)/(n theta N))^{p-1}.
Proof. For z in the strip 0 <= Re z <= 1 let u_z = sgn(u)|u|^{p(1-z/2)} entrywise (0 where u = 0), v_z likewise; u_theta = u, v_theta = v. Let phi be real with ||phi||_q = 1, q = p/(p-1), and phi_z = sgn(phi)|phi|^{qz/2}; phi_theta = phi.
D(z) = sum_i (A u_z + B v_z)_i (phi_z)_i is bounded and continuous on the strip and analytic inside. On Re z = 0: |phi_z| <= 1 and the column sums of A, B are 1, so |D| <= N.
On Re z = 1: ||phi_z||_2 = 1. Let a = sum_i (u_z)_i, b = sum_i (v_z)_i. A and B fix constants and preserve centred vectors, so with F3 (it holds for complex vectors, apply it to real and imaginary parts)

    ||A u_z + B v_z||_2^2 <= (||u_z||^2 - |a|^2/n) + (||v_z||^2 - |b|^2/n) + |a+b|^2/n = N + (2/n) Re(a conj b).

Harmonic measure of the strip at theta: mass 1-theta on Re z = 0 and a density P(t) of mass theta on Re z = 1, P(t) = sin(pi theta)/(2(cosh(pi t)+cos(pi theta))), with int P(t) e^{ixt} dt = sinh(theta x)/sinh(x).
Since u_{1+it} = sgn(u)|u|^{p/2} exp(-i(p/2) t log|u|), the last formula gives int Re(a conj b) P dt = Q(u,v). The three lines theorem in its log-subharmonic form and Jensen's inequality for log give

    log|D(theta)| <= (1-theta) log N + (1/2) int log(N + (2/n)Re(a conj b)) P dt <= (1-theta/2) log N + (theta/2) log(1 + 2Q(u,v)/(n theta N)).

Take the supremum over phi and multiply by p; p(1-theta/2) = 1, p theta/2 = p-1. []

**Lemma 4.2 (PROVED).** |Q(u,v)| <= n theta eps(u) eps(v) (||u||_p^p ||v||_p^p)^{1/2}; eps(cu) = eps(u); eps(u) = 0 for balanced u; and eps(u)^2 <= eta_p < 1 for centred u.
Proof. Q(u,v) = int Re(a conj b) P dt with P > 0, so the first claim is Cauchy-Schwarz; Q(cu,cu) = |c|^p Q(u,u); a = 0 for balanced u.
For centred u, sum_{i,j} u_i sgn(u_j)|u_j|^{p-1} = 0, so with c = |u_i|, d = |u_j|, Q(u,u) = sum_{i,j} sgn(u_i u_j) [M(c,d) - (theta/2)(c d^{p-1} + c^{p-1} d)].
For c, d > 0, x = |log(c/d)|, using 2 cosh((1-p/2)x) sinh(px/2) = sinh x + sinh((p-1)x), theta/2 = (p-1)/p and 1 - theta/2 = 1/p:

    [ (theta/2)(c d^{p-1}+c^{p-1}d) - M(c,d) ] / [ (theta/2)(c^p+d^p) ] = [sinh x - sinh((p-1)x)/(p-1)]/sinh(px),

which lies in [0, eta_p] because sinh((p-1)x) <= (p-1) sinh x. (If c or d is 0, the bracket is 0.) So Q(u,u) <= eta_p (theta/2) sum_{i,j}(|u_i|^p+|u_j|^p) = eta_p n theta ||u||_p^p.
The quotient is continuous, below sinh x/sinh(px) < 1 for x > 0, and tends to 0 for x -> 0 and x -> oo; so eta_p < 1. []

**Proof of Theorem 3.** With u, v, N as in Lemma 1.1: 2 (||u||_p^p||v||_p^p)^{1/2} <= N, so 2Q/(n theta N) <= eps(u)eps(v) <= eta_p. Use Lemma 1.1 with K = 1 + eps(s(f)) eps(s(g)). []
This gives the finer bound I_p(h) >= (I_p(f)+I_p(g))/(1+eps(s(f))eps(s(g))), and a second proof of the balanced case of Theorem 2 without F4, F5.
Values of 1/(1+eta_p) (NUMERICAL, rounded down): 0.636 (p=1.1), 0.758 (1.25), 0.881 (1.5), 0.954 (1.75), 0.984 (1.9). The trivial bound max(I_p(f), I_p(g)) gives the constant 1/2.

## 5. The derivative (Theorem 4)
Proof. D as in F6, u = s(f), N = ||u||_p^p. Repeat 4.1 with D u_z. On Re z = 0: ||D u_z||_1 <= ((n-1)/n) N. On Re z = 1, with a = sum (u_z)_i: D sends the constant part to a constant vector in R^{n-1} and centred vectors to centred ones, so

    ||D u_z||_2^2 <= ((n-2)/n)(N - |a|^2/n) + (n-1)|a|^2/n^2 = ((n-2)/n) N + |a|^2/n^2.

int |a|^2 P dt = Q(u,u) = n theta eps(u)^2 N. So ||Du||_p^p <= ((n-1)/n)^{2-p} ((n-2)/n + eps(u)^2/n)^{p-1} N, and D s(f) = s(f'). For p = 2 use F6 directly. []
At p = 2 this is Theorem 1.3 of [1]; the trivial bound from double stochasticity is the factor (n-1)/n.

## 6. Where the method stops (Theorem 6)
For n <= 5 the inequality for all centred u, v is Propositions 2.4 and 3.1. For the failure:
**Lemma 6.1 (PROVED).** If ||Au+Bv||_p^p <= ||u||_p^p+||v||_p^p for all simple alpha, beta and centred u, v, then ||Omega(u,v)||_p^p <= ||u||_p^p + ||v||_p^p for all centred u, v (and conversely, by 2.1).
Proof. Omega is homogeneous of degree 1, so Omega(alpha,beta) = A alpha + B beta (Euler). Take u = alpha, v = beta and pass to limits for multiple roots. []
Let u = v = (1,...,1,1-n). P_u = (x-1)^{n-1}(x+n-1). In h(x) = (1/n!) sum_pi ..., the outliers meet with probability 1/n, so h = (x-2)^{n-2} [ (1/n)(x-2)(x+2n-2) + ((n-1)/n)(x+n-2)^2 ] = (x-2)^{n-2}((x+n-2)^2 - n).
So Omega = 2 (n-2 times), -(n-2) +- sqrt n, and for n >= 4 the inequality would say F(n,p) := (n-2)2^p + (n-2-sqrt n)^p + (n-2+sqrt n)^p - 2(n-1) - 2(n-1)^p <= 0.
F(12, 1.7) = 0.04485... > 0 (high precision evaluation of a closed expression). For fixed p in (1,2), by convexity F >= (n-2)2^p - 2(n-1) + 2(n-2)^p - 2(n-1)^p >= (n-2)2^p - 2(n-1) - 2p(n-1)^{p-1} > 0 for large n. []
Consequences. (i) For large n a proof of (S) for all pairs must use that u, v are the scores of alpha, beta, not only that they are centred. This is not a counterexample to (S).
(ii) The inequality ||Au+Bv||_p^p <= ||u||_p^p+||v||_p^p for all doubly stochastic A, B with AA^T+BB^T <= I on centred vectors, asked in [3], is false for n = 12, p = 1.7 (Jacobians at simple pairs near (u,u) are such matrices).

**Proof of Theorem 7.** Centre the roots: +-1/2, +-3/2, f = x^4 - (5/2)x^2 + 9/16. The scores are +-1/2 (at +-1/2) and +-11/6 (at +-3/2). The coefficient formula gives h = x^4 - 5x^2 + 13/6 (constant term 9/8 + (1/6)(5/2)^2).
The squares of its roots are X = (5 +- 7/sqrt 3)/2, and with s = h''/(2h') the absolute scores are |6X-5|/(sqrt(X)|4X-10|) = 1.28736..., 0.37964.... The claimed inequality for f = g says sqrt 2 ||s(h)||_p <= ||s(f)||_p.
For p = 3/2, with r = sqrt 2 (1.28736..., 0.37964...) = (1.8206..., 0.5368...): r_1^{3/2} + r_2^{3/2} > 2.849 > 2.836 > (11/6)^{3/2} + (1/2)^{3/2}. []
(S) itself holds for this pair by Theorem 1. The superadditivity of ||s||_p^{-2} is the case where the l^p direct sum in Lemma 1.1 is replaced by an l^2 direct sum.

## 7. Free convolution (Theorem 5)
Let mu be a compactly supported probability measure on R with Cauchy transform G. A real xi in L^1(mu) is its conjugate variable if int xi(t)/(z-t) dmu(t) = G(z)^2 for all z in the upper half plane; it is unique (Stieltjes inversion), has mean 0 (z -> i oo), and is odd if mu is symmetric about 0.
Phi_p(mu) = ||xi||_{L^p(mu)}^p if xi exists and is in L^p, else oo; I_p = Phi_p^{-1/(p-1)}.
**Statement.** I_p(mu [+] nu) >= (I_p(mu)+I_p(nu))/(1+eta_p) for 1 < p <= 2, and I_p(mu [+] nu) >= I_p(mu)+I_p(nu) if the law of xi_mu is symmetric, in particular if mu is symmetric about a point.
Proof. Let x, y be free with laws mu, nu in a tracial von Neumann algebra (M, tau), E the conditional expectation on W*(x+y). F7: there is omega on the upper half plane with E_x[(z-x-y)^{-1}] = (omega(z)-x)^{-1} and G_{mu[+]nu}(z) = G_mu(omega(z)).
If xi_mu is in L^1, zeta = E[xi_mu(x)] satisfies tau(zeta (z-x-y)^{-1}) = tau(xi_mu(x)(omega(z)-x)^{-1}) = G_mu(omega(z))^2 = G_{mu[+]nu}(z)^2. So zeta is the conjugate variable of mu [+] nu; the same with nu.
If only one of the two is in L^p, contractivity of E on L^p gives the claim; if none, nothing is to prove. Otherwise zeta = E[t xi_mu(x) + (1-t) xi_nu(y)], and Section 4 applies with
T(u,v) = E[u(x)+v(y)] in place of Au+Bv: ||T(u,v)||_1 <= ||u||_1+||v||_1, and by freeness ||T(u,v)||_2^2 <= ||u(x)+v(y)||_2^2 = ||u||_2^2+||v||_2^2 + 2 Re(tau(u) conj tau(v)).
Sums are replaced by integrals (n = 1 in the constants), phi by simple functions of x+y with ||phi||_q = 1, which suffice for the L^p norm of zeta. For p = 2 see [7]; the computation above also gives it, as tau(xi) = 0. []
**Mirror image.** If nu is the image of mu under x -> c - x, then xi_nu(c-x) = -xi_mu(x), so I_p(mu) = I_p(nu), t = 1/2 and Q(u,v) = -Q(u,u) <= 0, because Q(u,u) = int |a|^2 P dt >= 0. So Prop. 4.1 gives the constant 1 here too.

## 8. Open
- **(S) for n >= 6 and all pairs: CONJECTURED** in [2]. A hill-climbing search for n = 3 to 10 (60-digit recomputation of the best points) found no counterexample. Missing for n = 6, 7: Proposition 3.1. NUMERICAL: E_s(u,v) <= 1 in all searches for n = 6, 7; it fails for n >= 8 (1.07 for n = 8 near the skew pair of Section 6). F5 alone is not enough for n >= 6.
  A possible route for n = 6, 7: per(M)/n! is a Bombieri inner product of two binary forms, so E_s^2 <= ||L F||^2 ||L^{-T} G||^2 for every L in SL_2(C). NUMERICAL: with the best L this bound was < 1 at the skew pairs and at 60 random pairs for n = 6 and 7.
- NUMERICAL: for the vectors u = t s(f), v = (1-t) s(g) of Lemma 1.1 the averaged quadratic form int ||J(u_{1+it}, v_{1+it})||_2^2 P(t) dt / (theta N) stayed <= 1 in small hill climbs for n = 3 to 6, p = 1.05, 1.3, 1.7.
  A larger search (n = 3 to 14, eight values of p) found six values above 1 in double precision. Five were recomputed with 120 digits and lie below 1; the sixth (n = 3, two symmetric cubics, excess 2e-7) was not, but Theorem 2 covers that pair.
  By the proof of 4.1 this bound would imply (S). It is a statement about one quadratic form, and Section 6 does not rule it out.

## References
[1] Finite free information inequalities. arXiv 2602.15822, version 2.
[2] Spectral structure in finite free information inequalities and p-Stam phase transitions. arXiv 2604.11922.
[3] Quantitative stability, exact CLT asymptotics, and l^p-Stam inequalities in finite free information theory. Working draft, Zenodo 24406108, November 2026.
[4] The finite free l^p Stam inequality in degree three. Zenodo 25627294, December 2026.
[5] An inequality of Hadamard type for permanents. Methods Appl. Anal. 13 (2006), 1-18. arXiv math/0508096.
[6] Processes with free increments. Math. Z. 227 (1998), 143-174.
[7] The analogues of entropy and of Fisher's information measure in free probability theory V. Invent. Math. 132 (1998), 189-227.
