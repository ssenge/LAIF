# The 1/6 formula for beta = 1, 2, 4, and its extension to all cumulants

Numbers in square brackets refer to the list at the end.

Labels: PROVED (written proof here, using cited theorems where named), NUMERICAL, OPEN. No statement is computer-assisted.
All constants C are independent of s, t, L; they may change from line to line. "O(L^{-delta})" means: for some delta > 0 (depending on k), not optimised.

## 0. Setting and results

Phi is a simple stationary point process on R with intensity 1, P its law, P^0 its Palm law (a point at 0). N(s) = #Phi in (0,s] under P, so E N(s) = s.
s_L = distance from 0 to the L-th point to its right under P^0. V(s) = Var N(s) (stationary measure), v(L) = Var^0 s_L (Palm measure).
kappa_k = k-th cumulant. B_k = Bernoulli numbers (B_2 = 1/6, B_4 = -1/30, B_6 = 1/42, B_k = 0 for odd k >= 3).
phi_s(theta) = E exp(i theta (N(s) - s)).

Hypotheses. There are theta_0 in (0, pi/2), c > 0, s_0 with
- (H1) for all m >= 1, eps > 0: E|N(s)-s|^m <= C_{m,eps} (1+s)^eps for all s > 0;
- (H2) |phi_s(theta)| <= C s^{-c} for theta_0 <= |theta| <= pi, s >= s_0;
- (H3) for |theta| <= 2 theta_0, s >= s_0: phi_s(theta) is C^1 in s and |d/ds phi_s(theta)| <= C theta^2 s^{-c}.

**Theorem A (PROVED).** Under (H1)-(H3), for every k >= 2, as L -> infinity through the integers,
  kappa_k(s_L) = (-1)^k kappa_k(N(L)) - 2 B_k/k + O(L^{-delta}).
In particular V(L) - v(L) = 1/6 + O(L^{-delta}); kappa_3(s_L) + kappa_3(N(L)) -> 0; kappa_4(N(L)) - kappa_4(s_L) -> -1/60.

**Theorem B (PROVED).** Let E be a finite union of disjoint bounded intervals, |E| = 1, K(x) = int_E e^{2 pi i xi x} d xi. The determinantal process with kernel K(x-y) satisfies (H1)-(H3), hence the conclusion of Theorem A. E = [-1/2,1/2] is the bulk beta = 2 process.

**Theorem C (PROVED).** The conclusion of Theorem A holds for the bulk processes beta = 1 and beta = 4 with mean spacing 1. In particular V(L) - v(L) = 1/6 + O(L^{-delta}) for beta = 1, 4. (beta = 4 is a case of Theorem A. beta = 1 is not treated as one: we do not prove (H2) near theta = pi there and use an integer identity instead.)

*About the rate.* delta is not explicit and can be small: the proof loses at least the exponent c of (H2), so delta is governed by the decay of phi_s on theta_0 <= |theta| <= pi. Numerics suggest that this is not only a defect of the proof (section 7, last item).

**Proposition D (PROVED).** Exactly, V_4(s) = V_1(2s)/4 + (1/4) int_0^{2s} sin(pi x)/(pi x) dx and v_4(L) = v_1(2L)/4. Hence
  V_4(L) - v_4(L) - 1/6 = -1/(8 pi^2 L) + (1/4)[V_1(2L) - v_1(2L) - 1/6] + O(L^{-2}).
So V_4 - v_4 = 1/6 - 1/(8 pi^2 L) + o(1/L) if and only if V_1(2L) - v_1(2L) = 1/6 + o(1/L). The right-hand condition is NUMERICAL (section 7) and OPEN. Both identities rest on known facts: the first also follows from the explicit formulas [1, (1.4), (1.5)], and the second is the classical relation between the two ensembles, used for the numerics in [1].

**Theorem F (PROVED).** Let s_1, s_2, ... be the consecutive spacings under P^0, c_l = Cov(s_1, s_{1+l}), a = 1/(beta pi^2), and v_1 = -pi^2/8, v_2 = 0, v_4 = log 2 + pi^2/8 (constants, not to be confused with v(L)). For beta = 1, 2, 4:
 (i) v(L) = 2a[log(2 pi L) + v_beta + gamma + 1] - 1/6 + O(L^{-delta});
 (ii) the partial sums S_L = sum_{l=1}^{L-1} l (c_l + a/l^2) satisfy (1/M) sum_{L=1}^{M} S_L -> 1/12 - a[v_beta + log(2 pi)] as M -> infinity. So if the series sum l(c_l + a/l^2) converges, this is its value.

**Relation to the conjectures of [1].** [1, Theorem 2.1] proves the case beta = 2, k = 2 with an explicit L^{-2} term, sharper than ours. For beta = 1, 4:
- [1, Conjecture A]: V(L) - v(L) = 1/6 - delta_{beta,4}/(8 pi^2 L) + O(log L/L^2). Theorem C proves the limit 1/6 with a weaker error O(L^{-delta}). The conjectured error order, and with it the 1/L term at beta = 4, is not proved here. Proposition D shows that Conjecture A at beta = 1 implies Conjecture A at beta = 4, with the same coefficient.
- [1, Conjecture B]: Theorem F(i) with O(log L/L^2) in place of O(L^{-delta}). Proved here with the weaker error only.
- [1, Conjecture C]: the series in F(ii) has the stated value. Proved here for the averaged (Cesaro) sum; convergence of the series is not proved.

**Proposition E (PROVED).** 1/6 is not universal. For the stationary renewal process with Erlang-2 spacings of mean 1, V(L) - v(L) = (1 - e^{-4L})/8 -> 1/8; for Poisson it is 0; for the randomly shifted lattice Z + U it is 0. For the points n + U + xi_n (n integer; U, xi_n independent, uniform on [-1/2,1/2]) V(L) - v(L) = 1/6 exactly, but kappa_4(N(L)) - kappa_4(s_L) = +1/60, not -1/60.

## 1. An exact duality

Lemma 1 is an integrated form of the classical relation between spacing densities and counting probabilities ([5, (6.1.18)], quoted as [1, (1.9)]). We give a direct proof.

**Lemma 1.** Assume E(L-N(s))_+ -> 0 as s -> infinity. Then for all s >= 0 and integers L >= 1
  E(L - N(s))_+ = E^0 (s_L - s)_+,  E^0 s_L = L,  E|L - N(s)| = E^0|s_L - s|.
Put D_L(s) = E|L-N(s)| - |L-s|. If E^0 s_L^k < infinity, k >= 2 integer, then
  E^0 (s_L - L)^k = (k(k-1)/2) int_0^inf (s-L)^{k-2} D_L(s) ds.        (1.1)

Proof. Fix s. For u in [0,s] let F(u) = (L - N(u,s])_+, where N(u,s] counts points in (u,s]. F(s) = L. Moving u upwards through a point x lowers the count by one, from N(x,s]+1 to N(x,s], and F rises by 1 if N(x,s] <= L-1 and by 0 otherwise. N(x,s] <= L-1 says that the L-th point after x lies beyond s. So L - F(0) = sum over points x in (0,s] of 1{s_L(x) > s-x}, s_L(x) the distance from x to its L-th successor. By the Campbell-Mecke formula (intensity 1), L - E(L-N(s))_+ = int_0^s P^0(s_L > s-x) dx = int_0^s P^0(s_L > u) du. Let s -> infinity: E^0 s_L = L, and E(L-N(s))_+ = int_s^inf P^0(s_L>u) du = E^0(s_L-s)_+. Since |x| = 2x_+ - x and E(L-N(s)) = L-s = E^0(s_L-s), the third identity follows.
For (1.1) take G(s) = (s-L)^k. For x, L >= 0, Taylor's formula at 0 gives G(x) = G(0) + G'(0)x + int_0^inf G''(s)(x-s)_+ ds. Take E^0 at x = s_L and subtract the same formula at x = L; E^0 s_L = L cancels the linear terms and G(L) = 0. So E^0 G(s_L) = int_0^inf G''(s)[E^0(s_L-s)_+ - (L-s)_+] ds, and the bracket is D_L(s)/2 (again by |x| = 2x_+ - x and equality of means). Fubini is allowed because E^0 s_L^k is finite. QED

Under (H1): for s > L, L - N <= |N-s| - (s-L), and (u-a)_+ <= u^m a^{1-m} for u >= 0, a > 0, so
  0 <= D_L(s) = 2E(L-N(s))_+ <= 2 C_{m,eps}(1+s)^eps (s-L)^{1-m}   (s > L),        (1.2)
and for s < L likewise D_L(s) = 2E(N(s)-L)_+ <= 2C_{m,eps}(1+s)^eps (L-s)^{1-m}. So the assumptions of Lemma 1 hold and all moments of s_L are finite (P^0(s_L>u) is decreasing with superpolynomially small tail integrals).

## 2. Freezing lemma

Let tau(theta) = (sin(theta/2)/(theta/2))^2. It is the characteristic function of T = U + U', U, U' independent uniform on [-1/2,1/2]. As kappa_k(U) = B_k/k for k >= 2, kappa_k(T) = 2B_k/k.

Let M(t), t > 0, be integer-valued with finite moments, rho_t(theta) = E e^{i theta (M(t)-t)}. Assume (H1) and (H2) with M(t), rho_t in place of N(s), phi_s, and
- (H3') for |theta| <= 2theta_0, t >= t_0: rho_t is C^1 in t and |d/dt rho_t(theta) - i theta b(t)| <= C theta^2 t^{-c} with b(t) real, |b(t)| <= C t^{-c}.

Fix an even chi in C_c^inf(-2theta_0, 2theta_0), 0 <= chi <= 1, chi = 1 on [-theta_0, theta_0]. For an integer l let f_l be the function with
  int f_l(y) e^{i theta y} dy = chi(theta) rho_l(theta)/tau(theta).
As 2theta_0 < pi, tau is positive on supp chi; f_l is Schwartz, and real because the right side at -theta is the conjugate of that at theta. int f_l = 1. The theta-derivatives of rho_l of order m are bounded by E|M(l)-l|^m <= C l^eps, so
  |f_l(y)| <= C_{m,eps} l^eps (1+|y|)^{-m} for every m.        (2.1)

**Lemma 2.** Let 1 <= W <= l/2. For |t-l| <= W, x = l-t:
  E|l - M(t)| = int f_l(y)|x-y| dy + O(W log(2+W) l^{-c}).

Proof. (i) For integer n, |n| = (1/4pi) int_{-pi}^{pi} (1-cos n theta)/sin^2(theta/2) d theta (integral of the Fejer kernel). With e^{i theta(l-M)} = e^{i theta x}e^{-i theta(M-t)} and taking the real part,
  E|l-M(t)| = (1/4pi) int_{-pi}^{pi} (1 - Re[e^{-i theta x} rho_t(theta)])/sin^2(theta/2) d theta.
(ii) For real u, |u| = (1/pi) int_R (1-cos u theta)/theta^2 d theta. So int f_l(y)|x-y|dy = (1/pi) int_R (1 - Re[e^{-i theta x} chi rho_l/tau])/theta^2 d theta (Fubini: (1-cos u theta)/theta^2 <= min(u^2/2, 2/theta^2) and (2.1)). Since 1/(theta^2 tau) = 1/(4 sin^2(theta/2)), the parts with chi in this formula and in
  (1/4pi) int_{-pi}^{pi} (1 - Re[e^{-i theta x} chi rho_l])/sin^2(theta/2) d theta        (2.2)
agree on every set |theta| > eta. The parts with 1 are, on |theta| > eta, 2/(pi eta) and (1/pi)cot(eta/2) = 2/(pi eta) + O(eta). Let eta -> 0: int f_l(y)|x-y|dy equals (2.2).
(iii) So the difference to estimate is (1/4pi) int Re[e^{-i theta x}(chi rho_l - rho_t)]/sin^2(theta/2). Write chi rho_l - rho_t = chi(rho_l - rho_t) - (1-chi)rho_t. The second term lives on theta_0 <= |theta| <= pi and contributes O(l^{-c}) by (H2) (t >= l/2). By (H3'), rho_l - rho_t = i theta b + r, b real, |b| <= CWl^{-c}, |r| <= C theta^2 W l^{-c}. r contributes O(Wl^{-c}). Re[e^{-i theta x} i theta b] = b theta sin(theta x), and |sin(theta x)| <= min(1,|theta x|), so this contributes at most C|b| int_0^{pi} min(1/theta, |x|) d theta <= C|b| log(2+W). QED

**Lemma 3.** Let g be real, continuous, int g = 1, |g(y)| <= C_{m,eps}L^eps(1+|y|)^{-m} for all m, and mu_1 = int y g. Let W = L^a, a > 0. Then for every k >= 2
  (k(k-1)/2) int_{-W}^{W} (-x)^{k-2} (int g(y)|x-y|dy - |x|) dx = (-1)^k int y^k g(y)dy + O(|mu_1| W^{k-1}) + O(L^{-1}).
Proof. For x > 0: int g(y)(|x-y|-|x|)dy = -mu_1 + 2 int_{y>x}(y-x)g(y)dy; for x < 0: = mu_1 + 2 int_{y<x}(x-y)g(y)dy. The mu_1 terms give O(|mu_1|W^{k-1}). The other terms are smaller than any power of L for |x| > W, integrably, so the range may be extended to R. For y > 0, int_0^y k(k-1)x^{k-2}(y-x)dx = y^k; for y < 0 the same with |x|, |y|. This gives (-1)^k int_{y>0} y^k g for x > 0, and int_{y<0}|y|^k g = (-1)^k int_{y<0} y^k g for x < 0. QED

## 3. Proof of Theorem A

(H3) is (H3') with b = 0. Take W = L^a, a = c/(2k+2). By (1.2) and its analogue, with m large, the part |s-L| > W of (1.1) is O(L^{-1}). On |s-L| <= W, Lemma 2 (l = L, x = L-s) replaces E|L-N(s)| by int f_L(y)|x-y|dy at total cost O(W^k log(2+W) L^{-c}) = O(L^{-c/3}) [exponent ka - c <= -c/2]. Lemma 3 applies to g = f_L; mu_1 = E(N(L)-L) = 0 because chi = 1 near 0 and tau'(0) = 0. So
  E^0(s_L-L)^k = (-1)^k int y^k f_L(y)dy + O(L^{-c/3})  (or O(L^{-1}) if that is larger).
Near theta = 0 the transform of f_L is phi_L/tau, so the formal cumulants of f_L are kappa_k(N(L)) - kappa_k(T) = kappa_k(N(L)) - 2B_k/k for k >= 2. All moments involved are O(L^eps), and cumulants are polynomials in the moments, so the errors stay O(L^{-delta}). Then kappa_k(s_L) = (-1)^k[kappa_k(N(L)) - 2B_k/k] + O(L^{-delta}), and (-1)^k B_k = B_k for k >= 2. QED

Meaning of 1/6: it is Var T, two independent rounding errors of variance 1/12. That rounding to a grid shifts cumulants by B_k/k is classical (Sheppard's corrections for grouped data); new here is only its use for this pair of quantities, with proofs that the errors vanish.

## 4. Weighted estimates for the sine kernel, and Theorem B

Notation on L^2(R): D = -i d/dx. K = 1_{[-pi,pi]}(D), kernel K(x) = sin(pi x)/(pi x) (for Theorem B: K = projection on frequencies 2 pi E). w_e(y) = 1+|y-e|. Fix a in (0,1/2).

**Fact W.** The Hilbert transform is bounded on L^2(R,|y|^{2b}dy) for |b| < 1/2 ([8]; equivalently, |y|^{2b} is a Muckenhoupt A_2 weight exactly for |2b| < 1).

Consequence (4.0). Each of the following is bounded on L^2(w_e^{2b}dy), |b| <= a, uniformly in e: multiplication by an indicator function; K, because 1_{(p,q)}(D) is a combination of two modulated Hilbert transforms and, for 0 <= b <= a, w_e^{2b} is comparable to 1+|y-e|^{2b} (for b < 0 use duality); g(D) for g in C_c^inf, because its kernel is rapidly decaying, w_e(x) <= w_e(y)(1+|x-y|), and Schur's test applies. Let C_a >= 1 bound the norm of K for all these weights.

Variance. For Theorem B (and beta = 2), V(s) = Tr(A-A^2) = int_0^s int_{y not in (0,s)}|K(x-y)|^2, so V'(s) = 2 int_s^inf |K(r)|^2dr. K(r) = (2 pi i r)^{-1} sum_j c_j e^{2 pi i b_j r} with |c_j| = 1 over the 2n end points b_j, all distinct after merging touching intervals. So |K(r)|^2 = 2n/(4 pi^2 r^2) + oscillating terms/r^2, and
  V'(s) = n/(pi^2 s) + O(s^{-2}), V(s) = (n/pi^2) log s + O(1).        (4.2)

**Lemma 4 (one edge).** Let r > 0 be such that |e^{i theta}-1| C_a <= 1/2 for complex |theta| <= r (then r < pi). Put zeta = e^{i theta}-1.
(a) Let A_t = 1_{(-t,t)}K1_{(-t,t)}, J f(x) = f(-x), and let K_+-, on L^2(0,t), have kernels K(x-y) +- K(x+y) (sine kernel); D_+-(t) = det(1 + zeta K_+-). Then, uniformly in |theta| <= r and t >= 1,
  d/dt log D_+- = i theta (1 +- K(2t)) + h_+-(t,theta), |h_+-| <= C|theta|^2 t^{-a}, h_+- analytic in theta.
(b) For Theorem B and D(s) = det(1+zeta K) on L^2(0,s): d/ds log D = i theta + h, |h| <= C|theta|^2 s^{-a}, h analytic in theta. With several bands, C_a, r and C depend on the set E of bands.

Proof. (a) All eigenvalues lie in [0,1] and |zeta| <= 1/2, so the inverses below exist and log D_+- is analytic in theta. K_+- is unitarily equivalent to A_t restricted to the even (odd) subspace. Jacobi's formula for a continuous kernel on (0,t) gives d/dt log D_+- = zeta[(1+zeta K_+-)^{-1}K_+-](t,t) = zeta K_+-(t,t) - zeta^2 <K_+-(t,.), (1+zeta K_+-)^{-1}K_+-(.,t)>_{L^2(0,t)}, with bilinear brackets. With k_e(y) = K(y-e), K_+-(t,.) is k_t +- k_{-t}, and an integral over (0,t) of an even function is half that over (-t,t). With G = (1+zeta A_t)^{-1} on L^2(R), P = 1_{(-t,t)}, X_t = <Pk_t,GPk_t>, Y_t = <Pk_t,GPk_{-t}>, symmetry under J gives
  d/dt log D_+- = zeta[1 +- K(2t)] - zeta^2[X_t +- Y_t].        (4.1)
Neumann's series and (4.0) bound G on all the weighted spaces by 2. As |k_e| <= C/w_e and a < 1/2, k_e is in L^2(w_e^{2a}) with norm independent of e.
Y_t: |Y_t| <= ||w_t^a GPk_t|| ||w_t^{-a}Pk_{-t}||, and w_t w_{-t} >= 1+2t, so w_t^{-a} <= (1+2t)^{-a}w_{-t}^a. Hence |Y_t| <= Ct^{-a}.
X_t: let P' = 1_{(-inf,t)}, Q' = P'-P, A' = P'KP', G' = (1+zeta A')^{-1}, k = P'k_t, X' = <k,G'k>; X' does not depend on t (translation). Since GQ' = Q', X' - X_t = <k,(G'-G)k> + <Q'k,Q'k>. G'-G = -zeta G(A'-A_t)G' and A'-A_t = Q'A' + PA'Q'. The first part gives -zeta<Q'k,A'G'k>, at most C||Q'k|| <= Ct^{-1/2}. The second gives at most C||Q'G'k|| <= Ct^{-a}||w_t^a G'k|| <= Ct^{-a}. So X_t = X' + O(t^{-a}).
Hence d/dt log D_+- = lambda(theta) + O(t^{-a}), lambda = zeta - zeta^2X', and log D_+-(t) = t lambda + O(t^{1-a}).
Identification lambda = i theta. The function u(q) = log(1+zeta q) - q i theta is analytic near [0,1] and vanishes at q = 0, 1, so |u(q)| <= Cq(1-q). Summing over the eigenvalues, |log D_+- - i theta Tr K_+-| <= C Tr K_+-(1-K_+-) <= C Tr A_t(1-A_t) = O(log t) by (4.2). Tr K_+- = t + O(1). Divide by t: lambda = i theta.
So h_+- := d/dt log D_+- - i theta(1 +- K(2t)) is analytic in |theta| <= r, O(t^{-a}) there, and vanishes to second order at theta = 0, since the coefficient of i theta in log D_+- is Tr K_+- with t-derivative K_+-(t,t) = 1 +- K(2t). The maximum principle for h_+-/theta^2 gives the bound.
(b) The same with P = 1_{(0,s)}, P' = 1_{(-inf,s)}, and only the edge s moving (no Y term); the brackets are now sesquilinear for zeta-independent vectors, which changes nothing. QED

**Proof of Theorem B.** N(s) is a sum of independent Bernoulli variables whose parameters q_j are the eigenvalues of K on L^2(0,s) [7, Theorem 7]. (H1): the cumulants of a Bernoulli(q) variable are q(1-q) times polynomials in q, so |kappa_j(N(s))| <= C_jV(s) for j >= 2, and E|N(s)-s|^m <= C_m(1+V(s))^{m/2}; V(s) <= s, and (4.2). (H2): |1+zeta q|^2 = 1-4q(1-q)sin^2(theta/2) <= exp(-4q(1-q)sin^2(theta/2)) for real theta, so |phi_s(theta)| <= exp(-2V(s)sin^2(theta/2)) <= Cs^{-c'} for theta_0 <= |theta| <= pi, c' = (2/pi^2)sin^2(theta_0/2). (H3): theta_0 = min(r/2, 1) and Lemma 4(b): d/ds phi_s = phi_s h, |phi_s| <= 1. Take c = min(a,c'). QED

## 5. beta = 1 and 4

M_+-(t) := sum of independent Bernoulli variables with the eigenvalues of K_+- on L^2(0,t) (sine kernel) as parameters, so E e^{i theta M_+-(t)} = D_+-(t). m_+- = E M_+-, V_+- = Var M_+-, S(y) = int_0^y sin(pi x)/(pi x)dx = 1/2 + O(1/y).

The bulk process beta = 1 is the limit of the circular orthogonal ensemble COE_n (n points on the circle, density proportional to prod_{j<k}|e^{ix_j}-e^{ix_k}|), n even, angles multiplied by n/(2pi); beta = 4 is the limit of the circular symplectic ensemble CSE_N (exponent 4). Convergence of all correlation functions, uniformly on compact sets, and agreement with the bulk limits of the Gaussian ensembles are classical (textbooks [5], [6]). The correlation functions determine the limit process, and their convergence gives convergence in law, because by (5.0) below with z > 1 the counts in bounded intervals have exponential moments bounded uniformly in n. (For beta = 4 this follows from beta = 1 by F2.) The limits are simple (locally bounded two-point functions) and stationary with intensity 1. Agreement with the Gaussian ensembles is needed only for the name "bulk process", not for the formulas.

- (F1) M_+(s/2) has the law of ceil(N_1(s)/2), M_-(s/2) the law of floor(N_1(s)/2).
- (F2) Choose one of the two alternating halves of the points of the beta = 1 process with a fair coin and rescale by 1/2. The result has the law of the beta = 4 process. In particular N_4(s) has the law of M_+(s) with probability 1/2 and of M_-(s) with probability 1/2 (by F1).
Both are classical ([5], [9]). We include short proofs, so nothing depends on the exact place in the literature.

**Proof of (F1).** Let n be even, I = (-alpha,alpha), 0 < alpha < pi, N the number of points of COE_n in I, h = z on I and h = 1 outside, z > 0, w = z^2. For ordered angles in (-pi,pi) the density is a constant times det[e^{ipx_j}], p in {-(n-1)/2,...,(n-1)/2}, half-integers. So by de Bruijn's formula E z^N is a constant times the Pfaffian of the form <f,g> = int int sgn(y-x)h(x)h(y)f(x)g(y)dxdy on the basis cos px, sin px, p in H = {1/2,3/2,...,(n-1)/2}. h is even, so <cos,cos> = <sin,sin> = 0 and the Pfaffian is, up to sign, det[<cos p, sin q>]_{p,q in H}. For y > 0, int_{-pi}^{pi} sgn(y-x)h(x)cos(px)dx = 2 int_0^y h cos px dx, odd in y, equal to 2z sin(py)/p for y < alpha and to 2[sin(py) + (z-1)sin(p alpha)]/p for y > alpha. As int_alpha^pi sin(qy)dy = cos(q alpha)/q (cos q pi = 0) and int_0^pi sin py sin qy dy = (pi/2)delta_pq,
  (p/4)<cos p, sin q> = (pi/2)delta_pq + (w-1)S_pq + (z-1)R_pq,  S_pq = int_0^alpha sin py sin qy dy, R_pq = sin(p alpha)cos(q alpha)/q.
R has rank one, so F(r) = det[1 + (2/pi)((w-1)S + rR)] is affine in r. F(0) = det(1+(w-1)S^-), S^- the kernel (2/pi)sum_{q in H} sin qx sin qy on (0,alpha). Integration by parts gives S_pq + R_pq = (p/q)int_0^alpha cos py cos qy dy, so F(w-1) = det(1+(w-1)S^+), S^+ the kernel (2/pi)sum_{q in H}cos qx cos qy (conjugation by the diagonal matrix p does not change the determinant). At z = 1 everything equals 1, so E z^N = F(z-1). For z != 1, F affine gives F(z-1) = F(0) + (z-1)/(w-1) (F(w-1)-F(0)) with (z-1)/(w-1) = 1/(1+z); z = 1 follows by continuity:
  (1+z)E z^N = det(1+(z^2-1)S^+) + z det(1+(z^2-1)S^-).        (5.0)
S^+- are the even and odd parts of the kernel of the circular unitary ensemble. Put alpha = pi s/n and rescale: the kernels converge uniformly to K(x-y) +- K(x+y) on (0,s/2), so (1+z)E z^{N_1(s)} = D_+(z^2) + zD_-(z^2), both determinants at t = s/2. Compare even and odd powers of z: P(M_+ = k) = P(N_1 = 2k-1)+P(N_1 = 2k) and P(M_- = k) = P(N_1 = 2k)+P(N_1 = 2k+1). QED

**Proof of (F2).** Take COE_{2N} and angles x_1<y_1<x_2<...<x_N<y_N<x_1+2pi. The density is a constant times det[e^{ipx_j},e^{ipy_j}], p in the 2N half-integers from -(2N-1)/2 to (2N-1)/2. Integrate each y_j over its gap. With Phi_p(x) = e^{ipx}/(ip) the y-columns become Phi(x_2)-Phi(x_1), ..., Phi(x_N)-Phi(x_{N-1}) and, since e^{ip(x+2pi)} = -e^{ipx}, -Phi(x_1)-Phi(x_N). Their sum is -2Phi(x_1). So column operations give a constant times det[e^{ipx_j},Phi_p(x_j)]. Multiply row p by ip: this is the confluent Vandermonde determinant, of modulus prod_{j<k}|e^{ix_j}-e^{ix_k}|^4. So the x-points are CSE_N; exchanging the names x and y, so are the y-points, and so is a half chosen by a fair coin.
Bulk limit: rescaled by 2N/(2pi), COE_{2N} converges in law locally to the beta = 1 process. Give the first point to the right of 0 the label x or y by the coin, and alternate. This is an almost surely continuous function of the configuration on bounded windows (no point at 0, all points simple). So the labelled halves converge jointly; the limit of the chosen half is the beta = 4 process stretched by 2. In an interval holding n points of the beta = 1 process the chosen half has ceil(n/2) or floor(n/2) points, with probability 1/2 each. QED
Consequence: under Palm measure the L-th neighbour in the chosen half is the 2L-th neighbour in the full process (Campbell's formula for the pair process), so s_L(beta = 4) has the law of s_{2L}(beta = 1)/2.

**Lemma 5.** m_+-(t) = t +- S(2t)/2. For t >= 1: V_+-(t) = (1/(2pi^2))log t + O(1). For each m >= 1: Tr K_+^m - Tr K_-^m = 1/2 + O(t^{-a}). Therefore kappa_m(M_+(t)) - kappa_m(M_-(t)) = O(t^{-a}) for every m >= 2.

Proof. m_+- = int_0^t(1 +- K(2x))dx. Put T_m = Tr K_+^m - Tr K_-^m = Tr(J A^m), A = A_t, P = 1_{(-t,t)}, Q = 1-P. T_1 = S(2t) = 1/2 + O(1/t). We show T_m - T_{m+1} = Tr(JB) = O(t^{-a}), where B = A^m - A^{m+1} = PKQKP A^{m-1} (as K^2 = K).

*Basic estimate.* For g in C_c^inf(R), P = 1_{y<t} - 1_{y<-t} gives [g(D),P] = C_t - C_{-t} with C_e = [g(D),1_{y<e}] = 1_{y>e}g(D)1_{y<e} - 1_{y<e}g(D)1_{y>e}. The kernels of these two pieces are Schwartz functions of x-y restricted to a quadrant x-e, e-y > 0 (or reversed), so with their derivatives they are rapidly decaying in |x-e|+|y-e|. Hence ||w_e^a C_e w_e^a||_1 <= C independent of e: a kernel F(x,y) on (0,inf)^2, smooth and rapidly decaying with d_xF, is minus the product of the Hilbert-Schmidt kernels 1_{u>x}(1+u)^{-2} and (1+u)^2 d_uF(u,y). [int int_{u>x}(1+u)^{-4} is finite.] If X, Y are finite products of operators from {P, Q, K, g_1(D), g_2(D), ...}, g_i in C_c^inf, and e = +-t, then
  |Tr(J X C_e Y)| <= C t^{-a}.        (5.1)
Indeed the trace is Tr(w_e^aC_ew_e^a . w_e^{-a}YJXw_e^{-a}). With X' = JXJ, a product of the same type, YJXw_e^{-a} = YX'w_{-e}^{-a}J. So the operator norm of the second factor is at most sup(w_e^{-a}w_{-e}^{-a}) . ||w_{-e}^aYX'w_{-e}^{-a}|| <= (1+2t)^{-a}C by (4.0).

*Use of a frequency switch.* Take psi in C_c^inf(R) real, odd, psi = 1 near pi, psi = -1 near -pi; write psi for psi(D). Then J psi = -psi J, [psi,K] = 0, and eta := (1-psi^2)1_{[-pi,pi]} is in C_c^inf.
 I. Tr(J psi^2B) = Tr(J psi B psi) + Tr(J psi[psi,B]), and Tr(J psi B psi) = Tr(psi J psi B) = -Tr(J psi^2B). So Tr(J psi^2B) = (1/2)Tr(J psi[psi,B]). [psi,A] = [psi,P]KP + PK[psi,P], so by Leibniz [psi,B] is a finite sum of terms X[psi,P]Y as in (5.1). Total O(t^{-a}).
 II. Tr(J(1-psi^2)B): (1-psi^2)PKQKPA^{m-1} = -[psi^2,P]KQKPA^{m-1} + P(1-psi^2)K Q KPA^{m-1}. The first term is of type (5.1). In the second, P eta(D)Q = [P,eta(D)]Q, again type (5.1). Total O(t^{-a}).
So T_m = 1/2 + O(t^{-a}) for all m.

Variances: V_+-V_- = T_1-T_2 = O(t^{-a}) and V_++V_- = Tr A(1-A) = (1/pi^2)log t + O(1) by (4.2) (interval length 2t).
Cumulants: as power series in w-1, log det(1+(w-1)K_+) - log det(1+(w-1)K_-) = sum_j (-1)^{j+1}(w-1)^jT_j/j, which is (1/2)log w with each coefficient changed by O(t^{-a}). Put w = e^{i theta} and compare coefficients of theta^m. QED

**Lemma 6.** M_+ and M_- satisfy (H1), (H2), (H3') with b(t) = +-K(2t), for theta_0 = min(r/2,1) and some c > 0. Moreover d/dt kappa_m(M_+-(t)) = O(t^{-a}) for m >= 2.
Proof. (H1), (H2) as for Theorem B, with V_+- from Lemma 5, |m_+- - t| <= C and V_+-(t) <= m_+-(t) <= Ct. For (H3'): rho^+-_t = e^{-i theta t}D_+-, so by Lemma 4(a) its derivative is rho(+-i theta K(2t) + h_+-), and |rho-1| <= |theta|E|M_+--t| <= C|theta|t^eps, |K(2t)| <= C/t. So the derivative is +-i theta K(2t) + O(theta^2 t^{-c}). The last claim: h_+- = sum_{m>=2}(i theta)^m/m! d/dt kappa_m(M_+-), and Cauchy's estimates. QED

**Proof of Theorem C, beta = 4.** By (F2) phi_s = (rho^+_s + rho^-_s)/2. (H1), (H2) follow from Lemma 6; for (H3) the linear terms +-i theta K(2s) cancel. Theorem A applies. QED

**Proof of Theorem C, beta = 1.** (H2) near theta = pi is not needed, thanks to an integer identity. Let l_+ = ceil(L/2), l_- = floor(L/2). For all integers n and L
  |L-n| = |l_+ - ceil(n/2)| + |l_- - floor(n/2)|.        (5.2)
Check: L = 2l, any n: ceil(n/2) and floor(n/2) are both <= l or both >= l, and their sum is n. L = 2l+1, n = 2j+1: both terms are |l-j|, and |L-n| = 2|l-j|. L = 2l+1, n = 2j: |l-j+1|+|l-j| = |2(l-j)+1|, as l-j is an integer.
So by (F1) E|L-N_1(s)| = E|l_+-M_+(s/2)| + E|l_--M_-(s/2)|. Also |N_1(s)-s| <= |ceil(N_1/2)-s/2| + |floor(N_1/2)-s/2|, so N_1 satisfies (H1), and Lemma 1 and (1.2) hold.
Let W = L^a', a' = c/(2k+2), |s-L| <= W, x = L-s, sigma = 0 for even L and 1 for odd L, so l_+- = (L +- sigma)/2. Lemma 2 for M_+- at l_+-, t = s/2 (here |t-l_+-| <= (W+1)/2 <= W), gives with f_+- = f_{l_+-} built from M_+-
  E|L-N_1(s)| = int f_+(y)(1/2)|x-(2y-sigma)|dy + int f_-(y)(1/2)|x-(2y+sigma)|dy + O(W log(2+W)L^{-c}) = int g(y)|x-y|dy + O(...),
where g is the mean of the push-forward of f_+ under y -> 2y-sigma and of f_- under y -> 2y+sigma:
  g^(theta) = (1/2)[e^{-i sigma theta}f_+^(2theta) + e^{i sigma theta}f_-^(2theta)].
int g = 1, g has the decay needed in Lemma 3, and mu_1 = int yg = (m_+(l_+)-l_+)+(m_-(l_-)-l_-) = (S(2l_+)-S(2l_-))/2 = O(1/L). As in section 3, E^0(s_L-L)^k = (-1)^k int y^kg + O(L^{-delta}) (the mu_1 error is W^{k-1}/L <= L^{-1/2}, as we may take c <= 1).
It remains to compare the Taylor coefficients at theta = 0 of g^ and of phi_{N_1(L)}/tau. Errors "≈" below mean: each Taylor coefficient up to order k changes by O(L^{-delta}). Put Z(theta) = exp(sum_{2<=m<=k} kappa_m(M_+(L/2))(2i theta)^m/m!); its coefficients are O(L^eps). By Lemma 6 (change of t by at most 1/2) and Lemma 5, rho^+_t(2theta) ≈ e^{i theta/2}Z and rho^-_t(2theta) ≈ e^{-i theta/2}Z for t = L/2 and t = l_+-. Since tau(2theta) = tau(theta)cos^2(theta/2):
 sigma = 0: g^ ≈ cos(theta/2)Z/tau(2theta) = Z/(cos(theta/2)tau(theta)).
 sigma = 1: g^ ≈ (1/2)(e^{-i theta/2}+e^{i theta/2})Z/tau(2theta), the same.
For N_1 = N_1(L), the limit form of (5.0) at z = e^{i theta} reads E e^{2i theta M_+(L/2)} + e^{i theta}E e^{2i theta M_-(L/2)} = (1+e^{i theta})E e^{i theta N_1}. Multiply by e^{-i theta L}e^{-i theta/2}:
 phi_{N_1(L)}(theta) = [e^{-i theta/2}rho^+_{L/2}(2theta) + e^{i theta/2}rho^-_{L/2}(2theta)]/(2cos(theta/2)) ≈ Z/cos(theta/2).
So g^ ≈ phi_{N_1(L)}/tau, and the end of the proof of Theorem A applies word for word. QED

Remark. For k = 2 only the case m <= 2 of Lemma 5 enters.

**Proof of Proposition D.** Put a = ceil(n/2)-s, b = floor(n/2)-s with n = N_1(2s). a-b is 0 or 1 and E(a-b) = m_+(s)-m_-(s) = S(2s). V_1(2s) = E(a+b)^2 = 2Ea^2+2Eb^2-E(a-b)^2 = 4V_4(s) - S(2s), because V_4(s) = (Ea^2+Eb^2)/2 by (F2) (N_4(s) has mean s). The second identity is the consequence stated after (F2). (Likewise kappa_k(s_L)_{beta=4} = 2^{-k}kappa_k(s_{2L})_{beta=1}.) Two integrations by parts give S(2L) = 1/2 - 1/(2pi^2L) + O(L^{-2}) for integer L. Combine: V_4-v_4 = [V_1(2L)-v_1(2L)]/4 + 1/8 - 1/(8pi^2L) + O(L^{-2}), and 1/24+1/8 = 1/6. QED

**Proof of Theorem F.** (i) The formulas [1, (1.3)-(1.5)] for the number variance (classical, [3], [5]) give V(L) = 2a[log(2 pi L) + v_beta + gamma + 1] + O(1/L). Subtract Theorem B or C with k = 2.
(ii) Write v(L) = 2a log L + b + O(L^{-delta}), b = 2a[log(2 pi) + v_beta + gamma + 1] - 1/6. As s_L is a sum of L consecutive spacings of a stationary sequence, v(L) = L c_0 + 2 sum_{l<L}(L-l)c_l. With d_L = c_0 + 2 sum_{l<L} c_l this reads v(L+1)-v(L) = d_{L+1}, v(0) = 0, and v(L) = L d_L - 2R_L with R_L = sum_{l<L} l c_l. Summation by parts:
  sum_{L=1}^{M} L d_L = sum_{L=1}^{M} L(v(L)-v(L-1)) = M v(M) - sum_{L=1}^{M-1} v(L) = 2aM + o(M),
because sum_{L<M} log L = M log M - M + O(log M). So the averages of L d_L tend to 2a, and those of R_L + v(L)/2 to a. Finally S_L = R_L + a sum_{l<L} 1/l = R_L + a(log L + gamma) + O(1/L) = (R_L + v(L)/2) - b/2 + a gamma + O(L^{-delta}). The averages tend to a - b/2 + a gamma = 1/12 - a[log(2 pi) + v_beta]. QED

**Proposition G (PROVED as an implication; its hypothesis is OPEN).** Suppose that for beta = 1 the covariance c_l of a spacing and the l-th next one satisfies
  c_l = -1/(pi^2 l^2) + O(log l/l^4).        (*)
Then Conjectures A, B and C of [1] hold for beta = 1 and beta = 4, A and B with the stated error orders.
Proof. beta = 1, a = 1/pi^2. d_L converges since sum c_l does, and its limit is 0 because v(L)/L -> 0. So d_L = -2 sum_{l>=L} c_l = 2a(1/L + 1/(2L^2)) + O(log L/L^3), using sum_{l>=L} l^{-2} = 1/L + 1/(2L^2) + O(L^{-3}). By (*) the series in Conjecture C converges, and by Theorem F(ii) its sum is S = 1/12 - a[log(2 pi) + v_1]. Hence R_L = S - a sum_{l<L} 1/l + O(log L/L^2) = S - a(log L + gamma - 1/(2L)) + O(log L/L^2), and
  v(L) = L d_L - 2R_L = 2a + a/L - 2S + 2a(log L + gamma) - a/L + O(log L/L^2) = 2a[log(2 pi L) + v_1 + gamma + 1] - 1/6 + O(log L/L^2).
This is Conjecture B; Conjecture A follows, as the error in the formula for V_1(L) at integer L is O(L^{-2}) ([1, (1.4)]). For beta = 4, A follows from Proposition D and B from v(L) at beta = 4 being v(2L)/4 at beta = 1: the constants agree because (1/(2 pi^2))(v_4 - v_1 - log 2) = 1/8 = 1/6 - 1/24. A beta = 4 spacing is half the sum of two consecutive beta = 1 spacings, so its covariances are (2c_{2l}+c_{2l-1}+c_{2l+1})/4 = -1/(4 pi^2 l^2) + O(log l/l^4), and the series in C converges. QED
Numerically (*) fits for l up to 31 (NUMERICAL).

## 6. Counterexamples (Proposition E)

Erlang-2 with mean 1 is the sum of two exponentials of rate 2; its variance is 1/2, so v(L) = L/2. Its renewal density is u(s) = 1-e^{-4s} (Laplace transform q/(1-q), q = 4/(2+p)^2, equal to 4/(p(p+4))). For a stationary simple process of intensity 1, V(0) = 0, V'(0+) = 1, V'' = 2(u-1) = -2e^{-4s}. So V(s) = s/2 + (1-e^{-4s})/8. Poisson: V = v = L. Shifted lattice: N(L) = L, s_L = L.
Perturbed lattice n+U+xi_n: the cells [n+U-1/2, n+U+1/2] tile the line and each holds one point, uniform in its cell. So the L-th neighbour of the point in cell n is the point in cell n+L, and s_L = L + xi-xi' has the law of L+T: v(L) = 1/6, kappa_4(s_L) = -1/60. For integer L >= 1 the interval (0,L] contains L-1 whole cells and cuts two, at the same relative position. If q is the part of the left cell to the right of 0, q is uniform on [0,1] and N(L)-L = B-B' with B, B' independent Bernoulli(q) given q. So E(N(L)-L)^2 = E(N(L)-L)^4 = E 2q(1-q) = 1/3, V(L) = 1/3, kappa_4(N(L)) = 1/3-3/9 = 0. QED
In the renewal examples (H2) holds, while (H1) and (H3) fail (V' does not tend to 0). For the lattice (H2) fails, and (H3) too (V(s) = {s}(1-{s}) does not settle; its mean over a period is 1/6). For the perturbed lattice (H1) holds, but (H3) fails: for s >= 1 the two ends of (0,s] lie in different cells, and N(s)-s is a sum of two centred Bernoulli variables, independent given q, with parameters q and q', q uniform, q+q' = s mod 1. So phi_s has period 1 in s for s >= 1. It is not constant: with g(q) = q(1-q), E(N(s)-s)^4 = 2 E g(1-3g) + 6 E g(q)g(q') = 2/15 + 6 E g(q)g(q'), which is 2/15+1/5 = 1/3 for integer s and 2/15+11/80 = 13/48 for half-integer s > 1. Under (H3) its change over half a period would tend to 0 for |theta| <= 2theta_0, and the analytic functions phi_1, phi_{3/2} would coincide. (The variance does not show this: V(s) = 1/3 for all s >= 1.) Also phi_L(theta) = 1-(2/3)sin^2(theta/2) for integer L, so (H2) fails. The example shows that the law for k = 2 can hold by accident while k = 4 fails. We do not claim that each hypothesis is separately necessary.

## 7. Numerical checks (NUMERICAL; sim/check.py, large.py, f1f2.py, sumrule.py, about 1 min)

- v(1) = 0.28553, 0.17999, 0.10410 for beta = 1, 2, 4. V-v at L = 40: 0.16671, 0.16668, 0.16635. L(V_4-v_4-1/6) = -0.01199 (L=1), -0.01236 (L=10), -0.01254 (L=40); 1/(8pi^2) = 0.012665.
- kappa_4(N)-kappa_4(s_L) at L = 40: -0.01638, -0.01648, -0.00769; limit -0.01667. At beta = 4 convergence is slow: 0.0062, -0.0022, -0.0057, -0.0077 at L = 10, 20, 30, 40.
- kappa_3(N)+kappa_3(s_L) at L = 40: 0.0156, 0.0042, 0.0011, decreasing; limit 0.
- (5.2) checked for L in [-3,8], n in [-9,19]. Tests of (F1) (they are tests, not part of the proof): the law of the count of COE_10 computed from its Pfaffian agrees with the even and odd kernels to 5e-15 at three lengths; a sampled COE_60 gives (0.0013, 0.0666, 0.3847, 0.4340, 0.1072, 0.0062) for N_1(2.6) against (0.0016, 0.0670, 0.3818, 0.4348, 0.1090, 0.0057) from the kernels. (F2): CSE_5 agrees with the mixture to 4e-15.
- V_4(s) identity of Proposition D: residual below 5e-13 at s = 1.3, 4, 7.
- T_m for m = 1, 2, 3, 5, 8 oscillates around 1/2 (0.44 to 0.52 at t = 14.7, larger deviations for larger m). t|h_+| at theta = 0.4 is 0.0446, 0.0515, 0.0587, 0.0663 at t = 5, 10, 20, 40: consistent with |h_+| of order (log t)/t, better than the proved t^{-a}, a < 1/2.
- Theorem F(ii), sim/sumrule.py: at L = 30 the partial sums S_L are 0.02222, -0.00974, -0.01201 for beta = 1, 2, 4; the constants are 0.02212, -0.00977, -0.01203.
- Slow rates occur: for every r-th point of the beta = 2 process, V-v-1/6 fits -0.0293 L^{-1/2} (r = 2) and -0.054 L^{-2/9} (r = 3) for L = 5 to 40; at r = 3, V-v is still 0.143 at L = 40. (We did not prove (H1)-(H3) for these processes.)

The COE_10 and CSE_5 comparisons, the values of t|h_+| for t > 14.7 and the fits for every r-th point come from additional runs whose programs are not included.

## 8. OPEN

1. V_1-v_1 = 1/6 + o(1/L), hence the coefficient -1/(8pi^2) at beta = 4; more generally the error order O(log L/L^2) of [1, Conjectures A and B], and convergence of the series in [1, Conjecture C]. By Proposition G all of this follows from (*). A proof of (*) seems to need uniform asymptotics of D_+- up to theta = pi.
2. The optimal delta, also in terms of the c of (H2).
3. Sine_beta for general beta > 0: (H2) and (H3) are not known to us.

## References
[1] On the asymptotic duality of spectral variances in random matrix theory and the "1/6" formula. J. Math. Phys. 67, 123501 (2026). arXiv 2604.17150 (numbering of the arXiv version).
[2] Statistical properties of many-particle spectra. II. Two-point correlations and fluctuations. Ann. Phys. 113, 277 (1978).
[3] Random-matrix physics: spectrum and strength fluctuations. Rev. Mod. Phys. 53, 385 (1981).
[4] Surmise for random matrices' level spacing distributions beyond nearest-neighbors. J. Phys. A (2025). arXiv 2504.20134.
[5] Random Matrices, 3rd edition. Elsevier, 2004.
[6] Log-Gases and Random Matrices. Princeton University Press, 2010.
[7] Determinantal processes and independence. Probab. Surveys 3, 206 (2006).
[8] Note on singular integrals. Proc. Amer. Math. Soc. 8, 250 (1957).
[9] Statistical theory of the energy levels of complex systems. V. J. Math. Phys. 4, 713 (1963).
