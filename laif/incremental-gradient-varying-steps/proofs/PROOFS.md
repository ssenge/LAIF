# Incremental gradient descent with varying steps: proofs

References [1], [2], ... are those of the [README](../README.md). |.| is the Euclidean norm.

## 0. Setting

f_i(x) = F(x) + <a_i,x> for i = 1..n, n >= 2, with sum a_i = 0 and |a_i| <= G. The function F: R^d -> R is mu-strongly convex and L-smooth, that is, F is C^1 with
mu|x-y|^2 <= <grad F(x) - grad F(y), x-y> and grad F is L-Lipschitz. kappa = L/mu, x* is the minimiser of F, F* = F(x*). Where F has a Hessian, all f_i have the same one.
Since grad f_i - grad F = a_i, Assumption 2.4 of [1] holds with P = 0.

In step t = 1..T, T = nK, x_t = x_(t-1) - eta_t (grad F(x_(t-1)) + a_(i_t)). Each of the K epochs uses every index once, in some order. A fixed order is the same in all epochs.
In the upper bounds the steps depend only on mu, L, n, K (and a parameter of the schedule).

## 1. Theorem 1 (every step sequence, dimension at least 2)

Let n >= 2, K >= 1, kappa >= 2, K <= kappa/2. In dimension 2 there are F, a_1..a_n, a start x_0 with F(x_0) - F* = G^2/(882 mu K), and one order used in every
epoch, all independent of the steps, such that for EVERY sequence eta_1..eta_T in [0,1/L] and every t = 0..T

    F(x_t) - F* >= (D^2/882) G^2/(mu K),   D = (1-v)^(1.5(1+3K/kappa)/v),  v = 1.5/kappa.

The same bound holds for every convex combination of x_0..x_T. Values of c = D^2/882:

| cells | c |
|---|---|
| all n >= 2, kappa >= 2, K <= kappa/2 | 1.0e-9 |
| kappa >= 32, K <= kappa/2 | 5.1e-7 |
| K <= kappa/16 | 2.6e-5 |

For d > 2 add mu|x'|^2/2 in the other coordinates x', with start 0 there. The steps may depend on F and on the iterates.

**Instance.** h = mu K/2, eps = K^(-1/2), (s)_+ = max(s,0),

    F(x) = mu|x|^2/2 + (h/2) (x_2 + eps x_1)_+^2 + (h/2) (-x_2 + eps x_1)_+^2.

a_i = +G e_2 for the first floor(n/2) components, -G e_2 for the last floor(n/2), and 0 for the middle one if n is odd; the order is 1..n.
(The proof uses only that each epoch consists of a block of one sign, possibly the zero, and a block of the other sign, so the sign that
comes first may change from epoch to epoch.) x_0 = (-K^(1/2) z_0, 0) with z_0 = G/(21 mu K).

*Class.* F is mu|x|^2/2 plus convex functions, so it is mu-strongly convex. Where one bracket is active the largest eigenvalue is
mu + h(1+eps^2), where both are active the Hessian is mu I + h diag(2 eps^2, 2); both are at most mu + 2h = mu(1+K) <= L as kappa >= 2.
The minimiser is 0 and F* = 0.

**Idea.** The forces +-G shift x_2 by about G/(mu K) for a constant share of the time. The curvature there is about mu K. The gradient along the
flat direction x_1 contains eps h (|x_2| + eps x_1)_+, which does not change sign with x_2 and so does not average out.

**Step 1 (flat coordinate).** Put z = -eps x_1 and y = x_2. If z >= 0 then d_1 F = mu x_1 + eps h (|y| - z)_+, and eps^2 h = mu/2, so

    z_t = (1 - mu eta_t) z_(t-1) + (mu eta_t/2)(|y_(t-1)| - z_(t-1))_+ >= (1 - beta eta_t) z_(t-1) + (mu eta_t/2)|y_(t-1)|,  beta = 3 mu/2.   (1.1)

beta eta_t <= v <= 3/4, so z_t >= 0 for all t by induction. With W_t = prod_(s=t+1..T)(1 - beta eta_s):

    z_T >= W_0 z_0 + (mu/2) sum_t W_t eta_t |y_(t-1)|.                                                                                      (1.2)

**Step 2 (test function).** y_t = y_(t-1) - eta_t r_t - eta_t alpha_t, alpha_t = +-G or 0, r_t = mu y + h[(y-z)_+ - (-y-z)_+] at time t-1, so
|r_t| <= (mu+h)|y_(t-1)| <= (3/2) mu K |y_(t-1)|. Let delta = 1/(4 mu K). In an epoch let tau_t be the sum of its steps up to and including t.
Let 0 <= s_1 <= s_2 <= s_3 be the values of tau after the first block, after the zero step (s_2 = s_1 if there is none) and at the end. Define

    Theta(tau) = -min(delta, tau, s_1 - tau) on [0,s_1],  0 on [s_1,s_2],  +min(delta, tau - s_2, s_3 - tau) on [s_2,s_3]

(signs exchanged if the block -G comes first). Theta is 1-Lipschitz, |Theta| <= delta and Theta = 0 at both ends. Put q_t = Theta(tau_t), p_t = W_t q_t,
p_0 = 0. Then p = 0 at every epoch end, |q_t - q_(t-1)| <= eta_t (across epochs too, with q_(t-1) = 0), and -alpha_t p_t = G |p_t|.
Multiply the recursion for y_t by p_t and sum; summation by parts has no boundary terms:

    G sum_t eta_t |p_t| = sum_t p_t (y_t - y_(t-1)) + sum_t p_t eta_t r_t = sum_t (p_(t-1) - p_t) y_(t-1) + sum_t p_t eta_t r_t.

W_t - W_(t-1) = beta eta_t W_t gives |p_t - p_(t-1)| <= W_t|q_t - q_(t-1)| + |q_(t-1)|(W_t - W_(t-1)) <= W_t eta_t (1 + beta delta).
As beta delta <= 3/8 and (3/2) mu K delta = 3/8,

    G sum_t W_t eta_t |q_t| <= (7/4) sum_t W_t eta_t |y_(t-1)|.                                                                               (1.3)

**Step 3 (few bad steps).** Call t good if |q_t| = delta, else bad. If t is bad, tau_t lies in [0,delta), (s_1-delta, s_2+delta) or
(s_3-delta, s_3]. The steps are the intervals (tau_(t-1),tau_t], so those ending in an interval of length l have total length at most
l + 1/L, and at most l for the first one, which starts at 0. With s_2 - s_1 <= 1/L, the bad steps of an epoch sum to at most 4 delta + 3/L, and over the run

    beta sum_bad eta_t <= beta (4 K delta + 3K/L) = 1.5 (1 + 3K/kappa).                                                                       (1.4)

On [0,v], ln(1-s)/s is decreasing, so 1-s >= (1-v)^(s/v), and prod_bad (1 - beta eta_t) >= D.

**Step 4 (end).** Let P_t = prod over good s > t of (1 - beta eta_s) and P = P_0. Then W_0 >= D P, and W_t >= D P_t for good t. The sum of beta eta_t P_t over
good t telescopes to 1 - P. From (1.2) and (1.3),

    z_T >= D P z_0 + (mu/2)(4/7) G delta D (1-P)/beta = D [P z_0 + (1-P) G/(21 mu K)] = D G/(21 mu K).

Since F(x) >= mu x_1^2/2 = mu K z^2/2, F(x_T) >= D^2 G^2/(882 mu K).

**Step 5 (all iterates, averages).** For t < T stop the run at t. The last, partial epoch has the same blocks cut at t, and Theta is defined with
s_1, s_2, s_3 replaced by the times actually reached; its bad steps are again at most 4 delta + 3/L, and there are at most K epochs. So z_t >= D G/(21 mu K)
for every t (for t = 0 as D <= 1). z is linear in x and F(x) >= mu x_1^2/2, so a convex combination of iterates has the same bound on z, and F >= mu K z^2/2 there too. QED

*Table.* D is smallest at the largest K/kappa and the smallest kappa: v = 3/4, K/kappa = 1/2 gives D = 4^(-5); kappa >= 32 gives D >= 0.0214;
K <= kappa/16 (so kappa >= 16) gives D >= 0.153.

**Remarks.**

1. *More epochs.* The condition K <= kappa/2 is used only for mu(1+K) <= L. So Theorem 1 holds for all integers K with 1 <= K <= kappa - 1, with c = D^2/882 >= 1.0e-9.
2. *Longer steps.* F is mu(1+K)-smooth and 1+K <= 2K. So Theorem 1 with 2 mu K in place of L (that is, kappa = 2K) covers all steps in [0, 1/(2 mu K)], an interval that contains [0,1/L], with c = 1.0e-9, and c = 5.1e-7 for K >= 16.
3. *Start at the minimiser.* With z_0 = 0 the proof gives F(x_T) >= (1-P)^2 (D^2/882) G^2/(mu K), and P <= exp(1.5(1+3K/kappa) - 1.5 mu S) with S the sum of all steps.
   So if mu S >= 2 + 3K/kappa, at most the factor (1 - e^(-1.5))^2 >= 0.6 is lost.
4. *Smooth F.* Convolve F with a symmetric C^infinity probability density supported in a ball of radius rho. The result F_rho is C^infinity and in the same class, |grad F_rho - grad F| <= L rho,
   its minimiser moves by at most kappa rho, and since x - eta grad F(x) is nonexpansive for eta <= 1/L the iterates move by at most T rho, uniformly over
   all step sequences. So for rho small, depending on n, K, mu, L, G, Theorem 1 holds with c/2 and a C^infinity function F. The Lipschitz constant of its Hessian is not
   bounded independently of these parameters.
5. *Orders.* The bound is for the block order. It is not a statement about random reshuffling or about the best order.

## 2. Theorem 2 (dimension one, every order)

Let d = 1, Lam >= 1, T = nK >= 3 kappa Lam. Take eta_t = b(u+1)(u+2), u = T-t, b = 3 Lam/(mu T(T+1)(T+2)). For every F in the class and every order in every epoch,

    F(x_T) - F* <= 12 Lam^(2/3) G^2/(mu K^2) + L e^(-2 Lam) |x_0 - x*|^2,

and 6 Lam^(2/3) G^2/(mu K^2) if x_0 = x*. All n, K >= 1 with nK >= 3 kappa Lam are covered; K <= kappa/2 is not needed.

**Proof.** Let x* = 0, g = F', g(0) = 0. eta_1 = 3 Lam/(mu(T+2)) <= 1/L, eta_t is decreasing, and the last u steps sum to b u(u+1)(u+2)/3; all steps sum to Lam/mu.

*(a) Start at 0.* Let x_T > 0 (else reflect). Take y in (0,x_T) and gamma = g(y) > 0. Let t0 < T be the last time with x_(t0) <= y; it exists as x_0 = 0.
For t > t0+1 we have x_(t-1) > y, so g(x_(t-1)) >= gamma. For t = t0+1, x - eta g(x) is nondecreasing as eta <= 1/L, so
x_(t0) - eta g(x_(t0)) <= y - eta gamma. Adding up,

    x_T - y <= - sum_(t>t0) eta_t (gamma + a_(i_t)).

With A_t = a_(i_1)+..+a_(i_t), |A_t| <= nG/2 and A_T = 0, summation by parts gives
-sum_(t>t0) eta_t a_(i_t) = eta_(t0+1) A_(t0) - sum_(t=t0+1..T-1)(eta_t - eta_(t+1)) A_t <= nG eta_(t0+1).
With u = T - t0, eta_(t0+1) = b u(u+1), so, writing N = nG/gamma and w = u+2,

    0 < x_T - y <= b gamma u(u+1)(N - w/3) <= b gamma w^2 (N - w/3) <= (4/3) b gamma N^3 = B/gamma^2,   B = (4/3) b n^3 G^3 <= 4 Lam G^3/(mu K^3).

So g(y) <= (B/(x_T - y))^(1/2) for all y in (0,x_T). Let g(c) = gamma_0 := 2 Lam^(1/3) G/K with c > 0. F(c) <= g(c)^2/(2 mu) by strong convexity. If x_T <= c,
F(x_T) <= F(c). Otherwise x_T - c <= B/gamma_0^2, and

    F(x_T) - F(c) = int_c^(x_T) g <= 2 (B(x_T - c))^(1/2) <= 2B/gamma_0.

In both cases F(x_T) - F* <= gamma_0^2/(2 mu) + 2B/gamma_0 <= (2 + 4) Lam^(2/3) G^2/(mu K^2).

*(b) General start.* Run x' from 0 with the same order. In d = 1, x_t - x'_t = (1 - eta_t h_t)(x_(t-1) - x'_(t-1)) with h_t in [mu,L], so
|x_T - x'_T| <= e^(-Lam)|x_0|. With F(x'+s) <= F(x') + |g(x')||s| + L s^2/2 and |g(x')|^2 <= 2L(F(x') - F*), F(x_T) - F* <= 2(F(x'_T) - F*) + L e^(-2 Lam) x_0^2. QED

**Corollary (separable F).** If F(x) = sum_j F_j(<e_j,x>) for an orthonormal basis e_j, Theorem 2 applies to each coordinate with G, and the sum gives
12 d Lam^(2/3) G^2/(mu K^2) + L e^(-2 Lam)|x_0 - x*|^2 with the same schedule. So the lower bound of Theorem 1 needs coupled coordinates.

Lam = max(1, log(kappa^(1/2) mu K |x_0 - x*|/G)) makes the start term at most G^2/(mu K^2).

## 3. Theorem 3 (quadratic F, any order in each epoch)

In Sections 3 to 5 F is quadratic with Hessian H, mu I <= H <= L I. Let z_t = x_t - x*. The steps lie in [0,1/L].
For an eigenvalue h put Q_t(h) = prod_(s>t)(1 - eta_s h) (over s <= T), w_t(h) = eta_t Q_t(h). Q_t is in [0,1] and Q_T = 1.

(0.1) z_T = Q_0(H) z_0 - sum_t w_t(H) a_(i_t).   (Unroll z_t = (1 - eta_t H) z_(t-1) - eta_t a_(i_t).)
(0.2) h w_t = Q_t - Q_(t-1), so h sum_t w_t = 1 - Q_0.
(0.3) w_t - w_(t+1) = Q_(t+1) (eta_t - eta_(t+1) - h eta_t eta_(t+1)).
(0.4) With A_t = sum_(s<=t) a_(i_s): |A_t| <= nG/2 and A_t = 0 at epoch ends. (After j steps of an epoch |A| <= min(j,n-j) G.)
      Summation by parts: sum_t w_t(H) a_(i_t) = sum_(t<T) (w_t - w_(t+1))(H) A_t.
(0.5) F(x_T) - F* = |H^(1/2) z_T|^2/2 <= |H^(1/2) Q_0 z_0|^2 + |H^(1/2) noise|^2.

All upper bounds hold in every dimension, since |g(H)| = max |g(h)| over eigenvalues.

**Theorem 3.** Let kappa >= 2, Lam >= 1 and T >= 3 kappa Lam. With u = T - t take eta_t = b (u+1)(u+2), b = 3 Lam/(mu T(T+1)(T+2)). Then eta_t <= 1/L and, for every
order in every epoch (even chosen with knowledge of the schedule),

    F(x_T) - F* <= 2 e^(-2 Lam) (F(x_0) - F*) + 136 Lam G^2/(mu K^2),

and 21 instead of 136 if T >= 500. The first term may be replaced by mu |x_0 - x*|^2 e^(-2 Lam).

**Proof.** eta is largest at t = 1: 3 Lam/(mu(T+2)) <= 1/L. The sum of the steps with at most u-2 later steps is S_(u-1) = b(u-1)u(u+1)/3;
the total is Lam/mu.
*Start.* Q_0(h) <= e^(-h Lam/mu) <= e^(-Lam). For the distance version, h e^(-2h Lam/mu) is decreasing for h >= mu as 2 Lam >= 1.
*Noise.* Let D_u = sup_h h^(1/2)|w_t - w_(t+1)|, u = T-t >= 1. In (0.3) the bracket is a difference of two nonnegative numbers, so it is at most
their maximum, and Q_(t+1) <= e^(-h S_(u-1)). For u >= 2 use sup h^(1/2)e^(-hS) = (2eS)^(-1/2) and sup h^(3/2)e^(-hS) = (3/(2eS))^(3/2):

    2b(u+1)(2eS)^(-1/2)                       = b^(1/2) (6/e)^(1/2) ((u+1)/((u-1)u))^(1/2),
    b^2 u(u+1)^2(u+2) (3/(2eS))^(3/2)         = b^(1/2) (9/(2e))^(3/2) phi(u),   phi(u) = (u+1)^(1/2)(u+2)/((u-1)^(3/2)u^(1/2)).

(6/e)^(1/2) < 1.49, (9/(2e))^(3/2) < 2.131 and (u+2)/(u-1) > 1, so D_u <= 2.131 b^(1/2) phi(u). With v = u-1,
phi <= v^(-1/2)(1+3/v)(1+1/(2v)) = v^(-1/2) + 3.5 v^(-3/2) + 1.5 v^(-5/2), hence sum_(u=2)^(T-1) phi <= 2 T^(1/2) + 10.2.
For u = 1: the steps are 6b, 2b and h*6b <= 1, so the bracket is at most 4b, and D_1 <= 4b L^(1/2) <= 4 b^(1/2)/T because bL T(T+1) <= 1.
In total sum D_u <= C_T (bT)^(1/2), C_T = 4.262 + 22.5/T^(1/2). As bT <= 3 Lam/(mu T^2), (0.4) gives
|H^(1/2) noise| <= (nG/2) C_T (3 Lam/mu)^(1/2)/T = (3^(1/2)/2) C_T Lam^(1/2) G/(mu^(1/2) K). Square; T >= 6 gives (3/4)C_T^2 <= 136. QED

**Remark (comparison with Theorem 3.1 of [1]).** The instance used there for small steps starts at distance G/(mu K^(1/2)); Lam = max(1, (log K)/2) makes the start term at most
G^2/(mu K^2). All starting points used there are polynomial in the parameters, so Lam = O(log(kappa n K)) always suffices.
K <= kappa/2 and T >= 3 kappa Lam force n >= 6 Lam. In these cells the bound is o(G^2/(mu K)) once K/Lam grows.

## 4. Theorem 4 (quadratic F, one fixed order in all epochs: IGD, single shuffling)

Let n >= 2, Gam := T/(kappa R), and log T <= R <= K, T >= 24 kappa R (that is Gam >= 24). Take geometric steps

    eta_t = e^(-R/K)/(2L) * e^(-R(t-1)/T).

Then, with B = (2 pi^2/3) K/R (> 6.5 K/R),

    F(x_T) - F* <= 2 e^(-0.29 Gam)(F(x_0) - F*) + (G^2/mu) [ 1.32 (n/kappa) e^(-Gam/48) + 21.6 e^(-B) + n e^(-R)/(2 kappa^(1/2)) ]^2,

and the first term may be replaced by mu|x_0 - x*|^2 e^(-0.29 Gam).

**Corollary 4a.** For every real m >= 1, if K >= (m+1)^2 log^2 T and T >= 48 (m+1)^2 kappa log^2 T, then R = (m+1) log T gives
F(x_T) - F* <= mu|x_0-x*|^2 T^(-13(m+1)) + (G^2/mu) T^(-2m).
**Corollary 4b.** If K^(1/2) >= log T and n >= 192 kappa, then R = 2K^(1/2) gives noise part <= (G^2/mu) e^(-2 K^(1/2)).

*Proof of the corollaries.* (x+y+z)^2 <= 3(x^2+y^2+z^2) bounds the noise part by (3G^2/mu)[1.75 (n/kappa)^2 e^(-Gam/24) + 467 e^(-2B) + (n^2/(4 kappa)) e^(-2R)].
4a: Gam >= 48(m+1) log T, so the three terms are at most T^(-2m) times 1.75/(kappa K)^2, 467 T^(-11), 1/(4 kappa K^2) (use n/T = 1/K); three times
their sum is below 1. 4b: Gam = T/(2 kappa K^(1/2)) >= 96 K^(1/2), B >= 3.28 K^(1/2), and n <= T/K <= e^(K^(1/2))/K. QED

**Proof of Theorem 4.** Let lam = R/T, q = e^(-lam), eta_1 = e^(-R/K)/(2L). Note lam n = R/K <= 1, so lam <= 1/2.

*Step 1: infinite continuation.* Continue the same schedule and order for t > T. Its weights are values g(t) of the entire function
g(tau) = zeta prod_(j>=1)(1 - h zeta q^j), zeta = eta_1 e^(-lam(tau-1)). Let z_inf be the limit. Then z_inf = Q_tail(H) z_T - tail, with
Q_tail = prod_(t>T)(1 - H eta_t), tail = sum_(t>T) g(t)(H) a_(i_t). Subtracting the start part,

    noise_T = Q_tail^(-1)(noise_inf - tail).                                                              (4.1)

Q_tail >= 1 - L eta_1 e^(-R)/(1-q) >= 1 - 0.75 (T/R) e^(-R) >= 1/2, from 1/(1-q) <= 1 + 1/lam <= 1.5/lam, R >= log T and R >= 1.5 (T >= 48).
For t > T, w_t - w_(t+1) = Q eta_t (1 - q - h q eta_t) lies in [0, eta_t - eta_(t+1)], since h eta_t <= 1-q there. So by (0.4)
|H^(1/2) tail| <= (nG/2) L^(1/2) eta_(T+1) <= nG e^(-R)/(4 L^(1/2)).

*Step 2: modulus.* If 0 <= z <= 1/2 and |phi| <= pi/3 then |1 - z e^(i phi)|^2 = 1 - 2z cos(phi) + z^2 <= 1 - z cos(phi) <= 1 - z/2, because z <= 1/2 <= cos(phi).
So |1 - z e^(i phi)| <= e^(-z/4). For Re tau >= 1 - n/2 we have |h zeta| <= L eta_1 e^(lam n/2) <= 1/2. For |Im tau| <= pi/(3 lam) the phase of zeta is
at most pi/3. With r = |zeta| and q/(1-q) = 1/(e^lam - 1) >= 1/lam - 1/2 >= 3/(4 lam):

    |g(tau)| <= r exp(-(3/16) h r/lam).                                                                   (4.2)

Since dr = -lam r d(Re tau), the integral of |g| along any horizontal line in this strip is at most 16/(3h).

*Step 3: W_i does not depend on i.* Let W_i = sum_(k>=0) g(kn+i), psi(z) = g(nz+i), beta = pi/(3 lam n) = pi K/(3R). The function 1/(e^(2 pi i z) - 1) has residue
1/(2 pi i) at the integers. Integrate psi(z)/(e^(2 pi i z)-1) around {Re z >= -1/2, |Im z| <= beta}; psi decays at the right end. On the upper half write
1/(E-1) = -1 + E/(E-1) with E = e^(2 pi i z); the part -1 gives the real integral by Cauchy's theorem. Hence

    W_i = int_(-1/2)^inf psi(x) dx + r_i.

On the horizontal sides the kernel is at most 1/(e^(2 pi beta) - 1). On Re z = -1/2, E = -e^(-2 pi y), so the kernels are at most e^(-2 pi |y|), with integral at most 1/pi
over both halves. Let F_0(h) be the supremum of |g| over 1 - n/2 <= Re tau <= n/2 in the strip. Then
|r_i| <= (2/(e^(2 pi beta) - 1)) * 16/(3nh) + F_0/pi, and 2 pi beta = B > 6.5. The integral is (1/n) int_(i-n/2)^inf g, which differs from
c(h) = (1/n) int_(n/2)^inf g by at most F_0. Therefore

    |W_i - c(h)| <= 1.32 F_0(h) + 10.8 e^(-B)/(nh).                                                        (4.3)

In that range of Re tau, r <= 1/(2L) and r >= eta_1 e^(-lam n/2) >= e^(-3/2)/(2L) >= 1/(9L), so (4.2) gives F_0(h) <= (1/(2L)) e^(-(h/mu) Gam/48).

*Step 4.* noise_inf = sum_i (W_i - c)(H) a_i as sum a_i = 0. h^(1/2) e^(-(h/mu)Gam/48) is decreasing on h >= mu as Gam >= 24. So
|H^(1/2) noise_inf| <= (G/mu^(1/2)) [0.66 (n/kappa) e^(-Gam/48) + 10.8 e^(-B)]. Insert this and the tail bound into (4.1); the factor 2 gives the bracket of the theorem.

*Step 5: start.* sum_(t<=T) eta_t >= eta_1 (1 - e^(-R))/lam >= T/(2eLR) * (1 - e^(-3.1)) >= 0.175 T/(LR), as R >= log T >= log 48 > 3.1. So Q_0(h)^2 <= e^(-0.35 Gam h/mu) <= e^(-0.29 Gam h/mu); for the distance version
h Q_0^2 <= mu e^(-0.29 Gam), decreasing in h as 0.29*24 >= 1. Use (0.5). QED

**Remark (cells of the regime K <= kappa/2 of [1]).** The noise bound is below G^2/(mu K) as soon as K >= C log^2 T and n >= C (kappa/K) log^2 T.
Example with the constants above: n = 14400, K = 64, kappa = 128, R = 15, start distance G/(mu K^(1/2)): the gap is at most 4.9e-5 G^2/mu, while G^2/(32 mu K) = 4.8e-4 G^2/mu
(1/32 is the constant for the first instance in the proof of Theorem 3.1 of [1]). The constants are loose: for n = 2500, K = 40, kappa = 80, R = 13 the computed worst
case of the noise is 3e-9 G^2/mu and the bound is 31 G^2/mu. So for moderate sizes the gain is seen numerically only.

## 5. Theorem 5 (lower bounds for quadratic functions)

**5a (start, every schedule in [0,1/L], kappa >= 2).** F = f_i = mu x^2/2, x_0 = D: gap >= (mu D^2/2)(1-1/kappa)^(2T) >= (mu D^2/2) 16^(-T/kappa), by 1-x >= 4^(-x) on [0,1/2].
With the start D = G/(mu K^(1/2)) of [1]: gap >= G^2/(2 mu K) * 16^(-T/kappa).
So the bound G^2/(mu K) does hold for every schedule if T <= C kappa, and reaching G^2/(mu K^2) from this start needs T >= kappa log(K/2)/log 16.
Theorem 3 needs T >= 3 kappa max(1, (log K)/2). So among steps of at most 1/L its condition on T is sharp up to a constant for K >= 3.

**5b (orders may change; every schedule in [0,1/L]; n >= 2, kappa >= 2).** For every schedule there are h in {mu, 2mu}, F = h x^2/2, |a_i| <= G, orders for the epochs and
|x_0| <= G/(mu K) with F(x_T) - F* >= 8e-8 G^2/(mu K^2).
So Theorem 3 is optimal up to the constant and the factor Lam.

*Proof.* Take a_i = G for floor(n/2) indices, -G for as many, 0 for the rest. The best order in an epoch with weights w_1..w_n gives sum a w = G V(w), V(w) = sum|w_i - median|, and
all epochs can be given the same sign. Fix an epoch; w = w(mu), w' = w(2mu), q = Q at its end for h = 2mu, p = prod over the epoch of (1-2mu eta). By (0.2) W' = sum w'_i = q(1-p)/(2mu).
Let r_i = w'_i/w_i = prod_(s>i) rho_s, rho_s = (1-2mu eta_s)/(1-mu eta_s) <= 1 - mu eta_s (r_i is defined by the product also if eta_i = 0). For i < j
r_i w_i - r_j w_j = r_i(w_i - w_j) - (r_j - r_i) w_j and r_i <= 1, so
|w'_i - w'_j| + |w_i - w_j| >= (r_j - r_i) w_j = w'_j (1 - prod_(i<s<=j) rho_s).
Also V(w) >= (1/n) sum_(i<j)|w_i - w_j|. If V(w') >= W'/8, then V(w') >= q(1-p)/(16 mu) >= 0.0032 q(1-p)^2/mu. Otherwise let A be the first floor(n/2) indices, B the others, M = sum_B w', m' the median:
|W' - n m'| <= V(w') and |M - |B| m'| <= V(w') give M >= (W' - V)/2 - V >= 5W'/16. For i in A, j in B, eta_s >= w'_s/q gives
1 - prod rho >= 1 - e^(-y), y = (mu/q) sum_(s in B, s<=j) w'_s <= mu W'/q <= 1/2, and 1 - e^(-y) >= 0.7869 y. Hence
V(w) + V(w') >= (|A|/n) 0.7869 (mu/q) M^2/2 >= (1/3)(0.7869/2)(25/256)(1/4) q(1-p)^2/mu >= 0.0032 q(1-p)^2/mu.
Sum over epochs, with Q = Q_0(2mu): sum q(1-p) = 1 - Q and Cauchy-Schwarz with sum q <= K give sum_e (V + V') >= 0.0032 (1-Q)^2/(mu K).
If Q >= 1/2 take F = mu x^2, a = 0, x_0 = G/(mu K): gap >= G^2/(4 mu K^2). Otherwise one h has noise >= 0.0016 G/(4 mu K) from x_0 = 0, and the gap is at least (mu/2) times its square. QED

**5c (fixed order, epoch-wise constant steps in [0,1/L], kappa >= 2).** There is one 2-dimensional F with common Hessian mu I, fixed a_i and x_0 (independent of the schedule), with
F(x_T) - F* >= G^2/(1200 mu K^2) for every such schedule.
So the decay beyond K^(-2) in Theorem 4 comes only from the variation of the steps inside an epoch.

*Proof.* F = mu(x^2+y^2)/2. First coordinate: no noise, x_0 = G/(mu K). Second: start 0, a = G for the first floor(n/2) positions, -G for the last floor(n/2), 0 in the middle if n is odd.
In epoch k let p = 1 - mu eta, phi = p^floor(n/2), P = p^n, q_k = product of the later P. The epoch adds -(G/mu) q_k (1-phi)(1-p'phi) to sum w a, p' = 1 for even n and p for odd n: always the same sign.
Even n: P = phi^2 and (1-phi)^2 >= (1-P)^2/4. Odd n: P >= phi^3 and P >= (p phi)^2, so the product is at least (1-P)^2/6. Then |y_T| >= (G/(6mu)) sum q_k(1-P_k)^2 >= (G/(6 mu K))(1-Q)^2, Q = Q_0(mu).
If Q >= 1/2 the first coordinate gives G^2/(8 mu K^2); otherwise the second gives (mu/2)(G/(24 mu K))^2 = G^2/(1152 mu K^2). QED

**5d (fixed order, every schedule in [0,1/L] with last step eta_T >= rho/L, rho > 0, kappa >= 2).** Then some h in [mu,L] and zero-sum a, |a_i| <= G, x_0 = 0 give gap >= (G^2/(2L)) (rho/8)^(2T).
In particular no schedule with eta_T > 0 is exact, and eta_T = 1/L gives gap >= G^2/(2L).
*Proof.* P(h) = h sum_t w_t(h) a_(i_t) is a polynomial of degree <= T. At h* = 1/eta_T >= L all w_t with t < T vanish, so |P(h*)| = |a_(i_T)| = G (one a_i = G, another -G). By Chebyshev's growth bound
max_([mu,L])|P| >= G/T_T(y), y = (2h* - L - mu)/(L - mu) <= 4/rho - 3, T_T(y) <= (2y)^T <= (8/rho)^T. The gap is P^2/(2h) >= P^2/(2L). If eta_T = 1/L then h* = L is admissible itself. QED
This is far below the upper bound of Theorem 4. The optimal rate for a fixed order is open.
