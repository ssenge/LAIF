# Proofs

[1] = arXiv:2209.05764. log is the natural logarithm. The constants are not optimized.

## Setting and results

G connected simple graph, n >= 2 vertices, degrees <= D, pi(v) = deg v, P = simple random walk, L = I - P.
<f,g> = sum_v pi(v) f(v) g(v), |f|^2 = <f,f>. L is self-adjoint for <.,.>, with 0 <= L <= 2. P(v,v) = 0.
Each v has a rate-1 Poisson clock; a ring at v replaces f(v) by Pf(v).
f_0(v) are i.i.d. in [0,1] with mean mu, independent of the clocks. osc = max - min, tau_eps = inf{t : osc f_t <= eps}.
osc f_t is nonincreasing in t, so {tau_eps > t} = {osc f_t > eps}.

Put c_* = 1/44288 and K(t) = 3 sqrt t + 2t/n.

**Theorem 1 (local tail).** For n >= 4, t >= 36, every vertex o and every eps in (0,1],

    P(|f_t(o) - mu| >= eps) <= exp(-2K(t)) + 2 exp( -c_* eps^2 t / (D K(t)) ).

On an infinite connected graph with degrees <= D, for all t >= 36 and eps in (0,1],

    P(|f_t(o) - mu| >= eps) <= 3 exp( -(c_*/3) eps^2 sqrt t / D ).

**Theorem 2 (consensus time).** There is C(D) such that for every connected G with n >= 2 vertices and degrees <= D
and **every eps in (0,1]**

    E tau_eps <= C(D) eps^-4 (log n)^2.

More precisely, with a_0 = sqrt(112 D log n/(c_* n)): for a_0 <= eps <= 1, P(tau_eps > C_1^2 D^2 eps^-4 log^2 n) <= 3 n^-6
with the absolute constant C_1 = 168/c_*; and for eps < a_0 <= 1, E tau_eps <= C(D) n^2 (1 + log(a_0/eps)).

**Theorem 3 (sharpness for bounded opinions).** On the n-cycle with f_0(v) i.i.d. uniform on {0,1}, there are an absolute c > 0
and n_0 with E tau_eps >= c eps^-4 log^2 n for all n >= n_0 and n^(-1/9) <= eps <= 1/16.

So for fixed D and in this range of eps the powers 4 and 2 are both optimal within the class. Claim 6.3 of [1] is stated for standard *normal* opinions, which are not
[0,1]-valued; Theorem 3 supplies the matching statement for the class of Theorem 2.

**Idea.** Run the weights backwards from (o,t). The quadratic form <q,(1/t+L)^(-1) q> of their density q falls at each ring by about
pi q(v)^2, up to small terms, and is O(sqrt t) at the start. Hence at some random time s <= t the weights have sum m_s(v)^2 <= C/sqrt t, except with
probability e^(-c sqrt t). (At a *fixed* time this fails in general: a binary tree of k vertices hanging on a line, k large enough, collects its mass in its root
with probability at least e^(-Ck).) From there on run f forward for the remaining time t-s, starting from i.i.d. opinions, and
bound the exponential moment of the averaged opinion by a supermartingale that needs only the l2 norm of the weights.

## Backward weights

Fix o and t. Read the clocks backwards from time t. Let m_0 = 1_o; when v rings, the weight m(v) is moved to the neighbours of v
in equal parts. Then for all 0 <= s <= t

    f_t(o) = sum_v m_s(v) f_{(t-s)-}(v),                                                   (1)

where m_s is right-continuous in s and depends only on the clocks in [t-s,t], and f_{u-} is the field just before time u (f_{0-} = f_0). Let q_s = m_s/pi and Q_s = |q_s|^2 = sum_v m_s(v)^2/pi(v).
By reversibility a ring at v changes q into q - q(v) L1_v.

**Lemma 1.** Let G_t = (1/t + L)^(-1). Then Gamma := max_v G_t(v,v)/pi(v) <= 3 sqrt t + 2t/n = K(t) for t >= 1.

Proof. Fix v, g = G_t 1_v/pi(v) >= 0. Then (1/t+L) g = 1_v/pi(v), so sum_u pi(u) g(u) = t, and
g(v) = <g,(1/t+L)g> >= <g,Lg> = sum over edges of (g(x)-g(y))^2. Let r = min(floor(sqrt t), n-1). The ball of radius r about v has at least r+1
vertices, so one of them, w, has g(w) <= t/(r+1). By Cauchy-Schwarz along a path of length <= r,
g(v) - g(w) <= sqrt(r g(v)) <= r/2 + g(v)/2, so g(v) <= 2t/(r+1) + r. If r = floor(sqrt t) this is <= 3 sqrt t; if r = n-1 <= sqrt t
it is <= 2t/n + sqrt t. QED

**Lemma 2.** Let n >= 4, t >= 36, K = K(t). Then P(Q_s > 16K/t for all s in [0,t]) <= e^(-2K).

Proof. K <= t/2 + t/2 = t. Let H_s = <q_s, G_t q_s> >= 0.
(a) H_s <= Gamma <= K always: G_t is positive definite, so <1_u/pi(u), G_t 1_v/pi(v)> <= Gamma by Cauchy-Schwarz, and
H = sum_{u,v} m(u) m(v) <1_u/pi(u), G_t 1_v/pi(v)> with sum m = 1.
(b) Ring at v. As L G_t = I - G_t/t and L G_t L = L - L G_t/t, where L G_t is a nonnegative operator,

    H' - H = -2 q(v) <1_v, L G_t q> + q(v)^2 <1_v, L G_t L 1_v>
          <= -2 pi(v) q(v)^2 + (2/t) m(v) (G_t q)(v) + pi(v) q(v)^2 = -y_v + z_v,

y_v = pi(v) q(v)^2, z_v = (2/t) m(v) (G_t q)(v). Here 0 <= y_v <= m(v)^2 <= 1, z_v >= 0, sum y_v = Q, and
sum z_v = 2H/t <= 2K/t <= 2.
(c) Let x_v = (z_v - y_v)/4, in [-1/4,1/2]. Then e^(x_v) <= 1 + x_v + x_v^2 and x_v^2 <= (y_v^2+z_v^2)/16 <= (y_v + 2z_v)/16. So the generator
applied to e^(H/4) is at most e^(H/4) times

    sum_v (x_v + x_v^2) <= -(3/16) Q + (3/8)(2K/t) <= (1/4)( -(3/4) Q + 3K/t ),

which is <= -(9/4) K/t while Q > 16K/t. Hence E[e^(H_t/4); Q > 16K/t on [0,t]] <= e^(K/4) e^(-9K/4). Since H >= 0, done. QED

## Forward exponential moment from l2 weights

**Lemma 3.** Let q : V -> [0,beta], and let g_s be the dynamics started from independent mean-zero g_0(v), each with values in one common interval of
length 1 that contains 0. For every r >= 0 and every real lam with |lam| beta <= 1/(16D),

    E exp( lam <q, g_r> ) <= exp( 173 D lam^2 |q|^2 ).

Proof. All g_s lie in that interval, so |g| <= 1 and l := Lg = g - Pg has |l| <= 1. Let w_s = e^(-(r-s)L) q for 0 <= s <= r. Then
0 <= w_s <= beta, |w_s| <= |q|, d/ds w_s = L w_s, w_r = q. Put k_s = w_s g_s and

    M_s = <w_s, g_s>,   V_s = <k_s, L k_s> >= 0,   C = 16D,   Y_s = lam M_s + C lam^2 V_s.

Let Gam(v) = sum_u P(v,u)(w(u)-w(v))^2. Then sum_v pi(v) Gam(v) = 2<w,Lw>, (Lw)^2 <= Gam and Gam <= beta^2.
Write Lk(v) = w(v) l(v) - e(v), e(v) = sum_u P(v,u)(w(u)-w(v)) g(u), so e(v)^2 <= Gam(v).

*Ring at v.* g(v) changes by -l(v), so M changes by -pi w l, and V changes by

    -2 pi w l Lk(v) + pi w^2 l^2 = -pi w^2 l^2 + 2 pi w l e <= -(1/2) pi w^2 l^2 + 2 pi Gam.

*Between rings.* dM/ds = <Lw,g> = <w,l>, which cancels the linear part of the M jumps. And
dV/ds = 2<g Lw, Lk> = 2<g Lw, w l - e> <= sum_v pi ( (1/4) w^2 l^2 + 4 (Lw)^2 + (Lw)^2 + e^2 ) <= sum_v pi( (1/4) w^2 l^2 + 6 Gam ).

*Quadratic part of the jumps.* The jump of Y at v is at most x_v = -lam pi w l + C lam^2( -(1/2) pi w^2 l^2 + 2 pi Gam ), and with
|lam| w <= |lam| beta <= 1/(16D):  |x_v| <= 1/16 + 1/32 + 1/8 < 1. So e^(x_v) - 1 <= x_v + x_v^2, and by (a+b+c)^2 <= 3(a^2+b^2+c^2)

    x_v^2 <= 3 lam^2 [ D + C^2 D/(4 (16D)^2) ] pi w^2 l^2 + 3 lam^2 [ 4 C^2 D/(16D)^2 ] pi Gam = lam^2 [ (15/4) D pi w^2 l^2 + 12 D pi Gam ].

*Sum.* The coefficient of lam^2 sum pi w^2 l^2 in the drift of e^Y is at most C(-1/2+1/4) + (15/4)D = -D/4 < 0. The coefficient of
lam^2 sum pi Gam is at most C(2+6) + 12D = 140D. So the drift of e^Y is at most e^Y 280 D lam^2 <w_s,Lw_s>. Since
d/ds |w_s|^2 = 2<w_s,Lw_s>, the integral of 280 D lam^2 <w,Lw> over [0,r] is at most 140 D lam^2 (|q|^2 - |w_0|^2), and

    E e^(Y_r) <= exp(140 D lam^2 |q|^2) E e^(Y_0).

*Start.* V_0 <= 2|k_0|^2 <= 2|q|^2, and by Hoeffding's lemma E e^(lam M_0) <= exp(lam^2 sum pi^2 w_0^2/8) <= exp(D lam^2 |q|^2/8).
So E e^(Y_0) <= exp((32 + 1/8) D lam^2 |q|^2). As V_r >= 0, e^(lam M_r) <= e^(Y_r). The total is 172.125 D <= 173 D. QED

*Remark (parity).* The term V, and not sum w^2 g^2, is what handles the alternating sign pattern on bipartite graphs: V falls by a
multiple of pi w^2 l^2 at every ring, with an error that only involves the gradient of w.

## Proof of Theorem 1

*Finite G.* K = K(t), b = 16K/t, sigma = inf{s : Q_s <= b}. By Lemma 2, sigma <= t outside probability e^(-2K). sigma is a stopping time for the
backward clocks, and Q is right-continuous, so Q_sigma <= b. On {sigma <= t}, given the backward clocks up to sigma, the
field g = f_{(t-sigma)-} - mu is the dynamics run for time t - sigma with fresh clocks from i.i.d. centred values (strong Markov property).
Put beta = 2b/eps, q^1 = min(q_sigma,beta), q^2 = q_sigma - q^1 >= 0. Then |q^1|^2 <= b, and
sum pi q^2 <= sum pi q_sigma 1{q_sigma > beta} <= Q_sigma/beta <= eps/2. By (1),

    f_t(o) - mu = <q^1,g> + <q^2,g>,   |<q^2,g>| <= eps/2.

By Lemma 3 and Markov, P(<q^1,g> >= eps/2 | sigma, q_sigma) <= exp(-lam eps/2 + 173 D b lam^2). Take lam = eps/(692 D b); it is allowed, since
lam beta = 1/(346 D) <= 1/(16D). The bound is exp(-eps^2/(2768 D b)) = exp(-c_* eps^2 t/(D K)). The same holds for the lower tail.

*Infinite G.* The set of vertices whose clocks or initial values influence f_t(o) is a.s. finite (it is dominated by a branching process with
bounded offspring and rate 1). Apply the finite bound to the ball B_R(o) with its induced graph, which is connected, has degrees <= D and at least R+1
vertices. Its value at o equals f_t(o) as soon as the influence set lies in B_{R-1}. Let R -> infinity: K -> 3 sqrt t, which gives
e^(-6 sqrt t) + 2 exp(-(c_*/3) eps^2 sqrt t/D), and the first term is smaller than exp(-(c_*/3) eps^2 sqrt t/D). QED

**Corollary.** The proof used only that the initial values are independent, centred and lie in one interval of length 1 that contains 0. So for independent mean-zero g_0(v) with
|g_0(v)| <= 1, Theorem 1 applied to g/2 gives the same bounds with eps replaced by eps/2. This is used in Theorem 3.

## Proof of Theorem 2

**Lemma 4.** For every initial f_0 with values in [0,1], E tau_eps <= (Dn^2/2)(1 + log(Dn^2/eps^2)).

Proof. Let U(f) = <f,Lf> = sum over edges of (f(x)-f(y))^2. A ring at v lowers U by exactly pi(v) (Lf(v))^2, so the drift of U is
-|Lf|^2 <= -gam U, with gam the smallest nonzero eigenvalue of L. With Pi = sum pi <= Dn and the pi-mean fbar,
Pi |f-fbar|^2 = (1/2) sum pi(u)pi(v)(f(u)-f(v))^2 <= (1/2) Pi^2 (n-1) U, so gam >= 2/(Dn^2). Also osc(f)^2 <= (n-1) U, and U_0 <= Dn/2. So

    P(tau_eps > s) <= n eps^-2 E U_s <= Lam e^(-gam s),   Lam = Dn^2/(2 eps^2),                         (2)

and E tau_eps <= integral of min(1, Lam e^(-gam s)) ds <= (1 + log^+ Lam)/gam. QED

*Case A: a_0 <= eps <= 1.* Then n >= 4, since a_0 > 1 for n <= 3. Let T = T(eps) = (C_1 D eps^-2 log n)^2, which is >= 36. If osc f_T > eps
then |f_T(o)-mu| > eps/2 for some o. By Theorem 1,
P(osc f_T > eps) <= n( e^(-2K) + 2 exp(-c_* eps^2 T/(4 D K)) ), and T/K >= min(sqrt T/6, n/4). Here
c_* eps^2 sqrt T/(24 D) = c_* C_1 log n/24 = 7 log n; c_* eps^2 n/(16 D) >= 7 log n because eps >= a_0; and 2K >= 6 sqrt T >= 7 log n.
So P(tau_eps > T) <= 3 n^-6. By Lemma 4, applied from time T on,

    E tau_eps <= T + 3 n^-6 (Dn^2/2)(1 + log(Dn^2/eps^2)) <= C(D) eps^-4 log^2 n,

because eps >= a_0 >= n^(-1/2) makes the second term at most C(D).

*Case B: eps < a_0 <= 1.* Let x = a_0/eps > 1 and t_1 = T(a_0) = (C_1 c_*/112)^2 n^2 = (9/4) n^2. By Case A the event
A = {osc f_{t_1} <= a_0} has P(A^c) <= 3 n^-6. Given A, let h = f - f_{t_1}(o') for a fixed vertex o', so |h| <= a_0 at time t_1 and |h|^2 <= D n a_0^2.
The drift of |h|^2 is -2<h,Lh> + |Lh|^2, and that of U is -|Lh|^2, so the drift of |h|^2 + U is -2U. As |h|^2 + U <= 3|h|^2 and U is
nonincreasing, E[U_{t_1+n^2} | A] <= 3 D n a_0^2/(2n^2) = 3 D a_0^2/(2n). As in (2), for s >= 0

    P(tau_eps > t_1 + n^2 + s | A) <= (3D x^2/2) e^(-gam s),

so E[tau_eps | A] <= (13/4) n^2 + (Dn^2/2)(1 + log(3Dx^2/2 + 1)) <= C(D) n^2 (1 + log x). On A^c, Lemma 4 from time t_1 on adds at most
3n^-6 ( t_1 + (Dn^2/2)(1 + log(Dn^2/a_0^2) + 2 log x) ) <= C(D)(1 + log x). So E tau_eps <= C(D) n^2 (1 + log x). On the other hand
eps^-4 log^2 n = x^4 a_0^-4 log^2 n = x^4 n^2 (c_*/(112 D))^2, and 1 + log x <= x^4. So E tau_eps <= C(D) eps^-4 log^2 n.

*Case C: a_0 > 1.* Then n/log n < 112 D/c_*, so n <= n_1(D), and Lemma 4 gives E tau_eps <= C(D)(1 + log(1/eps)) <= C'(D) eps^-4 log^2 n, as n >= 2. QED

## Proof of Theorem 3

*One-point lower bound.* Cycle, D = 2, eps <= 1/16, 36 <= t <= n/2. Let R = ceil(4 sqrt t) and B = vertices at distance <= R from o.
Let P' be the law in which f_0(v), v in B, are independent with P'(f_0(v)=1) = 1/2 + 2 eps, all else unchanged. Under P',

    f_t(o) = 1/2 + 2 eps m_t(B) + sum_v m_t(v) g_0(v),   g_0 independent, centred, |g_0| <= 1,

with m_t the backward weights. E m_t(B^c) is the probability that the walk of rate 1 is at distance > R at time t, at most t/R^2 <= 1/16. So
P'(m_t(B) < 3/4) <= 1/4. By the last remark in the proof of Theorem 1 (with eps/2 there, and K <= 3 sqrt t + 2t/n <= 4 sqrt t, since
t <= n/2 gives 2t/n <= 1), P'(|sum m_t g_0| >= eps/2) <= 1/4 once eps^2 sqrt t >= A, A absolute. So
P'(f_t(o) >= 1/2 + eps) >= 1/2. The relative entropy of P' with respect to P is at most |B| * 4 (2 eps)^2 <= 16 eps^2 (2R+1) <= 176 eps^2 sqrt t.
By the standard inequality P(F) >= P'(F) exp(-(Ent + 1/e)/P'(F)),

    P(f_t(o) >= 1/2 + eps) >= (1/2) e^(-1) exp(-352 eps^2 sqrt t)   if eps^2 sqrt t >= A.                  (3)

By the symmetry 0 <-> 1 the same holds for f_t(o) <= 1/2 - eps.

*Many vertices.* Let n^(-1/9) <= eps <= 1/16 and sqrt t = eps^-2 log n/1408, so the exponential in (3) is n^(-1/4). For n large, eps^2 sqrt t >= A and
log n <= t <= n^(4/9) log^2 n <= n/2. Let r = ceil(10 t). Let fhat(o) be the value at o if only vertices at distance < r
from o ring. fhat(o) depends only on clocks and initial values within distance r. fhat(o) differs from f_t(o) only if the backward influence from o
reaches distance r. In each of the two directions its front advances at rate at most 1, so this has probability at most
2 P(Poisson(t) >= 10t) <= 2 e^(-14t) <= 2 n^-14. Choose N = floor(n/(2r+2)) >= n^(1/2) vertices (n large) at mutual distance > 2r. Their
fhat are independent, each is >= 1/2+eps, and each is <= 1/2-eps, with probability >= n^(-1/4)/6 - 2 n^-14 >= n^(-1/4)/7.
Using half of the vertices for each sign, with probability at least 1 - 2(1 - n^(-1/4)/7)^((N-1)/2) - 2 n^-13 >= 1/2 (n large) both occur
and fhat = f_t at all of them, so osc f_t >= 2 eps > eps and tau_eps > t. So E tau_eps >= t/2. QED

(3) also holds on Z (n -> infinity), so the exponent eps^2 sqrt t of Theorem 1 is optimal there up to the constant, for
t >= 36, eps <= 1/16 and eps^2 sqrt t >= A.
