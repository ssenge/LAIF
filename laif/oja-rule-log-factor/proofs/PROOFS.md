# The factor log(1/eps) in the biological Oja rule: needed for a constant step, removable with decreasing steps

The lower bound (Theorem 1) is for a constant step eta <= 2/5, l1 <= 1/2 and a start at constant distance; a lower bound for a random start is not proved.

Setting (Problem 1.2, Definition 1.3 of [1], COLT 2020, arXiv:1911.02363; "the paper" below is [1]). D is a distribution on the unit sphere of R^n, x_t are i.i.d. from D, A = E[xx^T] has
eigenvalues l1 > l2 >= ... >= ln >= 0, v1 is the top eigenvector, gap = l1 - l2 > 0, |w_0| = 1, and

    w_t = w_{t-1} + eta_t y_t (x_t - y_t w_{t-1}),   y_t = <x_t, w_{t-1}>.

Error: err(w) = 1 - <w,v1>^2/|w|^2. Logarithms are natural. Rotate so that A = diag(l1,...,ln), v1 = e_1, and write
w = (a, b) with b in R^(n-1), u = |w|^2 = a^2 + |b|^2, e = |b|^2, so err = e/u. Let x_perp be x without its first coordinate, and
q(w) = w^T A w.

## 1. Statements

**Theorem 1 (lower bound, constant step).** Let 0 < l2 < l1 <= 1/2. There are an n, a distribution D on the unit sphere of R^n with top
eigenvalues l1, l2, and a start with <w_0,v1>^2 = 3/4 (all explicit, independent of eta, eps, T) such that for all 0 < eps <= 10^-12,
every constant step 0 < eta <= 2/5 and every integer 0 <= T <= l1 ln(1/eps) / (512 eps gap^2):

    Pr[ err(w_T) > eps ] >= 1/8.

More precisely:
(i) if eta > 128 eps gap / l1, then Pr[err(w_T) > eps] >= 1/8 for **every** T >= 0;
(ii) if eta <= 128 eps gap / l1, then Pr[err(w_T) > eps] >= 3/4 for every T <= ln(1/eps)/(4 eta gap).

**Theorem 2 (upper bounds).** Let D be any distribution on the unit sphere with gap > 0, <w_0,v1>^2 >= 1/2, 0 < delta <= 1/2, 0 < eps < 1/16.
(a) *Constant step.* With eta = gap eps / (80 l1 ln(1.3/delta)) and T = ceil( 320 l1 ln(2/eps) ln(1.3/delta) / (eps gap^2) ),
Pr[err(w_T) <= eps] >= 1 - delta.
(b) *Decreasing steps.* There is a deterministic piecewise constant sequence (eta_t), fixed in advance from l1, gap, eps, delta (Section 4), and a T with

    T <= 2300 l1 (ln(1/delta) + 2) / (eps gap^2),   Pr[err(w_T) <= eps] >= 1 - delta.

For a start with <w_0,v1>^2 >= alpha, 0 < alpha < 1/2, and eps < alpha^2/4, (a) holds with eta = alpha gap eps/(40 l1 ln(1.3/delta)) and
T = ceil(80 l1 ln(2/eps) ln(1.3/delta)/(eps alpha^2 gap^2)), and in (b) T grows by O( l1 ln(1/alpha) (ln(1/delta) + ln(1/eps)) / (alpha^4 gap^2) ),
which has no factor 1/eps.

**Corollary 3 (when the logarithm is needed).** For 0 < eps <= 10^-12, l1 <= 1/2, constant failure probability at most 1/9, start <w_0,v1>^2 >= 1/2, and n not fixed in advance (n depends on l1, l2), the smallest T that a constant step eta <= 2/5 can guarantee over all D with given l1, gap is Theta( l1 log(1/eps) / (eps gap^2) ).
With steps that may change over time (fixed in advance) O( l1 log(1/delta) / (eps gap^2) ) is enough. This equals the lower bound
Omega( l1 log(1/delta) / (eps gap^2) ) for any algorithm that the paper quotes in Table 1, up to a constant.

**Corollary 4 (random start; uses the paper's Theorem 1.7).** Let w_0 be uniform on the sphere and 0 < eps < 1/16. Run the paper's constant step for target error
1/3 and failure probability delta/2 up to its time T_0 (with interval length T = 1 there), T_0 = O( (l1/(delta^2 gap^2)) log^3(n, 1/gap, 1/delta) ), then the schedule of Theorem 2(b)
with delta/2. The total time O( T_0 + l1 log(1/delta)/(eps gap^2) ) gives error at most eps with probability at least 1 - delta. The logarithms in T_0 multiply 1/delta^2 and not 1/eps; the 1/eps term carries only log(1/delta).

## 2. Two facts for the full rule

**Lemma 1 (norm).** If 1 <= |w_0|^2 <= 1.2 and all eta_t <= eta <= 2/5, then 1 <= |w_t|^2 <= max(|w_0|^2, 1 + eta/2) for all t, surely.

*Proof.* One step with eta (the current one), u = 1 + d, 0 <= d <= 0.2. As |x| = 1, |x - yw|^2 = 1 - 2y^2 + y^2 u and <w, x - yw> = y(1-u), so
u' = u + eta y^2 [ -2d + eta(1 - y^2(2-u)) ], and y^2 <= u.
Lower side: u' - 1 >= d - 2 eta u d = d(1 - 2 eta u) >= 0 because 2 eta u <= 0.96.
Upper side: the bracket is at most eta - 2d. If d >= eta/2, then u' <= u. If d < eta/2, then
u' - 1 <= d + eta(1+d)(eta-2d), and eta/2 minus the right side is (eta/2 - d)(1 - 2 eta (1+d)) >= 0. A smaller current step only
lowers the level eta/2. QED

By Lemma 1, u <= 1.2 always, and |x - yw|^2 = 1 - y^2(2-u) <= 1. Also E[y^2 | w] = q(w) <= l1 u.

**Lemma 2 (moments).** For a fixed w with 1 <= u <= 1.2, a fresh x and w' = (a', b'):
(1) E[b'_i] = b_i (1 + eta(lambda_i - q)) for each coordinate i of b, and E|<b' - E b', z>|^2 <= eta^2 l1 u for each unit z.
(2) With g = y <b, x_perp - y b>: e' = e + 2 eta g + eta^2 y^2 |x_perp - y b|^2, |g| <= |y| |b|, E g <= - gap a^2 e.
(3) Hence E e' <= e + eta^2 l1 u.

*Proof.* (1) E[y x] = Aw and E y^2 = q. The variance is at most eta^2 E[y^2 |x - yw|^2] <= eta^2 q.
(2) The formula is an expansion, and |x_perp - yb| <= |x - yw| <= 1. Put B = b^T A b <= l2 e. Then
E g = B - q e = B(1-e) - l1 a^2 e. If e <= 1, then 1 - e <= a^2 (as u >= 1), so E g <= l2 e a^2 - l1 a^2 e. If e > 1, the first term is <= 0.
(3) follows. QED

## 3. Proof of Theorem 1

**The family.** m = floor(l1/l2) >= 1, so l1/2 < m l2 <= l1. Put p = l1 + m l2 <= 2 l1 <= 1, c^2 = l1/p, s^2 = m l2/p. Then
1/3 < s^2 <= 1/2, c^2 + s^2 = 1, c^2 s^2 >= 2/9. With probability p ("active step") x = c e_1 + sigma s e_{1+j}, with j uniform in {1..m} and
sigma = +-1 uniform, independent. With probability 1 - p, x = e_{1+m+i} with i uniform in {1..k}, k = ceil((1-p)/l2) (no such coordinates if p = 1).
Then |x| = 1 and A is diagonal with entries p c^2 = l1, p s^2/m = l2 (m times) and (1-p)/k <= l2. Start: w_0 = (sqrt 3/2, 1/2, 0, ..., 0).
Coordinates beyond 1+m start at 0; an inactive step has y = 0 and changes nothing, an active one keeps them 0. So w_t lives in
R^(1+m), b in R^m, and all nontrivial coordinates of b have eigenvalue l2.

Notation: xi = 1_active c s sigma e_j (vector in R^m). It has mean 0 and E|xi|^2 = p c^2 s^2 = l1 s^2 >= l1/3.
With h(w) = 1 - eta(q - l2), Lemma 2 gives E b' = h b. Since q - l2 = gap a^2 + l2(u-1) and also q <= l1(1 + eta/2),

    1 - eta gap - eta^2 l1/2 <= h <= 1.                                                                   (3.1)

Hence, with Pi_t = product of h(w_{r-1}) over the steps r taken since a starting time, beta_t = b_t/Pi_t is a vector **martingale** (each factor is predictable). This holds
for the full nonlinear rule, with no linearization.

"err > eps" means |b|^2 > eps u; here u <= 1 + eta/2 <= 1.2.

### Large steps: eta c s >= 1.2 sqrt(eps)

**Lemma 5.** Let w = (a,b) have 1 <= u <= 1.2, eta <= 2/5, fix j, and let b'_+, b'_- be the results of the active steps with sigma = +1, -1.
If |b'_+| <= M and |b'_-| <= M with M <= 1/10, then eta c s <= M / ( sqrt(1-4M^2) (1-8M^2) ).

*Proof.* y_+- = ca +- s b_j. Let Q = c^2 a^2 + s^2 b_j^2 = (y_+^2 + y_-^2)/2 <= max(c^2,s^2) u <= 1.2. The average (b'_+ + b'_-)/2 has coordinates b_i(1 - eta Q) for i != j
and b_j(1 - eta Q + eta s^2) for i = j. All factors are at least 0.52, so |b| <= M/0.52 < 2M and a^2 >= 1 - 4M^2.
The j-th coordinate of (b'_+ - b'_-)/2 is eta c s a (1 - 2 b_j^2), and its size is at most M. QED

Take M = 1.1 sqrt(eps). The bound in Lemma 5 is then below 1.2 sqrt(eps), so for every w and j at least one sign gives |b'| > 1.1 sqrt(eps) >= sqrt(eps u).
Condition on which of the steps 1..T are active. If there is one, consider the last. Given the state before it and j, sigma is a fair coin, so
err > eps after it with probability >= 1/2, and later steps change nothing. If there is none, err(w_T) = 1/4 > eps. So the probability is >= 1/2 for every T.

### Middle steps: eta c s < 1.2 sqrt(eps) and eta > 128 eps gap/l1

Then eta^2 <= 1.44 eps * 9/2 <= 6.5 eps. Let L = ceil(128 eps/(eta^2 l1)). So

    128 eps <= eta^2 l1 L <= 131.3 eps,   eta gap L <= 1 + eta gap <= 1 + eta,   eta^2 l1 L/2 <= 66 eps.          (3.2)

Consider the last N = min(L,T) steps, and let b* be the value of b at time T - N. We bound Pr[err(w_T) > eps] conditionally on the state at time T - N.

**Case 1: |b*| >= 12 sqrt(eps)** (this includes T < L, where b* = b_0). Run the martingale beta from time T - N and project on z = b*/|b*|. Its mean is |b*|. By (3.1), (3.2), 1/Pi_t <= exp(theta t),
where theta N <= 1.0001 for the per-step exponent theta. By Lemma 2(1) its variance is at most
eta^2 l1 u sum_{t<=N} e^{2 theta t} <= 1.0002 * 131.3 eps * (e^{2.0002}-1)/2.0002 <= 420 eps.
(The sum is at most N e^{2 theta}(e^{2 theta N}-1)/(2 theta N); e^{2 theta} is absorbed in the constant.)
If <beta_T, z> > 2.72 sqrt(eps), then |b_T| >= Pi_T * 2.72 sqrt(eps) > sqrt(eps u). By Cantelli's one-sided inequality the probability is at least
9.28^2/(420 + 9.28^2) >= 0.169.

**Case 2: |b*| < 12 sqrt(eps)**, so N = L. The rule is odd (w -> -w), so let a* > 0. Put H = 1 - eta gap and write each step as

    b' = H b + eta xi + rho,   rho = eta( y x_perp - xi - y^2 b ) + eta gap b.

Then b_T = H^L b* + S + R with S = sum_{i=0}^{L-1} H^i eta xi_(i) (xi_(i) i.i.d. copies of xi, independent of b*), R = sum of H^(..) rho.

*The sum S spreads.* Claim: sup_z Pr[|S + z| <= r] <= 0.863 for r = 1.0401 sqrt(eps).
Let S' be an independent copy and D = S - S'. Then Pr[|S+z| <= r]^2 = Pr[|S+z| <= r, |S'+z| <= r] <= Pr[|D| <= 2r].
D is a sum of 2L independent symmetric vectors V_k, each with |V_k|^2 <= eta^2 c^2 s^2 <= 1.44 eps. With z0 = eta gap L <= 1 + eta,

    E|D|^2 = 2 eta^2 l1 s^2 sum_i H^{2i} >= (2/3) eta^2 l1 L (1-e^{-2 z0})/(2 z0) >= 36.8 eps

(using H^L <= e^{-z0}, 1 - H^2 <= 2 eta gap, and that (1-e^{-2z})/(2z) decreases). Expanding with independence and symmetry,
E|D|^4 = sum E|V_k|^4 + sum_{k != l} ( E|V_k|^2 E|V_l|^2 + 2 E<V_k,V_l>^2 ) <= 1.44 eps E|D|^2 + 3 (E|D|^2)^2 <= 3.04 (E|D|^2)^2.
Paley-Zygmund with 4r^2 <= 4.328 eps gives Pr[|D| > 2r] >= (1 - 4.328/36.8)^2/3.04 >= 0.256, so the supremum is at most sqrt(0.744) <= 0.863.

*The remainder R is small.* By Lemma 2(3), E|b_t|^2 <= 144 eps + 1.0001 * 131.3 eps <= 276 eps in the window. Let tau be the first time in the window with |b| >= 1/2.
|b_t|^2 + 1.0001 eta^2 l1 (T - t) is a nonnegative supermartingale, so Pr[tau <= T] <= 4*276 eps. Before tau, a^2 >= 3/4 and a step changes w
by at most 1.1 eta, so a stays positive and |a - 1| <= |a^2 - 1| <= eta/2 + |b|^2. On an active step
|y x_perp - xi - y^2 b| <= s|y - c| + y^2|b| with |y - c| <= |a-1| + s|b|, which is at most eta/2 + 2.3|b|. On an inactive step this vector is 0. As p <= 2 l1, the martingale part of rho has conditional second moment
at most eta^2 l1 (eta^2 + 25|b|^2). Its drift is E rho = eta (l1 - q) b, with
l1 - q = gap |b|^2 - l1(u-1), so |E rho| <= eta gap |b|^3 + eta^2 l1 |b|/2.
Sum up to tau (all weights H^i <= 1), use |b|^3 <= |b|^2/2 there, and eps <= 10^-12:
- martingale part: second moment <= 131.3 eps (6.5 eps + 25*276 eps) <= 9.1*10^5 eps^2; Chebyshev at 0.02 sqrt(eps): probability <= 0.0023;
- drift: expectation <= (1+eta) 138 eps + 66 eps sqrt(276 eps); Markov at 0.02 sqrt(eps): probability <= 0.0070.

So |R| <= 0.04 sqrt(eps) except with probability 0.0094 (this includes tau <= T).

*Conclusion.* err(w_T) <= eps forces |b_T| <= sqrt(eps(1+eta/2)) <= 1.0001 sqrt(eps), hence |S + H^L b*| <= 1.0401 sqrt(eps) or |R| > 0.04 sqrt(eps).
Before rounding, the numbers above give Pr[err(w_T) > eps] >= 0.128 >= 1/8 (evaluated without intermediate rounding in sim/check.py).

This and the large steps prove part (i).

### Small steps: eta <= 128 eps gap/l1

(If also eta c s >= 1.2 sqrt(eps), nothing changes; the argument below does not use the size of eta c s.)
Let T <= ln(1/eps)/(4 eta gap). By (3.1) and eta l1 <= 128 eps gap, h >= 1 - eta gap(1 + 64 eps), so h >= e^{-theta} with
theta <= eta gap (1+64 eps)/(1-130 eps), and we may take theta >= eta gap. Hence 1/Pi_T <= e^{theta T} <= eps^{-0.2501}. Let beta_t be the first coordinate of b_t/Pi_t, a martingale started at 1/2, with variance at most
1.01 eta^2 l1 e^{2 theta T}/(1-e^{-2 theta}) <= 1.01 (eta l1/gap) e^{2 theta T} <= 130 eps^{0.4998} <= 1.4*10^-4.
By Chebyshev beta_T >= 1/4 with probability >= 1 - 16*1.4*10^-4 >= 3/4. Then |b_T| >= eps^{0.2501}/4 > 1.1 sqrt(eps), so err(w_T) > eps. This is (ii).

**Combination.** If eta <= 128 eps gap/l1, then ln(1/eps)/(4 eta gap) >= l1 ln(1/eps)/(512 eps gap^2). Otherwise use (i). QED

## 4. Proof of Theorem 2

**Lemma 3 (one epoch, any D).** Let 0 < alpha <= 1/2, 0 < delta' <= 1/2, 0 < E <= alpha^2/4. Suppose 1 <= u_0 <= 1.2 and e_0 <= ebar, where E/2 <= ebar <= 1 - alpha. Put

    G = alpha gap,  kappa = G/(20 l1),  eta = kappa E/(2 ln(1.3/delta')),  t* = ceil( (2/(eta G)) ln(2 ebar/E) ).

After t* steps with constant step eta, e <= E with probability at least 1 - delta'.

*Proof.* eta <= alpha^3/140, so Lemma 1 gives 1 <= u <= 1.2. Let theta' in (0, kappa/eta], and let w have e <= 1 - alpha/2, so a^2 = u - e >= alpha/2.
X = theta'(e'-e) = theta'(2 eta g + eta^2 y^2 |x_perp - yb|^2) satisfies |X| <= kappa(2.4 + 0.48) < 1, so E e^X <= 1 + E X + E X^2. By Lemma 2,
E X <= -theta' eta G e + 1.2 theta' eta^2 l1, and
E X^2 <= 2 theta'^2 (4 eta^2 e l1 u + eta^4 l1 u^2) <= 0.48 theta' eta G e + 2.88 kappa eta * theta' eta^2 l1. As 2.88 kappa eta <= 0.05,

    E exp(theta' e') <= exp( theta' (1 - eta G/2) e + 1.25 theta' eta^2 l1 ).                              (4.1)

Let theta = kappa/eta and let tau be the first time with e > 1 - alpha/2.
*End value.* Apply (4.1) backwards from t* with exponents theta, theta(1-eta G/2), ... (all at most theta), keeping the indicator of tau > t:
E[ exp(theta e_{t*}); tau > t* ] <= exp( theta (1-eta G/2)^{t*} ebar + 1.25 theta eta^2 l1 * 2/(eta G) ) <= exp( theta E/2 + 0.125 ), because
theta eta l1/G = 1/20. By Markov, Pr[e_{t*} > E, tau > t*] <= exp(0.125 - theta E/2) = e^{0.125} delta'/1.3 <= 0.872 delta', since theta E/2 = ln(1.3/delta').
*No exit.* By (4.1), exp(theta e_t - 1.25 theta eta^2 l1 t) is a supermartingale up to tau, so
Pr[tau <= t*] <= exp( -theta( alpha/2 - 1.25 eta^2 l1 t* ) ). Here ebar <= 1 gives
1.25 eta^2 l1 t* <= 2.5 (eta l1/G) ln(2/E) + 1.25 eta^2, with eta l1/G = E/(40 ln(1.3/delta')) and ln(1.3/delta') >= ln 2.6.
E ln(2/E) increases for E < 2/e, so with E <= alpha^2/4 the total is at most 0.05 alpha. So the exponent is at least
0.45 alpha theta = 0.9 (alpha/E) ln(1.3/delta') >= 3.6 ln(1.3/delta'), and Pr[tau <= t*] <= (delta'/1.3)^{3.6} <= 0.07 delta'. The sum is below delta'. QED

*Theorem 2(a).* e_0 <= 1 - alpha and u_0 = 1. Use Lemma 3 with ebar = 1 - alpha, E = eps, delta' = delta; err = e/u <= e. Here 2/(eta G) = 80 l1 ln(1.3/delta)/(eps alpha^2 gap^2).
(The slightly larger T of the statement is Lemma 3 with ebar replaced by 1 in t*, which the proof allows.)

*Theorem 2(b).* Let E_0 = alpha^2/4, K = ceil(log2(E_0/eps)) >= 1, E_k = 2^{-k} E_0 (so eps/2 < E_K <= eps), delta_k = delta 2^{-(K-k)-1}, whose sum is below delta.
Epoch 0: Lemma 3 with alpha, ebar = 1 - alpha, E = E_0. Epoch k = 1..K: Lemma 3 with **alpha = 1/2**, ebar = 2 E_k <= 1/8, E = E_k, that is

    eta_k = gap E_k/(80 l1 ln(1.3/delta_k)),   t_k = ceil( 320 ln(4) l1 ln(1.3/delta_k)/(E_k gap^2) ).

The norm condition is inherited by Lemma 1. A union bound gives e <= E_K <= eps at the end with probability >= 1 - delta. The time, with i = K - k:

    sum_{k>=1} t_k <= K + (320 ln 4) (2 l1/(eps gap^2)) sum_{i>=0} 2^{-i} ( ln(1.3/delta) + (i+1) ln 2 ).

The sum is 2 ln(1.3/delta) + 4 ln 2. For alpha = 1/2, epoch 0 has E_0 = 1/16 and ln(2 ebar/E_0) = ln 16 = 2 ln 4, so it costs at most twice the term i = K. This adds at most
0.5 ln(1.3/delta) + ln 2 to the sum. The total is at most 2300 l1 (ln(1/delta)+2)/(eps gap^2), with room for the K + 1 roundings. For general alpha, epoch 0 costs
t_0 <= 1 + 320 ln(8/alpha^2) l1 ( ln(1.3/delta) + (K+1) ln 2 )/(alpha^4 gap^2). QED

*Corollary 4.* At time T_0 the paper gives err <= 1/3, and Lemma 1 (its step is below 0.1) gives 1 <= u <= 1.05. So e <= 0.35 <= 1/2, and Theorem 2(b) applies from there
(its proof uses only 1 <= u_0 <= 1.2 and e_0 <= 1/2).

**Remark (few step sizes).** With two step sizes, Lemma 3 with targets eps ln(1/eps) and then eps gives
T = O( l1 log(1/delta) loglog(1/eps)/(eps gap^2) ): one change of the step already turns log into loglog.

## 5. Comparison with the paper, line by line

| | Paper, Theorem 4.1 (Phase 2) / 1.7 (local) | Here |
|---|---|---|
| Model | D on the unit sphere, full rule, abs(w_0) = 1 | the same |
| Start | <w_0,v1>^2 = Omega(1) | Thm 1: 3/4. Thm 2: >= 1/2, or any alpha with explicit dependence |
| Success | fixed time, probability 1 - delta (1.7: also for all t in an interval) | fixed time T only |
| Constant step, upper | l1 log(1/eps) log(loglog(1/eps)/delta)/(eps gap^2) | l1 log(1/eps) log(1/delta)/(eps gap^2): the iterated logarithm is gone |
| Constant step, lower | "we suspect the log(1/eps) term ... might be necessary" | l1 log(1/eps)/(eps gap^2), l1 <= 1/2, eta <= 2/5, constant delta |
| Changing steps | Theorem 1.8 / 4.2 (eta ~ 1/log t): stays near v1 when started there, no rate from constant distance | l1 log(1/delta)/(eps gap^2) |
| Range of steps | lemmas for eta < 0.1 | eta <= 2/5 |
| Norm | Lemma 5.1: 1 - 10 eta <= u <= 1 + 10 eta | 1 <= u <= 1 + eta/2 |

What follows from known results: the constant-step bound with log(1/eps), up to the iterated logarithm, is the paper's own theorem. Restarting that theorem with halved targets does **not** remove the
logarithm, because its time contains log(1/eps_k) whatever the start is. The mechanism (a constant step needs log(1/eps), steps of order 1/t do not) is standard in stochastic approximation, and rates of order 1/T with
decreasing steps are known for the normalized rule (cited in the paper). What is specific here is the proof for the full unnormalized rule, in probability, with every constant step up to 2/5, the dependence l1/gap^2 and the factor log(1/delta).

## 6. Not proved

1. Steps eta > 2/5 in Theorem 1. Lemma 1 is proved only for eta <= 2/5; for large steps the weights can blow up.
2. l1 > 1/2 in Theorem 1. On the unit sphere E[x_1^2 |x_perp|^2] <= 1 - l1, so the noise vanishes as l1 -> 1, and a bound with l1(1-l1) in place of l1 is the natural guess. For n = 2, l1 > 1/2 always, so Theorem 1 needs n >= 3.
3. The joint factor log(1/eps) log(1/delta) in the lower bound for a constant step. Theorem 1 has constant failure probability 1/8.
4. A lower bound with log(1/eps) for a random start, and the dependence on delta, n of the global phase. Corollary 4 relies on the paper's Theorem 1.7.
5. "For all t in [T_0, T_0+T]" for the decreasing schedule. The schedule depends on eps and delta; a schedule independent of eps is not treated.
6. The constants (128, 512, 2300, eps <= 10^-12) are not optimized. The simulations in sim/check.py show the scaling at eps from 10^-2 to 10^-3.
