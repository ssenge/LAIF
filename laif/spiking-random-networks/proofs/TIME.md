# Number of time steps: proofs

Model and references as in the [README](../README.md).

## Model and conventions
The neuron of [1] with beta = 1. x_t, y_t in {-1,1}^n, w ~ N(0, I_n/n), theta > 0, u_0 = 0, sign(0) = +1 (null event except where stated).
A_t = x_1+...+x_t, B_t likewise for y, S_t = w.A_t, S'_t = w.B_t, D_t = S'_t - S_t. N_t = number of spikes up to t, N_0 = 0. Unrolling (1),

(1) N_t = N_{t-1} + 1{S_t >= theta (N_{t-1}+1)},  s_t = 1 iff N_t = N_{t-1}+1.

nu_t = d_H(x_t,y_t)/n, nu = max nu_t, **V = sum_{t<=T} sqrt(nu_t) <= T sqrt(nu)**. "Trains differ" means s_t(x) != s_t(y) for some t <= T. phi, Phi: standard normal. All constants are explicit and not optimized.

## Results

**Theorem 1 (static inputs, x_t = x, y_t = y, nu <= 1/2).** For all T, theta, n:
- P[N_T differ] <= min(1, 1.26/theta) T sqrt(nu);
- P[s_T differ] <= min(2, 2.52/theta) T sqrt(nu);
- P[trains differ] <= min(1, 1.26/theta) (T(T+1)/2) sqrt(nu).

Lower bounds, for every pair x, y at distance nu n:
- P[N_T differ] >= 0.09 min(1,1/theta) T sqrt(nu), if theta <= T and nu <= theta^2/(24 T^2);
- P[s_T differ] >= 0.03 min(1,1/theta) T sqrt(nu), if T >= 2, theta <= T and nu <= min(theta,1)^2/(900 T^2);
- P[trains differ] >= 0.048 T^2 sqrt(nu), if theta <= 1 and nu <= theta^2/(24 T^4).

So the order is T sqrt(nu) for the spike at time T and for the count, and T^2 sqrt(nu) for the whole train.

**Theorem 2 (time-varying inputs, upper bounds).** For all T, n, theta and all sequences, with d = min(n+1, 2T):
- (i) P[N_T differ] <= 12 (sqrt(d) + 1 + ln T) V/theta, and P[s_T differ] <= 12 (sqrt(d) + 2 + ln T) V/theta;
- (ii) P[trains differ] <= 1.4 (T+1) T sqrt(nu)/theta (no log n);
- (iii) random threshold: if ln(theta) is uniform on [ln theta_0, ln theta_0 + 1], independent of w, then P[N_T differ] <= (4.4 + 2.8 ln T) V/theta_0 and P[s_T differ] <= (7.2 + 2.8 ln T) V/theta_0;
- (iv) random initial phase: if u_0 is uniform on [0,theta), the same for both inputs and independent of w, then P[N_T differ] <= 3.2 V/theta and P[s_T differ] <= 6.4 V/theta.

Since d <= 2T, (i) is O(T^{3/2} sqrt(nu)/theta).

**Theorem 3 (time-varying inputs, lower bound for small theta).** Let 0 < theta <= 1, T >= 2 even, nu n a positive integer, nu <= 1/8, T sqrt(nu) <= theta, n >= max(8, 4/theta^2). There are sequences with d_H(x_t,y_t) <= nu n for all t and
P[s_T differ] >= 0.0021 T sqrt(nu)/theta.
The same pair has N_T different with at least this probability. For odd T >= 3 a pair exists with P[N_T differ] >= 0.0021 (T-1) sqrt(nu)/theta.

**Theorem 4 (two steps).** Let p = nu n >= 1 be an integer. For x = (z,-z), y = (z,-z') with z' = z flipped in p places: P[s_2 differ] >= 1 - Phi(theta/sqrt(nu)). It is at least 0.158 for all theta <= sqrt(nu).

**Summary for time-varying inputs.** For s_T and N_T at fixed theta the exponent of T lies in [1, 3/2]. It is 1 up to a factor log T after averaging theta over one factor e, and 1 with no log for a random initial phase. For the event "trains differ", T^2 is the exact order for fixed theta <= 1 and small nu. For theta <= 1 the growth 1/theta is real for time-varying inputs (Theorem 3) and absent for static ones (Theorem 1).

Since nu >= 1/n, the ranges of nu in the lower bounds are nonempty only for wide inputs: n >= 24 T^2/theta^2 (N_T), n >= 900 T^2/min(theta,1)^2 (s_T) and n >= 24 T^4/theta^2 (train) in Theorem 1, and n >= T^2/theta^2 in Theorem 3.

## Proofs

### Facts on the count recursion
Let S be any real path and N(S) be defined by (1). The map N -> N + 1{S_t >= theta(N+1)} on integers is nondecreasing and 1-Lipschitz, and nondecreasing in S_t. Hence:

**F1.** N_t(S) is nondecreasing in S. Two copies of the recursion driven by the same path and started from k and k-1 at some time always differ by 0 or 1; once equal they stay equal.

**F2 (shift).** N_t(S+theta) <= N_t(S)+1. *Proof.* N(S+theta)-1 follows the recursion driven by S from initial value -1 <= 0; use monotonicity.

**F3 (scaling).** For lambda >= 1: N_t(S) <= N_t(lambda S) <= lambda (N_t(S)+1). *Proof.* Write N, N'. A spike needs S_t >= theta > 0. For the left side, if N'_{t-1} >= N_{t-1}: only the case of equality with a spike of N matters, and then lambda S_t >= S_t >= theta(N'_{t-1}+1), so N' spikes too. Right side by induction (t=0 clear). If N' does not spike, N'_t = N'_{t-1} <= lambda(N_{t-1}+1) <= lambda(N_t+1). If N' spikes and N spikes, N'_t <= lambda(N_{t-1}+1)+1 <= lambda(N_t+1). If N' spikes and N does not, S_t < theta(N_{t-1}+1) = theta(N_t+1) and theta N'_t <= lambda S_t, so N'_t < lambda(N_t+1). QED

### Straddling probabilities
**F4.** X, Y standard Gaussian with correlation 1-2nu, nu <= 1/2, c real; "straddle c" means that c separates X and Y. Then
(2/pi) sqrt(nu) e^{-c^2} <= P[straddle c] <= sqrt(nu) e^{-c^2/2}.
*Proof.* Since d/ds P_s(X>c,Y>c) = e^{-c^2/(1+s)}/(2 pi sqrt(1-s^2)), the probability is (1/pi) int_{1-2nu}^1 e^{-c^2/(1+s)} (1-s^2)^{-1/2} ds. The exponent lies in [-c^2,-c^2/2], and arccos(1-2nu) = 2 arcsin sqrt(nu) lies in [2 sqrt(nu), pi sqrt(nu)]. QED

**F5.** Let f be a function on R and c_1,...,c_M in (0,1] such that f is constant on (c_i-g,c_i) and on (c_i,c_i+g) with different values. If nu <= g^2/24, then P[f(X) != f(Y)] >= 0.18 M sqrt(nu).
*Proof.* If X,Y straddle c_i and |X-Y| < g, then f(X) != f(Y). These events are disjoint a.s. for different i, since a second c_j between X and Y would be a jump inside (c_i-g,c_i+g). With U=(X+Y)/2 of variance 1-nu >= 1/2 and Delta = X-Y ~ N(0,4nu) independent, straddling forces |U-c_i| <= |Delta|/2, so P[straddle c_i, |Delta|>=g] <= pi^{-1/2} E[|Delta|; |Delta|>=g] = pi^{-1/2} 4 sqrt(nu) phi(g/(2 sqrt nu)) <= 0.91 sqrt(nu) e^{-3} < 0.046 sqrt(nu). By F4 each i contributes at least (0.234-0.046) sqrt(nu). QED

### Theorem 1
Here S_t = tX with X = w.x, and S'_t = tY. By induction N_t = min(t, floor(tX/theta)) for X >= 0, and 0 for X < 0: if 0 <= X < theta, floor(tX/theta) grows by 0 or 1 per step; if X >= theta, every step spikes.

*Upper bounds.* N_T changes only at X = theta m/T, 1<=m<=T. s_T changes only at these points and at theta m/(T-1), 1<=m<=T-1. The train changes only at theta m/t, 1<=m<=t<=T. Apply F4 and a union bound with sum_{m>=1} e^{-(theta m/t)^2/2} <= min over (number of points, t sqrt(pi/2)/theta) and sqrt(pi/2) < 1.26.

*Lower bound, N_T.* F5 with c = theta m/T, m <= M = min(T, floor(T/theta)), g = theta/T. As theta <= T, M >= T min(1, 1/(2 theta)) >= (T/2) min(1,1/theta).

*Lower bound, s_T.* For X in [0,theta), s_T = 1 iff X is in [theta m/T, theta m/(T-1)) for some 1<=m<=T-1. Let m_1 = min(floor(T/2), floor(T/theta)) >= 1 and take c = theta m/T for m_1/2 <= m <= m_1; there are at least m_1/2 such m, and c <= 1. The distance to the next change on the right is theta m/(T(T-1)); on the left it is theta(T-m)/(T(T-1)) >= theta/(2T) (for m=1 there is no change at all in (-infinity, theta/T)). So g = theta m_1/(2T^2) works in F5, and P >= 0.09 m_1 sqrt(nu). If theta <= 2, m_1 = floor(T/2) >= T/3, giving 0.03 T sqrt(nu), and nu <= g^2/24 follows from nu <= theta^2/(864 T^2). For theta in (1,2] the claim's condition is nu <= 1/(900T^2), which suffices. If theta > 2, m_1 = floor(T/theta) >= T/(2 theta), giving 0.045 T sqrt(nu)/theta, and theta m_1 >= T/2 shows that nu <= 1/(384 T^2) suffices.

*Lower bound, train.* N_t jumps at theta m/t, so the train differs on the two sides of every point theta q, q in F = {m/t : 1<=m<=t<=T}, and is constant between consecutive points. Different fractions differ by at least 1/T^2, and the first is 1/T, so g = theta/T^2. |F| is the number of coprime pairs m<=t<=T. Among the T^2 ordered pairs at most sum_p floor(T/p)^2 <= 0.4523 T^2 have a common prime factor, so |F| >= 0.27 T^2. F5 gives 0.18*0.27 = 0.048. QED

### Critical pairs
For a path S call (t,k), 1<=t<=T, k>=1, **critical** if N_{t-1} = k-1 and the recursions started at time t from k and from k-1, driven by S_{t+1..T}, end in different values. This does not depend on S_t. If S_t passes upward through theta k while all other S_u stay fixed and off the lattice theta Z, then N_T jumps by exactly 1 if (t,k) is critical and stays unchanged otherwise. In the first case all N_u, t<=u<=T, jump by 1 (F1).

**Generic position.** Identify w with a Gaussian vector in R^{n+1} with covariance I/n, append 0 to all inputs, and replace A_t, B_t by A_t + eps h_t, B_t + eps h_t with fixed h_t in R^{n+1}. D is unchanged. As eps -> 0, S^eps -> S. A.s. S_t is not in {theta k: k>=1} (either A_t != 0, or S_t = 0), so N_T is locally constant at S and P[N_T(S^eps) != N_T(S'^eps)] converges to the value at eps=0. It suffices to prove the bounds for small eps > 0 and generic h. Since n+1 >= 2, for generic h all A_t, B_t are nonzero, and for u != t neither A_t, A_u are parallel nor B_t, B_u. Let S^s = S + sD, A^s = A + s(B-A), s in [0,1].
For a.e. w no two times u != t have S^s_t = theta k, S^s_u = theta k' at the same s. Indeed, with a = B_t-A_t, b = B_u-A_u, elimination of s gives (w.a)(theta k' - w.A_u) = (w.b)(theta k - w.A_t). If a = b = 0 there is no crossing a.s.; if exactly one is 0, the equation is not an identity. If both are nonzero and it is an identity in w, the linear parts give k' a = k b and the quadratic parts then (k'/k)A_t = A_u, which was excluded. So the exceptional set is null.

**F6.** P[N_T(S) != N_T(S')] <= liminf_{delta->0} int_0^1 ds sum_{t,k<=T} (1/2delta) E[ |D_t| 1{|S^s_t - theta k| < delta} 1{(t,k) critical for S^s} ].
*Proof.* For a.e. w, N_T(S^s) changes only at values s where a single S^s_t crosses a lattice point and (t,k) is critical. Criticality is locally constant near that s. So the number of changes equals lim_delta int_0^1 sum (1/2delta)|D_t| 1{..}1{..} ds. Use P[differ] <= E[number of changes] and Fatou. QED

**F7 (harmonic bound).** Let omega be a path such that no two times cross lattice points at the same r > 0 along r -> r omega. Let R > 0, lambda > 1, and let (t_i,k_i) be the critical crossings for r in (R, lambda R]. Then sum_i 1/k_i <= 1 + (lambda-1)(1+ln T).
*Proof.* A crossing has omega_t > 0, so it is upward in r, and each critical one raises N_T by 1; N_T <= T, so there are at most T. Order them by t_i, ties by increasing r. Fix j, put tau = t_j. The first j crossings have t_i <= tau, so each raises N_tau by 1 at r_i, and N_tau is nondecreasing in r (F3). So N_tau(lambda R omega) >= N_tau(R omega) + j. By F3 the left side is <= lambda (N_tau(R omega)+1), hence j <= (lambda-1) N_tau(R omega) + lambda. At r_j the value N_tau = k_j has just jumped, so N_tau(R omega) <= k_j - 1 and j <= (lambda-1)k_j + 1. So k_1 >= 1 and k_j >= (j-1)/(lambda-1) for j >= 2. Sum up to j <= T. QED

### Theorem 2(i)
Work in generic position, fix s and write S for S^s. All A^s_t and D_t depend only on the projection of w to W = span{A_t, B_t : t<=T}; let d be its dimension, d <= min(n+1,2T) (the bound below increases in d). Up to the factor n^{-1/2}, absorbed into the vectors, w on W is r omega with r ~ chi_d (density g_d) independent of omega uniform on the sphere. Put a(omega) = max_t |D_t(omega)|.
For fixed omega the inner sum in F6 is sum_{t,k} int dr g_d(r) (1/2delta) r|D_t(omega)| 1{|r S_t(omega) - theta k|<delta} 1{crit}. For delta < theta/2 each term is bounded by a(omega) sup_r r^2 g_d(r)/(theta k - delta), since the r-window has length 2delta/|S_t(omega)| and |S_t(omega)| >= (theta k - delta)/r there. This is a bound integrable in (s,omega), so dominated convergence applies. For a.e. (s,omega) the path is generic for F7 (for u != t, A^s_t and A^s_u are parallel for at most finitely many s, or for all s, which is excluded at s=0; and for non-parallel vectors S_t(omega)/k = S_u(omega)/k' is a null set of omega). As S_t(omega) = theta k/r at a crossing, the limit is

(2) sum_i g_d(r_i) r_i |D_{t_i}(omega)|/S_{t_i}(omega) <= (a(omega)/theta) sum_i q(r_i)/k_i, q(r) = r^2 g_d(r) = d g_{d+2}(r),

over all critical crossings r_i > 0. (r^2 g_d is proportional to g_{d+2}, and int r^2 g_d = d.) Take lambda = 1 + 1/sqrt(d) <= 2 and windows (lambda^i, lambda^{i+1}]. By F7, sum_i q(r_i)/k_i <= (1 + (1+ln T)/sqrt d) sum_windows sup q.

*sum_windows sup q <= 6d.* G = g_{d+2} is unimodal with mode sqrt(d+1). By Gamma(x) >= sqrt(2 pi) x^{x-1/2} e^{-x} with x = (d+2)/2, sup G <= sqrt(e/pi) < 1. The window with the mode and one neighbour contribute at most 2 (on the mode window G is at least the smaller of its two end values, so the neighbour at that end can use it in the next step, and the other neighbour is the exception). Every other window has sup G <= the average of G over the adjacent window towards the mode, and every window is used at most once on each side. The adjacent window has length at least r/(lambda sqrt d) for each of its points r, so these contribute at most lambda sqrt(d) E[1/chi_{d+2}] <= lambda, using E[chi_{d+2}^{-1}] <= (E chi_{d+2}^{-2})^{1/2} = d^{-1/2}. The total is at most 2 + 2 = 4 <= 6.

*E a(omega).* max_t|D_t(w)| = r a(omega) with independent factors, E r >= sqrt(2d/pi), and E max_t|D_t| <= sum_t E|w.(y_t-x_t)| = sqrt(2/pi) sum_t 2 sqrt(nu_t) = 1.596 V. So E a(omega) <= 2V/sqrt(d).

Together: P[N_T differ] <= (1/theta)(2V/sqrt d)(6d)(1+(1+ln T)/sqrt d) = 12(sqrt d + 1 + ln T)V/theta.

*Spike at T.* s_T differs only if N_{T-1} differs, or N_{T-1} agrees (= k-1) and theta k separates S_T, S'_T. The second event has probability at most 2.8 V/theta by F8. QED

### Theorem 2(ii)
**F8.** P[some theta k, k>=1, separates S_t and S'_t] <= 2.8 V_t/theta, V_t = sum_{u<=t} sqrt(nu_u).
*Proof.* If A^s_t = 0 at some s the value there is 0, not a lattice point; for other s let sigma be the sd of S^s_t. As in F6 the probability is at most int_0^1 ds sum_k E[|D_t| | S^s_t = theta k] phi(h_k)/sigma, h_k = theta k/sigma (values of s with sigma = 0 are at most one point or, if A^s_t = 0 for all s, there is no crossing). The sd of D_t is at most v = 2V_t (triangle inequality), and given S^s_t = theta k, D_t is Gaussian with |mean| <= v h_k and sd <= v. So the sum is <= (v/theta) sum_k (theta/sigma) f(k theta/sigma), f(h) = (h+1)phi(h). f is unimodal on [0,infinity), so sum_{k>=1} Delta f(k Delta) <= int_0^infinity f + sup_h h f(h) <= 0.899 + 0.514 < 1.42 for every Delta > 0. This gives 2.84 V_t/theta. With the sharper E|Z+mean| <= |mean| + sqrt(2/pi) sd, f may be replaced by (h+0.8)phi(h), and the constant is 0.799+0.47 < 1.4, hence 2.8 V_t/theta. (Limits delta -> 0 for fixed t are Gaussian density limits; F6's Fatou step applies, and near sigma = 0 the integrand is bounded by the last display.) QED

If the trains differ, let t be the first time of difference. Then N_{t-1} agrees and some theta k separates S_t, S'_t. Sum F8 over t with V_t <= t sqrt(nu). QED

### Theorem 2(iii)
N_T(S;theta) = N_T(S/theta;1), so use r = 1/theta along the path r S^s and F6 for each theta. Fix w and s. At a crossing theta_i = S_t/k, so the delta-limit of the average over ln(theta) in a unit interval gives sum_i |D_{t_i}|/S_{t_i} = sum_i |D_{t_i}|/(theta_i k_i) <= (max_t|D_t|/theta_0) sum_i 1/k_i. By F7 with lambda = e the sum is <= 1+(e-1)(1+ln T) <= 2.72+1.72 ln T. Terms before the limit are bounded by 2 max_t|D_t|/(theta_0 k) for small delta, so dominated convergence holds. Multiply by E max|D_t| <= 1.596 V: at most (4.4+2.8 ln T)V/theta_0. For s_T add F8. QED

### Theorem 2(iv)
Now N is driven by S+c, c = u_0. Let a = max_t|D_t| (independent of c) and H(c) = N_T(S+c), nondecreasing with H(c+theta) <= H(c)+1 (F2). As S+c-a <= S'+c <= S+c+a, different counts imply H(c+a)-H(c-a) >= 1. So, given w,
P[differ] <= (1/theta) int_0^theta (H(c+a)-H(c-a)) dc = (1/theta) int_{-a}^{a} (H(c+theta)-H(c)) dc <= 2a/theta.
Take expectations: 2*1.596 V/theta <= 3.2 V/theta. s_T is determined by N_T and N_{T-1}. QED

### Theorem 3
Let p = nu n, q = ceil(theta^2 n/4), P and M disjoint coordinate sets of sizes p and q; p+q <= n/8+n/4+1 <= n/2. Fix z in {-1,1}^n, and write z^P for z flipped on P. T even:
x_t = z (t odd), -z (t even, t<T), x_T = -z^M;  y_t = z (t odd), -z^P (t even, t<T), y_T = -z^{P u M}.
All distances are 0 or p. Put G = 2 w.z|_M, H = 2 w.z|_P, R = the sum of w_i z_i outside P u M: independent, sd(G) = sigma = 2 sqrt(q/n) in [theta, sqrt2 theta] (n >= 4/theta^2), sd(H) = 2 sqrt(nu), Var R >= 1/2. Let Z = w.z = R+G/2+H/2 and U = TH/2 ~ N(0,tau^2), tau = T sqrt(nu) <= theta. Then S_t = Z, S'_t = Z+(t-1)H/2 (t odd); S_t = 0, S'_t = tH/2 (t even, t<T); S_T = G, S'_T = G+U.
Event E: 0<U<theta, theta-U <= G < theta, R <= -theta. On E, H = 2U/T <= U, G/2 < theta/2, H/2 < theta/2, so Z < 0 and Z+U < theta. At odd t neither neuron spikes, at even t < T neither does (S'_t <= U < theta), so N_{T-1} = 0 for both. At T, S_T = G < theta and S'_T >= theta: only y spikes.
P[G in [theta-U,theta) | U] >= U phi(1)/(sqrt2 theta) >= 0.171 U/theta; E[U; 0<U<theta] = tau(phi(0)-phi(theta/tau)) >= 0.156 tau; P[R <= -theta] >= 1-Phi(sqrt2) >= 0.0786. The product is >= 0.00209 tau/theta; with the unrounded values 0.17110, 0.15697, 0.07864 it is 0.002112, so 0.0021 holds.
*Odd T >= 3.* Use the construction for T-1 and x_T = y_T = z. Then S_T = Z+G < -theta+theta/2+H/2+theta <= theta, as H <= U < theta, so x has no spike, and S'_T = S_T+U < 2 theta, so y has no second spike. The counts are 0 and 1. QED

### Theorem 4
S_1 = S'_1, S_2 = 0 < theta, so s_2(x) = -1. S'_2 = w.(z-z') ~ N(0,4nu), and N_1 <= 1, so S'_2 >= 2 theta forces a spike of y. The probability is 1-Phi(theta/sqrt(nu)). QED

