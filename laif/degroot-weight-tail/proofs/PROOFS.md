# Tail of the largest weight in the asynchronous DeGroot dynamics: proofs

References [1], [2] are those of the [README](../README.md).

## Setting

P is the transition matrix of an irreducible Markov chain on a countable set V. Every vertex has an independent Poisson clock of rate 1. The weights m_t(o,.) start with m_0(o,o) = 1. When the clock of v rings, the weight at v is moved to the vertices u in the proportions P_vu.
Equivalently, m_t(o,v) = P(X_t = v | clocks), where the walk X starts at o and makes a step from its present vertex whenever the clock of that vertex rings, with independent choices of the directions. So X is a continuous-time walk with jump rate 1.

*Assumption 1* of [1]: sup P^k(u,v) <= C0 k^(-1/2) for all k >= 1 (V infinite). It holds with a constant depending only on the maximal degree for simple random walk on infinite connected graphs of bounded degree.

"Reversible with ratio D" means pi_u P_uv = pi_v P_vu with 1 <= pi <= D. For simple random walk on a graph with degrees at most D one takes pi = degree.
Write A_t = {some v has m_t(o,v) >= eps}, G_lam = (lam + I - P)^(-1) = sum_k P^k/(1+lam)^(k+1), Gbar(t) = sup_v G_(1/t)(v,v), Gam_n(v) = sum_(k<=n) P^k(v,v), Gam_n = inf_v Gam_n(v). ln is the natural logarithm.

## Theorems

**Theorem A.** There is an infinite connected graph with all degrees at most 4 such that for its simple random walk, every start o and every eps in (0,1) there are times t_k -> infinity with

    P(A_(t_k)) >= (3/8) exp(-456 sqrt(t_k)/(1-eps)^2).

So for no c > 0 the bound P(A_t) < e^(-ct) holds for all large t, even if c may depend on the graph, on o and on eps.

**Theorem B.** Let the chain be reversible with ratio D on an infinite V. For all o, all eps in (0,1] and all t >= 1

    P(A_t) <= eps^(-1) [ (3t+1)( 2 exp(-eps^2 t/(300 D Gbar(t))) + e^(-t/3) ) + e^(-1.29 t) ].

Under Assumption 1, Gbar(t) <= (1 + 2.13 C0) sqrt(t), so P(A_t) <= exp(-c eps^2 sqrt(t)) for t >= t_0(C0,D,eps) with c = c(C0,D) > 0.
If Gbar(t) stays bounded, by G, then P(A_t) <= exp(-c eps^2 t/(D G)) for t >= t_0(D,G,eps) with an absolute c > 0. This covers Z^d for d >= 3.

**Theorem C.** Let the chain be reversible with ratio D, with Assumption 1 and

(R) for every delta > 0 there are eta in (0,1) and t_1 with eta Gbar(t) <= delta Gam_(ceil(6 eta t)) for all t >= t_1.

Then for every eps in (0,1] there are c > 0 and t_0 with P(A_t) <= e^(-ct) for all t >= t_0 and all o. This covers Z, with c of order eps^4, and Z^2, with c of order eps^2.

**Remarks.** For t = 0 the probability is 1, so a bound of this form needs t >= t_0 or a constant factor. Since o does not ring up to time t with probability e^(-t), always c <= 1. On a finite V the weights do not spread below 1/|V|.

## Proof of Theorem A
*Graph.* Half-line 0,1,2,...; at position x_k (k >= 1, x_1 = 1) attach a perfect binary tree T_k of depth d_k with root r_k = x_k,
n_k = |T_k| = 2^(d_k+1)-1 vertices. x_{k+1} = x_k + n_k. A_k = subgraph left of r_k (r_k included, T_k not),
S_k = number of its edges. Choose d_k >= 1 with n_k >= k S_k. Degrees <= 4, deg r_k = 4.
Fix o, eps; put a = 1-eps, kap = (a/40)^2, take k large with o in A_k, and write n, r, T, S. tau = kap n^2.

1. *Tree hits root fast.* The mean time from the root of a subtree with m vertices to its parent is 2m-1. So from any vertex of T
   the mean time to hit r is <= sum_{j<=d}(2(2^j-1)-1) <= 2n, and P(time > 4nj) <= 2^(-j).
2. *Number J of visits to r started before tau, from r.* Cycle lengths L_i are iid; J is a stopping time and
   sum_{i<=J} min(L_i,tau) <= 2 tau, so E J <= 2tau/E min(L,tau) by Wald. With probability 1/2 a cycle enters T and then has mean
   tree time n-2; by 1 the part beyond tau has mean o(1), since tau/(4n) = kap n/4 -> infinity. So E min(L,tau) >= n/5 and E J <= 10 tau/n.
3. *Time outside T, from r, during [0,tau].* A cycle goes left with probability 1/4, mean outside time <= 2S. It goes right with
   probability 1/4; stop at distance l = ceil(sqrt tau) <= n (no other tree is met before): mean time <= l, probability 1/l of
   reaching l, then at most tau more. So outside time truncated at tau has mean <= 2 sqrt tau + 1. By Wald the average over
   s in [0,tau] of P_r(X_s not in T) is <= (10/n)(2 sqrt tau + 1 + 2S)/4 <= 5 sqrt kap + 5S/n + O(1/n) = a/8 + o(1).
4. *From o.* The mean time to hit r is <= 2S^2 (commute time), adding at most 2S^2/tau = O(1/k^2) to the average. So some
   s in [tau/2,tau] has P_o(X_s not in T) <= a/4 + o(1).
5. *Hold.* h = 8n/a, t = s+h, H = {r does not ring in (s,t]}, P(H) = e^(-h), independent of all other clocks. Given H, a walker
   in T at time s moves as usual until it hits r and then stays. By 1, E[m_t(o,r) | H] = P(X_t = r | H) >=
   1 - a/4 - o(1) - 2n/h >= 1 - 5a/8. As m_t <= 1, P(m_t(o,r) >= eps | H) >= (1-5a/8-eps)/(1-eps) = 3/8.
6. t >= tau/2 = a^2 n^2/3200 gives n <= 57 sqrt t/a, so h <= 456 sqrt t/a^2. QED

## Tools for B and C
**Lemma 1 (no union over v is needed; any P).** P(A_t) <= eps^(-1)[ (3t+1) sup_v P(m_t(o,v) >= eps) + e^(-1.29t) ].
Proof. P(A_t) <= eps^(-1) E sum_v m_t(v) 1{m_t(v)>=eps} = eps^(-1) P(m_t(X_t) >= eps), as m_t(v) = P(X_t=v | clocks).
X_t = Y(M), Y the discrete skeleton, M ~ Poisson(t) the number of steps. Y (the n-th step uses the n-th direction variable) is independent of
the clocks, and m_t is a function of the clocks. If M <= 3t then X_t is one of Y(0..3t); condition on Y and
sum over these at most 3t+1 vertices. P(M > 3t) <= e^(-t(3 ln 3 - 2)). QED

*Duality.* For fixed t, v: u -> m_t(u,v) has the law of f_t, the DeGroot dynamics from f_0 = 1_v (time-reversed clocks). A ring at
u replaces f(u) by f(u) - l_u, l = Lf, L = I-P. 0 <= f <= 1.
*Finite approximation.* For finite V' containing v let only V' ring and keep f = 0 outside (walk killed on leaving V').
f^{V'} increases to f as V' grows, so bounds uniform in V' pass to the limit. (If f(u) > c then f^{V'}(u) > c for some finite V'; the bounds below give f^{V'}(u)^2 <= (5/6) eps^2, so f(u) < eps in the limit.) Below f = f^{V'}; sums over rings run over V'.
Put N = sum pi f^2, E = <f,Lf>_pi = sum_{V'} pi f l (true since f = 0 off V').
Ring at u: dN = pi(-2fl + l^2), dE = -pi l^2 (1+P_uu) <= -pi l^2. Hence E is nonincreasing; N_0 = pi_v <= D, E_0 <= D.
Write |l|^2 = sum_{V'} pi l^2; Cauchy-Schwarz: E^2 <= N |l|^2.

**Lemma 2.** P(sup_s N_s >= K) <= 2 e^(-K/(50D)). Proof. a = 1/(50D), W = exp(aN+2aE). Exponent jump x = a dN + 2a dE,
|x| <= 7aD <= 1, so e^x-1 <= x+x^2, sum x <= -2aE + (a-2a)|l|^2, sum x^2 <= 2D(9a^2+16a^2)|l|^2 = a|l|^2. As E >= 0,
W is a supermartingale, W_0 <= e^(3aD) < 2. QED

**Lemma 3.** P(N <= K on [0,t], E_t >= 4K/t) <= e^(-t/3). Proof. F = exp(-K/E) <= 1 (F = 0 if E = 0). A ring multiplies F by at most
exp(-z), z = K pi l^2/E^2, since 1/E' - 1/E >= (E-E')/E^2. While N <= K, sum z >= K/N >= 1, so the drift is
-F sum(1-e^(-z)) <= -(1-1/e) F. So E[F_t; N <= K on [0,t]] <= e^(-0.63t), and F_t >= e^(-t/4) on the event. QED

**Lemma 4.** f(u)^2 <= Gbar(t)(E + N/t). (Cauchy-Schwarz in the form <f,(L+1/t)f>_pi against delta_u/pi_u.)
Under Assumption 1, Gbar(t) <= 1 + C0 sqrt(3.1416/ln(1+1/t)) <= (1+2.13 C0) sqrt t for t >= 1.

**Proof of B.** K = eps^2 t/(6 Gbar(t)). Outside probability 2e^(-K/(50D)) + e^(-t/3): N <= K on [0,t] and E_t < 4K/t, so
f_t(u)^2 <= 5K Gbar(t)/t < eps^2 for all u. This bounds P(m_t(o,v) >= eps) for every v; use Lemma 1. QED

**Lemma 5 (N stays bounded after time s0).** Let s0 >= 80, K >= 58D. If N_{s0} <= K/4 and E_{s0} <= K/s0, then the conditional
probability that N exceeds K after s0 is <= e^(-s0/224).
Proof. be = 28K >= 1600D, a = s0/(112K), b = be a^2, W = exp(aN+bE); a/b = 1/(be a) = 4/s0 <= 1/20. Put r_u^2 = b pi l_u^2.
Exponent jump x_u <= -2a pi f l - (b-a) pi l^2, and |2a pi f l| <= 2r sqrt(D/be) <= r/20.
Call u big if r_u >= 1/4: then x_u <= r/20 - 0.95 r^2 <= -0.0468 and e^x-1 <= -0.0457. If r_u < 1/4 then
x_u = -2a pi f l - (b(1+P_uu)-a) pi l^2. With q = 1+P_uu in [1,2] this gives |x_u| <= r/20 + q r^2 <= r(1/20 + q/4) < 1, and
e^x-1 <= x+x^2 <= -2a pi f l - (q - 1/20 - (1/20+q/4)^2) r^2 <= -2a pi f l - 0.8 r^2.
No big vertex: the sum is <= -2aE <= 0. Some big vertex: with y^2 = sum of pi l^2 over small u, the sum over small u is
<= 2a sqrt(N) y - 0.8 b y^2 <= a^2 N/(0.8 b) <= 1.25K/be < 0.0447 while N <= K, so the total is < 0.
Thus W is a supermartingale until N > K, when W >= e^(aK). Start: aN + bE <= aK/4 + 28K a^2 K/s0 = aK/2. So the
probability is <= e^(-aK/2) = e^(-s0/224). QED

**Lemma 6 (bound valid under every hold).** n = ceil(6 s0). Outside probability D e^(-2.1 s0), for all s <= s0:
N_s <= (2n+1)D/Gam_n(v) + 1.
Proof. Skeleton independent of the clocks: f_s(u) <= h_n(u) + P_u(X_s = v, more than n steps | clocks), h_n(u) = P_u(Y hits v within
n steps). The last term is <= 2^(-n) R_s(u), where R_0 = 1_v and a ring at u adds 2PR(u) to R(u) (this dominates
E_u[2^{steps}; X_s=v | clocks]). R is nondecreasing in s and E sum pi R_{s0} = pi_v e^(2 s0); Markov at level 2^n >= e^(4.15 s0).
So N_s <= sum pi f_s <= sum pi h_n + 1. Finally h_n(u) Gam_n(v) <= sum_{k<=2n} P^k(u,v), and sum_u pi_u P^k(u,v) = pi_v. QED

**Proof of C.** K = eps^2 t/(6 Gbar(t)), s0 = eta t. By (R) with delta = c eps^2/D for a small absolute c, and since
K >= c' eps^2 sqrt t/(1+C0) -> infinity, for t >= t_0: s0 >= 80, K >= 58D and the bound of Lemma 6 is <= K/4.
So, with failure probability at most
  D e^(-2.1 s0) [L.6: N <= K/4 on [0,s0]] + e^(-s0/3) [L.3 with K/4: E_{s0} <= K/s0] + e^(-s0/224) [L.5: N <= K on [s0,t]]
  + e^(-t/3) [L.3: E_t <= 4K/t],
f_t(u)^2 <= Gbar(t) 5K/t < eps^2 for all u. Lemma 1 gives P(A_t) <= e^(-eta t/300) for t large. QED

(R) on Z: Gbar(t) <= C sqrt t, Gam_n >= c sqrt n. On Z^2: Gbar(t) <= C log t, Gam_n >= c log n.

*Why A and C fit.* At r_k, Gam_n(r_k) ~ n/V for V <= n <= V^2 (V = |T_k|), so shrinking time by eta shrinks Gam by eta and (R) fails.
