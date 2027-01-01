# Proofs: small balls for martingales, and the second moment of the fragmentation process

Reference numbers are those of the [README](../README.md).

log = natural logarithm. C0 = constant of Assumption 1 of [1]. Constants C', C'' are absolute unless a dependence is shown. "P is a chain under Assumption 1" includes non-reversible chains, and V finite or infinite; for infinite V read |V|^2 = infinity.

## 1. Statements

**Theorem A.** Let S_0,...,S_n be a martingale for a filtration (F_i), with |S_{i+1}-S_i| <= r, r >= 1, and E[(S_{i+1}-S_i)^2 | F_i] in [c,1], 0 < c <= 1. S_0 may be random. Let 0 < delta <= 1/2, a = (c/2)(1 - 3 delta/2), s_0 >= 16 r^2/delta^2. Then

    sup_x P(S_n = x | F_0) <= (s_0/(n+s_0))^a + 2 exp(-delta^2 s_0/(132 r^2)).

(A1) For n >= 2: sup_x P(S_n = x | F_0) <= 3 (132 r^2 log n/(delta^2 n))^a. Every exponent below c/2 is reached, with factor r^(2a).
(A2) If n >= 8 and 1-c <= A/log n: sup_x P(S_n = x | F_0) <= 73 e^(A/2) r (log n)^(3/2) n^(-1/2).

**Corollary 4.8 of [1].**
- *With increments at most K(log n)^b*: for every alpha < c/2 the bound n^(-alpha) holds for n >= n_0(c,alpha,K,b). With increments at most n^g, g < 1/2, the same holds for every alpha < (1-2g)c/2. This covers the use in Lemma 4.9 of [1], where the increments are at most k+1 with k ~ (log t)^2 before normalization.
- Hence alpha* = sup_c alpha(c) = 1/2 in Remark 4.13. (It is at most 1/2: steps +-1 have variance 1 in [c,1] and P(S_n=0) ~ (2/(pi n))^(1/2) for even n.)
- *As printed* the increments may be as large as n. This hints at a possible misprint: if the increments are +-sqrt(n) with probability 1/(2n) each and 0 otherwise, the variance is 1 and P(S_n=S_1) >= (1-1/n)^(n-1) > 1/e. The use in [1] is not affected.
- "For every n" has to become "for n >= n_0" when alpha is near c/2. This is harmless in [1], where t is large.

**Theorem B.** Let P be a chain under Assumption 1. There is t_0 = t_0(C0) such that for all t_0 <= t <= |V|^2 and all starting points v,u (also v != u)

    P_{v,u}(X_1(t) = X_2(t)) <= t^(-1/2) (log t)^7.

In particular E sum_v m_t(o,v)^2 <= t^(-1/2)(log t)^7 for every o, and for every alpha < 1/2 it is <= t^(-alpha) for t >= t_0(C0,alpha). For finite V and t > |V|^2 >= t_0 the left side is at most |V|^(-1) (2 log|V|)^7. The power -1/2 is optimal (symmetric walk on Z, [1] after Prop. 3.5); the power 7 is not optimized.

**Theorem C.** Let P be a chain under Assumption 1 and 0 < eps <= 1. There are c_* = c_*(C0,eps) > 0, of order eps^2/((1+C0) log(16/eps)), and t_0 = t_0(C0,eps) with

    P(there is v with m_t(o,v) >= eps) <= exp(-c_* t^(1/4) (log t)^(-7/2))      for all o and t_0 <= t <= |V|^2.

So Theorem 3.3 of [1] holds with every beta < 1/4, without reversibility.

**What the propositions of [1] become.** Prop. 3.5: every alpha < 1/2 (Theorem B). Prop. 3.7 used unchanged with alpha < 1/2: E sum_v m_t(v)^d <= t^(-gamma d) for every gamma < 1/20, 2 <= d <= t^gamma and t_0(C0,gamma) <= t <= |V|^2/3. Theorem 3.3 by the proof in [1]: every beta < 1/20; by Theorem C: every beta < 1/4. For reversible chains with a bounded ratio of the stationary weights, [4] has exp(-c eps^2 sqrt t), which is stronger. Whether the exponent 1/2 is reached for non-reversible chains is open.

## 2. Proof of Theorem A

**Lemma A1.** Let B = 1+delta, eta = delta/8, K = 16/delta^2, u(s,y) = s^(-a) exp(-y^2/(2Bs)). If s >= K r^2, |y| <= eta s/r, E X = 0, |X| <= r, sigma = E X^2 in [c,1], then E u(s-1,y+X) <= u(s,y).

*Proof.* Since 1/(s-1) = 1/s + 1/(s(s-1)),
u(s-1,y+X)/u(s,y) = (1-1/s)^(-a) e^Z, Z = p - q, p = -yX/(Bs), q = X^2/(2Bs) + W, W = (y+X)^2/(2Bs(s-1)) >= 0.

Sizes. As r >= 1, |y|+r <= (eta+1/K)s, so W <= w := (eta+1/K)^2 (16/15)/2 <= 0.0188 delta^2 (s >= 16). And |Z| <= rho := eta + 1/(2K) + w <= 0.176 delta. With rho' = rho e^rho/3 <= 0.070 delta, e^Z <= 1 + Z + (1+rho')Z^2/2.

Moments. E Z = -sigma/(2Bs) - E W, and E W = (y^2+sigma)/(2Bs(s-1)). For kappa = delta/4, Z^2 <= (1+kappa)p^2 + (1+1/kappa)q^2, q^2 <= X^4/(2B^2s^2) + 2W^2, E X^4 <= r^2 sigma, E W^2 <= w E W. Put omega = (1+rho')(1+1/kappa)w <= 0.101 delta and tau = (1+rho')(1+1/kappa)/(2BK) <= 0.168 delta. Using r^2/s <= 1/K,

    E e^Z <= 1 - (1-tau) sigma/(2Bs) - (1-omega) E W + (1+rho')(1+kappa) y^2 sigma/(2B^2 s^2).

The y^2 terms are at most -(y^2/(2Bs^2)) [1-omega - (1+rho')(1+kappa)sigma/B] <= 0, because sigma <= 1 and (1-omega)(1+delta) >= 1+0.79 delta >= (1+rho')(1+kappa). The remaining terms give E e^Z <= 1 - (1-omega-tau) sigma/(2B(s-1)). Now (1-omega-tau)/B >= (1-delta/2)/(1+delta) >= 1-3delta/2, so E e^Z <= 1 - a/(s-1). Finally (1-1/s)^(-a) = (1+1/(s-1))^a <= 1+a/(s-1), and (1+h)(1-h) <= 1. QED

**Proof of the theorem.** Fix x; put y_i = S_i - x, s_i = n-i+s_0, M_i = u(s_i,y_i), T = min{i <= n: |y_i| > eta s_i/r} (T = infinity if there is none). For i < n, s_i >= s_0+1, so by Lemma A1 M_{i and T} is a supermartingale and E[M_{n and T}|F_0] <= M_0 <= (n+s_0)^(-a). On {S_n = x, T = infinity}, M_n = s_0^(-a). This gives the first term.
On {S_n = x} the time T is not n, since y_n = 0. If T = i < n and S_n = x then |S_n - S_i| > eta s_i/r. Freedman's inequality after time i (variance at most n-i <= s_i, steps at most r) bounds the conditional probability by 2 exp(-eta^2 s_i/(2r^2(1+eta/3))) <= 2 exp(-delta^2 s_0/(132 r^2)). Averaging over the value of T gives the second term; no union over i is needed. QED

(A1): s_0 = 132 r^2 delta^(-2) log n is at least 16 r^2/delta^2. The second term is 2/n. With b = s_0/n the first is at most b^a. If b >= 1 the claim is trivial; otherwise b >= 1/n and a < 1 give 1/n <= b^a.
(A2): delta = 1/log n <= 1/2. Then a >= 1/2 - e with e = (1-c)/2 + 3delta/4 <= (A/2+3/4)/log n. For b = 132 r^2 (log n)^3/n < 1, b >= 1/n gives b^a <= b^(1/2) n^e <= e^(A/2+3/4) b^(1/2), and 3 e^(3/4) sqrt(132) < 73. If b >= 1 the claim is trivial. QED

## 3. Proof of Theorem B

**Setting.** As in Section 4 of [1]: X_1, X_2 share the vertex clocks and have independent skeletons Xh_1, Xh_2, independent of the clocks; N_i(t) = number of steps; t_1 < t_2 < ... the times when at least one walker steps, t_0 = 0; Z(l) = state (positions and step counts) after the l-th of them; Zinf = sigma-algebra of all Z(l); S = N_1 - N_2; tau(h) = min{l: (N_1+N_2)(t_l) >= h}. Given the skeletons, from step counts (a,b) the next state is (a+1,b+1) if Xh_1(a) = Xh_2(b) ("equal step"), otherwise (a+1,b) or (a,b+1) with probability 1/2 each ("different step"). So given the skeletons (Z(l)) is Markov, S is a martingale, and its increment is 0 at an equal and +-1 at a different step.

*Return probabilities.* sup_{u,v} P^k(u,v) is nonincreasing in k. Hence for finite V and |V|^2 < k <= 4|V|^2 it is <= C0/|V| <= 2 C0 k^(-1/2). Put C = max(1, 2C0). Then P^k(u,v) <= C k^(-1/2) for 1 <= k <= 4|V|^2. So for all starts

    (3.1)  P(Xh_1(n_1) = Xh_2(n_2)) = sum_w P^{n_1}(v,w) P^{n_2}(u,w) <= C n_1^(-1/2).

*Monotonicity.* q(t) := sup_{v,u} P_{v,u}(X_1(t) = X_2(t)) is nonincreasing: condition on the state at time h in P(X_1(t+h) = X_2(t+h)). This gives the statement for t > |V|^2 from t = |V|^2.

*Used from [1].* Lemma 4.2: P(N_1(t)+N_2(t) = n | Zinf) <= C' t^(-1/2) for t <= n <= 3t. Its proof uses only that, given Zinf, the holding times are independent, Exp(1) before an equal and Exp(2) before a different step; this holds for all starts and all P. (Claim 4.3 is stated there for k_1,k_2 > 0; the cases k_1 = 0 and k_2 = 0 follow from the same density comparison.)

**Lemma B1 (reduction).** Suppose t >= t_0(C0), t <= |V|^2, and that outside a set of skeletons of probability at most p_bad, P(S(tau(n)) = y | skeletons) <= Q for all y and t <= n <= 3t. Then P_{v,u}(X_1(t) = X_2(t)) <= p_bad + 4t^(-4) + C' C (log t) Q.

*Proof.* Let I = {n: |n-t| <= 3 sqrt(t log t)}. P(N_i(t) not in I) <= 2t^(-4) for large t. For n_1,n_2 in I, n = n_1+n_2 in [t,3t], the event N(t) = (n_1,n_2) is contained in {S(tau(n)) = n_1-n_2, N_1(t)+N_2(t) = n}. The first event is in Zinf, so by Lemma 4.2 the conditional probability given good skeletons is <= C' t^(-1/2) Q. Goodness and {Xh_1(n_1) = Xh_2(n_2)} depend on the skeletons only, so the sum over n_1,n_2 is at most |I|^2 * 2C t^(-1/2) * C' t^(-1/2) Q, by (3.1); |I|^2 <= 49 t log t. QED
(This replaces display (4.15) of [1]; one integrates over the good skeletons instead of conditioning on them.)

**Step 1: some exponent alpha_0 = alpha_0(C0) > 0.** (Replaces Lemmas 4.5, 4.7, 4.9, 4.10 of [1].)
Let m = ceil(4C^2), so P^m <= 1/2 entrywise (|V|^2 >= m, which follows from |V|^2 >= t_0). By the proof of Lemma 4.4 of [1] with delta = 1/2 (it needs only P^m <= 1/2), from every state, with probability at least 1/2 at least one of Z(1),...,Z(m) has different positions. Let G = number of indices 1 <= l <= jm with different positions at Z(l). By the Markov property G dominates a Binomial(j,1/2) variable, so P(G < j/4) <= e^(-j/8) for all starts. By Markov, P(P(G < j/4 | skeletons) > 1/2) <= 2e^(-j/8); otherwise E[G | skeletons] >= j/8.
Take j = ceil(32 log t) and call the skeletons good if this holds for all pairs of shifted skeletons (Xh_1(a+.), Xh_2(b+.)), 0 <= a,b <= 4t. Then p_bad <= (4t+1)^2 2t^(-4) <= 50 t^(-2).
Let k = jm+1, t <= n <= 3t, q = floor(n/(2k)), K_i = n-(q-i)2k for 0 <= i <= q. Between tau(K_i) and tau(K_{i+1}) let D and E be the numbers of different and equal steps. N_1+N_2 is K_i or K_i+1 at tau(K_i), so 2k-1 <= D+2E <= 2k+1. Hence there are at least k steps, and given the past and good skeletons E[D | .] >= j/8. By optional stopping S(tau(K_i)) is a martingale, |increment| <= D <= 2k+1, conditional variance E[D | .] in [j/8, 2k+1]. Divide by sqrt(2k+1): r = sqrt(2k+1), c >= (j/8)/(2jm+3) >= 1/(40m). (A1) with delta = 1/4 and q >= t/(3k) gives Q <= t^(-a/2), a = 1/(128m), for t >= t_0(C0). Lemma B1 gives q(t) <= t^(-alpha_0), alpha_0 = 1/(400m).

**Lemma B2 (equal steps).** Suppose q(s) <= s^(-alpha) for T_1 <= s <= |V|^2, 0 < alpha <= 0.45. Let H_k = number of 0 <= l <= k with equal positions at Z(l). Then E_{v,u} H_k <= M := 5 k^(1-alpha) for all v,u, for k >= k_1(T_1,alpha), 2k <= |V|^2; and for 0 < rho <= 1

    P( E[H_k | skeletons] > rho k ) <= 2 exp(-3 rho k^alpha/40).

*Proof.* Each equal l is followed by an Exp(1) holding time that is independent of Zinf. So E H_k <= 1 + E|{s <= t_{k+1}: X_1(s) = X_2(s)}| <= 1 + int_0^{2k} q + E(t_{k+1}-2k)^+. Here t_{k+1} is dominated by a sum of k+1 Exp(1) variables, so the last term is at most (k+1)/(4(k-1)) <= 1 (from x^+ <= (x+b)^2/(4b)). The integral is at most T_1 + (2k)^(1-alpha)/(1-alpha) <= T_1 + 3k^(1-alpha). This is the first claim.
By the Markov property E binom(H_k,i) <= M^i, so with theta = 1/(2M), E(1+theta)^{H_k} = sum theta^i E binom(H_k,i) <= 2. Jensen given the skeletons and Markov give P(E[H_k|skeletons] > rho k) <= 2(1+theta)^(-rho k) <= 2 exp(-3 rho k/(8M)). QED
(This replaces Lemma 4.11 of [1] and, for c near 1, Lemmas 4.5 and 4.7. The fraction of equal steps in a window tends to 0 with polynomially small exceptional probability once k is a power of log t.)

**Step 2: from alpha to 1/2.** Assume q(s) <= s^(-alpha) for T_1 <= s <= |V|^2, alpha in (0,0.45]. Put rho = 1/log t, k = ceil((54 log^2 t)^(1/alpha)). Since k^alpha >= 54 log^2 t, the exponent in Lemma B2 is at least 4 log t. Call the skeletons good if E[H_k | .] <= rho k for all shifted pairs, 0 <= a,b <= 4t; p_bad <= 50 t^(-2).
Let t <= n <= 3t, q = floor(n/k), K_i = n-(q-i)k. Now k-1 <= D+2E <= k+1, so the window has at most k+1 steps and E is at most H_k of the shifted process. Given the past and good skeletons

    k-1-2 rho k <= E[D | .] <= k+1.

Divide by sqrt(k+1): r = sqrt(k+1), 1-c <= 2rho + 2/(k+1) <= 3/log t <= 6/log q. (A2) with A = 6 gives Q <= C'' sqrt(k) (log t)^(3/2) (k/t)^(1/2) = C'' k (log t)^(3/2) t^(-1/2). By Lemma B1

    (3.2)  q(t) <= C''' C k (log t)^(5/2) t^(-1/2) <= C_1(C0,alpha) t^(-1/2) (log t)^(2/alpha + 5/2),   t_0(C0,alpha,T_1) <= t <= |V|^2.

First use alpha = alpha_0. This gives q(t) <= t^(-0.45) for t >= t_2(C0). Then use alpha = 0.45: 2/0.45 + 5/2 < 6.95, so q(t) <= t^(-1/2)(log t)^7 for t >= t_0(C0). With v = u = o and Claim 4.1 of [1] (d = 2) this is Theorem B. QED

*Range.* The argument uses return probabilities only up to t + 3 sqrt(t log t) + 1 steps and windows of polylogarithmic length, so it covers all t_0 <= t <= |V|^2; [1] has t < |V|^2/2. If |V|^2 < t_0(C0) the statement is empty.

## 4. Proof of Theorem C

Let d >= 2 walkers X_1,...,X_d start at o, with shared vertex clocks and independent skeletons Xh_i. By Claim 4.1 of [1], E m_t(o,v)^d = P(X_i(t) = v for all i). Let W = int_0^t sum_{i != j} 1{X_i(s) = X_j(s)} ds and M = int_0^t q <= 3 t^(1/2)(log t)^7 (Theorem B, t large). Fix

    L^2 = 48 log(16/eps),   eta = ((eps/8)^2/(7CL))^2,   r = L sqrt(eta t),   d = floor( (eta t/(2M log(4/eps)))^(1/2) ).

**(a) Meetings.** From every joint state E W <= d^2 M, so E W^i <= i!(d^2 M)^i by the Markov property, E exp(W/(2d^2M)) <= 2, and P(W > d eta t) <= 2 exp(-eta t/(2dM)) <= 2(eps/4)^d.

**(b) Independent clocks.** Let A_i = {s: X_i(s) = X_j(s) for some j != i}. Take independent unit Poisson processes e_i, independent of everything. Let Ñ_i jump with N_i outside A_i and with e_i on A_i. In the filtration that contains all skeletons from time 0, each Ñ_i has intensity 1 and no two jump together (walkers outside their A_i are at different vertices). By Watanabe's theorem, given the skeletons the Ñ_i are independent Poisson processes of rate 1. So the pairs (Xh_i, Ñ_i) are independent over i. This is a variant of the coupling in Lemma 4.15 of [1], with a separate set A_i for each walker.

**(c) Few walkers deviate.** Let D_i = N_i(t) - Ñ_i(t), I a set of ceil(d/2) walkers, x_i = +-1 signs, Y = sum_{i in I} x_i D_i (as a process in time). Y jumps by at most g when the clock of a vertex with g >= 2 walkers rings, and by 1 when some e_i rings, i in A_i. As e^x-1-x <= x^2 for |x| <= 1, for theta <= 1/d the compensator of exp(theta Y) has rate at most theta^2 sum (g^2+g) <= 3 theta^2 sum g(g-1), summed over vertices with g >= 2 walkers. So exp(theta Y - 3 theta^2 W) is a supermartingale in time. With theta = r/(12 eta t), which is <= 1/d for large t,

    P(x_i D_i >= r for all i in I, W <= d eta t) <= exp(-theta d r/2 + 3 theta^2 d eta t) = exp(-d L^2/48) = (eps/16)^d.

Summing over I and the signs, at most 4^d choices: P(at least d/2 walkers have |D_i| >= r, W <= d eta t) <= (eps/4)^d.

**(d) The other walkers.** If |D_i| < r and X_i(t) = v, then Xh_i(n) = v for some n with |n - Ñ_i(t)| <= r. As Ñ_i(t) is independent of Xh_i, this has probability at most P(Ñ_i(t) not in [t/2,2t]) + (2r+1) 2C t^(-1/2) <= 7CL sqrt(eta) = (eps/8)^2 for t large. These events are independent over i. So the probability that they occur for some set of ceil(d/2) walkers is at most 2^d (eps/8)^d = (eps/4)^d.

**(e) End.** If all walkers are at v, then W > d eta t, or (c), or (d) occurs. So E m_t(o,v)^d <= 4(eps/4)^d and P(m_t(o,v) >= eps) <= 4 * 4^(-d) for every v. Lemma 1 of [4] holds for every P and gives

    P(exists v: m_t(o,v) >= eps) <= eps^(-1)[(3t+1) 4^(1-d) + e^(-1.29 t)] <= e^(-d)      (t >= t_0(C0,eps)).

Here d = floor(c_1 t^(1/4)(log t)^(-7/2)) with c_1 = (eta/(6 log(4/eps)))^(1/2) (a smaller d than the one fixed above is allowed in all steps), of order eps^2/(C log(16/eps)); take c_* = c_1/2. QED

*Why 1/4.* Step (a) asks that d walkers are mostly apart. With probability about exp(-t^g) the clocks may keep sum_v m_s(v)^2 near t^(-1/2+g), and then only about t^(1/2-g) walkers are mostly apart. The two restrictions balance at g = 1/4. An exponent between 1/4 and 1/2 for non-reversible chains needs a different treatment of such clocks.

## Quoted results

Freedman's inequality, Watanabe's theorem, Claim 4.1, Lemma 4.2, the argument of Lemma 4.4 and the proof of Proposition 3.7 of [1], and Lemma 1 of [4]. The value of t_0 is not computed; in Theorem B it is very large, since alpha_0 is of order 1/C0^2.
