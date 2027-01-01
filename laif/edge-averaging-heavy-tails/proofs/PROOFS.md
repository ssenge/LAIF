# Consensus time of edge averaging with L^p opinions on tori and expanders

Setting of [1]: rate 1 clock on every edge, a ring replaces both opinions by their average, osc f = max f - min f,
tau_eps = inf{t : osc f_t <= eps}, 0 < eps <= 1, opinions i.i.d. copies of X with E|X|^p <= 1 (X need not be centred; its law may depend on n), independent of the clocks.
ln^+ x = max(0, ln x).
Torus: G = (Z/m)^d, m >= 3, n = m^d, so n^(2/d) = m^2. Write R = max_v |f_0(v)|.

## Statements

**Theorem 1 (torus, p > 1).** Let d >= 2, p > 1. There are c = c(d) > 0, C = C(d,p), and n_0 = n_0(d,p,eps) such that for n >= n_0

    c (n^(1/p)/eps)^(2/d) <= sup_X E tau_eps <= C (n^(1/p)/eps)^(2/d),      sup over all laws with E|X|^p <= 1.

So for fixed eps the order is exactly n^(2/(dp)), with no logarithm, and the dependence on eps is exact for n >= n_0(d,p,eps).
The lower bound is attained by X = +-n^(1/p) with probability 1/(2n) each, else 0.

**Theorem 2 (torus, p = 1).** Let d >= 2. For n >= n_0(d,eps):  c n^(2/d) ln(2/eps) <= sup_X E tau_eps <= C n^(2/d) ln(2/eps), with c, C depending on d only.
The upper bound holds for every n and every random f_0, independent of the clocks, with E|f_0(v)| <= 1 for all v; no independence or common law is needed.

**Theorem 3 (one law for all n).** Let d >= 2, p >= 1, eps in (0,1].
(a) For every fixed law with E|X|^p <= 1, E tau_eps = o(n^(2/(dp))). So the order in Theorems 1, 2 needs a law that varies with n.
(b) For every eta > 0 there is one symmetric law with E|X|^p <= 1 and E tau_eps >= c n^(2/(dp)) (ln n)^(-2(1+eta)/(dp)) for all large n, where c > 0 depends on d, p, eta and the law. So n^(2/(dp)) is right up to logarithms for one law.
(c) For every psi(n) -> 0 there is one symmetric law with E|X|^p <= 1 and E tau_eps >= psi(n) n^(2/(dp)) for infinitely many n = m^d. So (a) cannot be improved by any rate.

**Theorem 4 (lower bound for each symmetric law).** Let G = (Z/m)^d with d >= 1. If X is symmetric, E tau_eps >= (3/8)( c_3 E[ min(R/eps, n)^(2/d) ] - 1 ), c_3 = c_3(d) > 0.

**Theorem 5 (expanders).** Let the degrees be at most Delta and let lambda > 0 be the spectral gap of (1/2) x (graph Laplacian). For every p >= 1:
(a) for every f_0, independent of the clocks, with E|f_0(v)| <= 1 for all v:  E tau_eps <= (2/lambda)( ln(n/eps) + 2 );
(b) for X = +-1 with probability 1/2 each (one law for all n and all p), eps <= 1, n >= n_0(Delta):  E tau_eps >= ln n/(8 Delta).
So on a bounded-degree family with lambda >= lambda_0 > 0 the order of the supremum over all laws is ln n for every fixed eps, and for all eps >= n^(-K), K fixed.

## 0. Notation and cited facts

f_t = W_t f_0. W_t is a product of averaging matrices, doubly stochastic, independent of f_0. Column u of W_t is the averaging process started at 1_u (the *fragmentation* from u);
by reversal of the rings in [0,t], row v of W_t has the law of the fragmentation from v at time t. J is the all-ones matrix.
For h on V: En(h) = sum_(xy in E)(h(x)-h(y))^2, L h(x) = (1/2) sum_(y~x)(h(y)-h(x)), <-Lh,h> = En(h)/2. E W_t = e^(tL) (a walk that crosses each edge at rate 1/2).
lambda is the gap of -L. A ring of xy lowers |h|^2 by (h(x)-h(y))^2/2.
On the torus lambda = 1 - cos(2 pi/m) = 2 sin^2(pi/m), so 8/m^2 <= lambda <= 2 pi^2/m^2.

**Fact A.** ([2], Theorem 1 and the upper-bound part of Theorem 4.) Let kappa = (1-1/e)/4 and Phi(q) = int_q^1 ds/(s L(4/s)). Then P(Phi(Q_t) <= kappa t/2) <= e^(-kappa t/2) for Q_t the sum of squares of a fragmentation,
and on the torus, d >= 2, L(r) >= a_d r^(-2/d) for 1 <= r <= n/2. (Here L(r) is the Dirichlet constant of [2], not the operator.)

**Fact B (Bennett).** Independent centred Y_i with |Y_i| <= b and total variance <= V satisfy P(sum Y_i >= x) <= exp(-(V/b^2) h(xb/V)), h(u) = (1+u)ln(1+u)-u >= u ln(u/e). So P(|sum Y_i| >= x) <= 2 (eV/(xb))^(x/b).

## 1. Four lemmas

**Lemma 1 (flattening).** Torus, d >= 2. There is K = K(d) >= 8 with P(Q_t > K t^(-d/2)) <= e^(-kappa t/2) for 0 < t <= m^2, and P(Q_t > K/n) <= e^(-kappa t/2) for t >= m^2.
With C_1 = 2^(d/2) K:  P(max_(v,u) W_t(v,u) > C_1 t^(-d/2)) <= 2n e^(-kappa t/4) for 0 < t <= m^2.

Proof. If q >= 8/n, then 4/s <= n/2 for s >= q, and Phi(q) <= (d/(2a_d)) (4/q)^(2/d). If also q >= K_0 t^(-d/2), then Phi(q) <= (d/(2a_d)) (4/K_0)^(2/d) t <= kappa t/2 once K_0 = K_0(d) is large.
So P(Q_t >= max(8/n, K_0 t^(-d/2))) <= e^(-kappa t/2). Take K larger than K_0 and 8; note 1/n <= t^(-d/2) for t <= m^2 and t^(-d/2) <= 1/n for t >= m^2.
For the maximum write W_t = W'W'' with independent halves of length t/2. By Cauchy-Schwarz W_t(v,u) <= |row v of W'| |column u of W''|. All 2n vectors have the law of fragmentations at time t/2, so their squared norms are at most K (t/2)^(-d/2) off an event of probability 2n e^(-kappa t/4). QED

**Lemma 2 (L^2 decay without loss).** Any finite connected graph, h_t an averaging process with deterministic h_0, S_t the sum of (h_t - mean)^2, theta = max(1, 1/lambda). Then P(S_t > e^(-t/(4 theta)) S_0) <= e^(-t/4).

Proof. A ring of e multiplies S by 1 - l_e, 0 <= l_e = (difference of h along e)^2/(2S) <= 1, and sum_e l_e = En(h)/(2S) >= lambda. Since (1-l)^theta <= e^(-theta l), the drift of S^theta is at most -S^theta sum_e(1-e^(-theta l_e)).
If some theta l_e >= 1, the sum is at least 1-1/e. Otherwise it is at least (1-1/e) theta sum l_e >= (1-1/e) theta lambda >= 1-1/e. So E S_t^theta <= e^(-t/2) S_0^theta, and Markov's inequality gives
P(S_t^theta > e^(-t/4) S_0^theta) <= e^(-t/4). QED

**Lemma 3 (deterministic start).** Torus, d >= 2. There is C_2 = C_2(d) >= 1 with E tau_eps <= C_2 m^2 (1 + ln^+(D/eps)) for every deterministic f_0, where D = |f_0|_1/n.

Proof. Let s > 0 and t = 2(m^2+2s). Write W_t = W'W'' with independent halves of length m^2+2s. As W'J = JW'' = J, W_t - J/n = (W'-J/n)(W''-J/n). Each row of W' and column of W'' is, in law, a fragmentation.
By Lemma 1 at time m^2+s and Lemma 2 for the remaining time s, its squared distance to 1/n is at most (K/n) e^(-s/(4 theta)), off an event of probability e^(-kappa(m^2+s)/2) + e^(-s/4) <= 2e^(-kappa s/2) (as kappa/2 < 1/4).
So off probability 4n e^(-kappa s/2) all entries of W_t - J/n are at most (K/n)e^(-s/(4 theta)) in absolute value, and then osc f_t <= 2 (K/n) e^(-s/(4 theta)) nD = 2KD e^(-s/(4 theta)).
This is at most eps if s >= 4 theta ln^+(2KD/eps). Let s* = max(4 theta ln^+(2KD/eps), (4/kappa) ln n). For s >= s*, n e^(-kappa s/2) <= e^(-kappa s/4). Integrating P(tau_eps > t) with dt = 4 ds,
E tau_eps <= 2m^2 + 4s* + 16 int_0^inf e^(-kappa s/4) ds. Finally theta <= 1 + m^2/8, ln n <= d m^2 and ln^+(2KD/eps) <= ln(2K) + ln^+(D/eps). QED

**Lemma 4 (one tall opinion).** Torus, d >= 1. Let w_t be a fragmentation from a fixed vertex. There is c_3 = c_3(d) in (0,1] such that for M > 0 and every t with 1 <= t < c_3 min(M/eps, n)^(2/d):  P(M osc w_t > eps) >= 3/4.

Proof. The walk with kernel E w_t, lifted to Z^d, has mean squared Euclidean displacement d t. So the mass A of w_t outside the ball of radius r = (8dt)^(1/2) has E A <= 1/8 and P(A >= 1/2) <= 1/4. The ball has at most (2r+1)^d <= (3r)^d = (72dt)^(d/2) points.
So with probability at least 3/4, max w_t >= beta t^(-d/2), beta = (72d)^(-d/2)/2. Put c_3 = (beta/2)^(2/d). As t < c_3 n^(2/d), beta t^(-d/2) > 2/n, while min w_t <= 1/n. So osc w_t >= (beta/2) t^(-d/2), and M(beta/2)t^(-d/2) > eps as t < c_3 (M/eps)^(2/d). QED

## 2. Theorem 4 and the lower bounds on the torus

**Proof of Theorem 4.** Write f_0(v) = xi_v |f_0(v)| with independent fair signs xi, independent of the moduli and the clocks. Let u be the first vertex (fixed order) where |f_0| is maximal; u depends on the moduli only.
Put a_t = f_0(u) w_t with w_t = column u of W_t, and b_t = f_t - a_t. Flipping xi_u shows that (a_t,b_t) and (-a_t,b_t) have the same law given the moduli, so osc(a_t+b_t) and osc(a_t-b_t) = osc(-a_t+b_t) have the same conditional law.
Since 2 osc(a_t) <= osc(a_t+b_t) + osc(a_t-b_t), at least one of the two is >= osc a_t. Hence P(osc f_t > eps | moduli) >= (1/2) P(R osc w_t > eps | moduli) >= 3/8 for 1 <= t < t* := c_3 min(R/eps,n)^(2/d), by Lemma 4.
As osc f_t does not increase, P(tau_eps >= t | moduli) >= 3/8 for all t < t* if t* > 1, so E[tau_eps | moduli] >= (3/8) t*; if t* <= 1, E[tau_eps|moduli] >= 0 >= (3/8)(t*-1). Take expectations. QED

**Lower bound in Theorem 1.** X = +-n^(1/p) with probability 1/(2n) each, else 0: E|X|^p = 1, E X = 0, and R = n^(1/p) with probability 1-(1-1/n)^n >= 1-1/e.
For n large n^(1/p)/eps <= n, and Theorem 4 gives E tau_eps >= (3/8)(c_3 (1-1/e)(n^(1/p)/eps)^(2/d) - 1). QED (For d = 1 this is valid too, but not sharp for p < 2.)

**Lower bound in Theorem 2.** Take the same X with p = 1, so values +-n. Theorem 4 gives E tau_eps >= c n^(2/d) for n large, which is enough for eps > 1/16.
Let eps <= 1/16 and m^2 >= 12 pi^2/eps. With probability (1-1/n)^(n-1) >= 1/e exactly one opinion is nonzero; condition on f_0 = +-n 1_u. Let phi(x) = exp(2 pi i x_1/m), L phi = -lambda phi, and N_s = e^(lambda s) <f_s,phi>, a martingale with |N_0| = n.
A ring of xy changes <f,phi> by -(f(x)-f(y))(phi(x)-phi(y))/2, and |phi(x)-phi(y)| <= 2 sin(pi/m) <= 2 pi/m. So

    E|N_t-N_0|^2 <= (pi^2/m^2) int_0^t e^(2 lambda s) E En(f_s) ds.

With S_s = sum of (f_s - mean)^2: d/ds E S_s = -(1/2) E En(f_s) <= -lambda E S_s, S_0 <= n^2, E S_s <= n^2 e^(-lambda s). Integration by parts bounds the integral by 2 S_0 + 4 lambda int_0^t e^(2 lambda s) E S_s ds <= 2n^2 + 4n^2 e^(lambda t) <= 6 n^2 e^(lambda t).
By Chebyshev's inequality P(|N_t-N_0| >= n/2) <= 24 pi^2 e^(lambda t)/m^2. Choose e^(lambda t) = 1/(4 eps): the bound is 6 pi^2/(eps m^2) <= 1/2. Otherwise |<f_t,phi>| >= n e^(-lambda t)/2 = 2 eps n.
As sum phi = 0, |<f_t,phi>| = |<f_t - z,phi>| <= n osc(f_t)/2 for z = (max f_t + min f_t)/2. So osc f_t >= 4 eps > eps. Hence E tau_eps >= (1/(2e)) lambda^(-1) ln(1/(4 eps)) >= (m^2/(4 e pi^2)) (1/2) ln(1/eps), using eps <= 1/16. QED

## 3. Upper bounds on the torus (d >= 2)

**Theorem 2, upper bound.** Apply Lemma 3 given f_0 and take expectations: D = |f_0|_1/n has E D <= 1, and E ln^+(D/eps) <= ln(1/eps) + E ln^+ D <= ln(1/eps) + 1. So E tau_eps <= C_2 m^2 (2 + ln(1/eps)) <= 3 C_2 n^(2/d) ln(2/eps). QED

**Theorem 1, upper bound.** We prove more:

    E tau_eps <= (C_4/eps)^(2/d) E[R^(2/d)] + o(n^(2/(dp))),   C_4 = C_4(d,p),                                    (3.1)

with an error that is uniform over all laws with E|X|^p <= 1, for fixed eps, d, p. As 2/d <= 1 < p, Jensen's inequality gives E R^(2/d) <= (E R^p)^(2/(dp)) <= n^(2/(dp)), and Theorem 1 follows.

Parameters: a = 1/(dp) (so 0 < a < 2/(dp) < 2/d), q = min(1,p-1) > 0, N = 12/(a d q) >= 1, delta = eps/(4 C_1 N) <= 1. Let n^a <= t <= m^2 and k = delta t^(d/2).

*Truncation.* Let Y_u = f_0(u) 1(|f_0(u)| <= k). If R <= k, then f_t(v) = sum_u W_t(v,u) Y_u. Given the clocks, on the event max W_t <= C_1 t^(-d/2), the centred sum sum_u W_t(v,u)(Y_u - E Y_u) has terms bounded by b = 2 C_1 delta = eps/(2N)
and variance at most max W_t E Y^2 <= V := C_1 t^(-dq/2): for p < 2, E Y^2 <= k^(2-p) <= t^(d(2-p)/2); for p >= 2, E Y^2 <= 1. Use Fact B with x = eps/2, so x/b = N and xb = eps^2/(4N).
The mean E Y_u is the same for all u, so if all n centred sums are below eps/2 in absolute value, osc f_t <= eps. With Lemma 1,

    P(tau_eps > t) <= P(R > delta t^(d/2)) + 2n e^(-kappa t/4) + 2n (4eNC_1/eps^2)^N t^(-dqN/2),                   (3.2)

and t^(-dqN/2) <= n^(-a d q N/2) = n^(-6). So the last two terms together are at most n^(-4) for n >= n_0(d,p,eps).

*Times up to m^2.* int_0^inf P(R > delta t^(d/2)) dt = E (R/delta)^(2/d) = (4C_1N/eps)^(2/d) E R^(2/d). So E min(tau_eps,m^2) <= n^a + (4C_1N/eps)^(2/d) E R^(2/d) + m^2 n^(-4).

*Times after m^2.* Let H = {tau_eps > m^2}. By (3.2) at t = m^2, P(H) <= P(R > delta n) + n^(-4) <= delta^(-p) n^(1-p) + n^(-4) =: y. H is determined by f_0 and the rings up to time m^2, and the later rings are independent of them.
Apply Lemma 3 to the process restarted from f_(m^2), with |f_(m^2)|_1 <= |f_0|_1 = nD:

    E (tau_eps - m^2)^+ <= C_2 m^2 E[(1 + ln(1/eps) + ln(1+D)); H] <= C_2 m^2 P(H) (1 + ln(1/eps) + ln(1 + 1/P(H))),

by Jensen's inequality for the concave function ln(1+D) under P(.|H), with E[D|H] <= E D/P(H) <= 1/P(H). The right side increases in P(H), so P(H) may be replaced by y.
It is O(n^(2/d)(n^(1-p)+n^(-4)) ln n) with a constant that depends on d, p, eps. It is o(n^(2/(dp))) since 2/d <= 1 and

    2/(dp) - (2/d + 1 - p) = (p-1)(1 - 2/(dp)) > 0   for p > 1, d >= 2.

This proves (3.1). QED

*Small n.* For n < n_0 Theorem 2 gives E tau_eps <= C n^(2/d) ln(2/eps), so for fixed eps the bound C' n^(2/(dp)) with C' = C'(d,p,eps) holds for all n.

## 4. Theorem 3 (one law)

**(a), p > 1.** By (3.1) it is enough that E R^(2/d) = o(n^(2/(dp))). For A > 0, E R^p <= A^p + n E[|X|^p; |X| > A]. So limsup E R^p/n <= E[|X|^p;|X|>A], which tends to 0 as A -> inf. Use E R^(2/d) <= (E R^p)^(2/(dp)).

**(a), p = 1.** Let gamma in (0,1) and A >= 1 with E[|X|;|X|>A] <= gamma. Split f_0 = f' + f'' at |f_0| <= A and run both with the same clocks, so tau_eps(f) <= tau_(eps/2)(f') + tau_(eps/2)(f'').
The opinions f'/A are bounded by 1, so the upper bound of Theorem 1 with p = 2 and eps/(2A) gives E tau_(eps/2)(f') = O(n^(1/d)) = o(n^(2/d)), for fixed gamma.
For f'' let D'' = |f''|_1/n, E D'' <= gamma, and tau'' = tau_(eps/2)(f''). For t <= m^2, if max W_t <= C_1 t^(-d/2), then osc f''_t <= 2C_1 t^(-d/2) n D''. So P(tau'' > t) <= P(4C_1 nD''/eps > t^(d/2)) + min(1, 2n e^(-kappa t/4)), and, as 2/d <= 1,
E min(tau'',m^2) <= (4C_1 gamma/eps)^(2/d) n^(2/d) + O(ln n). Also P(tau''>m^2) <= 4C_1 gamma/eps + o(1/n) =: y, and as in Section 3, E(tau''-m^2)^+ <= C_2 m^2 y (1 + ln(2/eps) + ln(1+1/y)).
So limsup n^(-2/d) E tau_eps is bounded by a function of gamma that tends to 0 as gamma -> 0. QED

**(b)** Let X be symmetric with P(|X| > x) = min(1, c_0 x^(-p) (ln(e+x))^(-1-eta)). Then E|X|^p = int_0^inf p x^(p-1) P(|X|>x) dx is finite and tends to 0 as c_0 -> 0 (dominated convergence), so some c_0 > 0 gives E|X|^p <= 1.
There is x_n >= c n^(1/p)(ln n)^(-(1+eta)/p) with n P(|X|>x_n) = 1, so P(R > x_n) >= 1-1/e. Also min(x_n/eps, n) >= min(x_n, n) = x_n for large n. Theorem 4 gives the claim. QED

**(c)** We may increase psi and assume psi(n) >= 1/ln n. Let psi'(n) = psi(n)^(d/4), so psi' -> 0 and psi'^(2/d) = psi^(1/2). Choose n_1 < n_2 < ... of the form m^d with sum 1/n_k <= 1 and sum psi'(n_k)^p <= 1. Let X = +-x_k with probability 1/(2n_k) each, x_k = psi'(n_k) n_k^(1/p), and X = 0 otherwise.
Then E|X|^p = sum psi'(n_k)^p <= 1. For n = n_k, R >= x_k with probability at least 1-1/e, and Theorem 4 gives E tau_eps >= (3/8)(c_3(1-1/e) min(x_k/eps,n_k)^(2/d) - 1) >= (3/8)(c_3(1-1/e) psi(n_k)^(1/2) n_k^(2/(dp)) - 1) for large k, where x_k <= n_k and eps <= 1 were used.
This is at least psi(n_k) n_k^(2/(dp)) for large k, because psi^(1/2)/psi -> inf and psi(n) n^(2/(dp)) -> inf. QED

## 5. Theorem 5 (expanders)

**(a)** Given f_0 let S_t be the sum of (f_t - mean)^2. d/dt E S_t = -(1/2) E En(f_t) <= -lambda E S_t, S_0 <= |f_0|_2^2 <= |f_0|_1^2 = n^2D^2, and osc^2 <= 2S. So P(tau_eps > t | f_0) <= min(1, (2n^2D^2/eps^2) e^(-lambda t)), and
E[tau_eps | f_0] <= lambda^(-1)(1 + ln^+(2n^2D^2/eps^2)) <= lambda^(-1)(1 + ln 2 + 2 ln(n/eps) + 2 ln^+ D). As ln^+ D <= D/e, E ln^+ D <= 1/e, and 1 + ln 2 + 2/e < 4. QED

**(b)** Let t = ln n/(4 Delta). A greedy choice gives an independent set I with |I| >= n/(Delta+1). No edge has two ends in I, so the events "no edge at v rings up to t", v in I, are independent; each has probability at least e^(-Delta t) = n^(-1/4). They are independent of f_0.
So "v untouched and f_0(v) = 1" has probability at least n^(-1/4)/2, independently over I, and the same holds for -1. The probability that one of the two kinds is missing is at most 2 exp(-n^(3/4)/(2(Delta+1))) <= 1/2 for n >= n_0(Delta).
Otherwise osc f_t = 2 > eps. So E tau_eps >= t/2. QED

If the family is given by edge expansion h (every set of at most n/2 vertices has at least h|S| boundary edges), then lambda >= h^2/(4 Delta) by Cheeger's inequality.

## References
1. arXiv:2605.08783
2. Edge averaging with bounded opinions: ../../edge-averaging-consensus/proofs/PROOFS.md
