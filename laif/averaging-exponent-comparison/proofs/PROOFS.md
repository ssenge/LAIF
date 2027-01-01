# Proofs

Reference numbers are those of the [README](../README.md).

Model: finite connected graph, n vertices, each step a uniform vertex takes the l^p mean of its neighbours, 1 < p < inf. tau_p(eps) = first time with max - min <= eps.
[1, Question 6.1] asks: is E tau_{p2}(eps) <= C E tau_{p1}(eps) for all graphs, starts f_0, eps > 0 and p1 < p2, with an absolute C?

**Theorem.** Let p1, p2 in (1,inf) be different. There are eps, c, C > 0, depending on p1 and p2 only, and graphs with n -> inf vertices and starts f_0 in [-1,1]^V with
E tau_{p1}(eps) <= 4 n log n and E tau_{p2}(eps) >= c n^3/(log n)^C.
In [1] the starts lie in [0,1]; the map f -> (f+1)/2 takes the example there and halves eps. So the answer is no for every pair p1 < p2, also with a constant that depends on p1, p2 and eps. As p1 > p2 is allowed too, there is no comparison in the other direction either.

Notation: phi(s) = |s|^{p-1} sgn s, m_p(y) = l^p mean, x = m_p(y) iff sum phi(y_v - x) = 0. "Round" = n steps. C, c > 0 depend on p1, p2 and change from line to line. whp: with probability >= 1 - n^{-A}, where A is a large fixed number.

**Graph.** Layers V_j, j in Z_L, of m = 3r vertices, V_j completely joined to V_{j+1}; n = Lm, degree 2m. L is even, and m is of order (log n)^B with B > max(2, p1, p2), large enough for the estimates below.
**Start.** Let b in (0,1) with b^{p1-1} = 1/2. In each V_j, r vertices have the value sigma_j and 2r vertices the value -b sigma_j, where sigma_j = 1 for 0 <= j < L/2 and -1 otherwise.
In every layer sum phi_{p1}(f_0) = sigma_j (r - 2r/2) = 0, so the p1-mean is 0. The p2-mean of a layer is sigma_j a with a != 0, since r - 2r b^{p2-1} != 0 (a > 0 iff p2 > p1).

The constants are chosen in the order eps, eta, A, K', C_A, the power C' below, and last B; nothing before B depends on B.

## Step 1: the first updates

Let p be p1 or p2, and consider starts in which every layer has the same number c as its p-mean (each layer is the pattern or its negative). eta > 0 is a small constant. U_j(t) = vertices of V_j not updated up to time t, u_0 = C_A log n.

**Lemma 1.** whp, at every time t <= T = ceil(K' n log n), all vertices that have been updated have values in [c-eta, c+eta]. Here K' is any fixed constant. Moreover every vertex has been updated by time T with probability >= 1 - n^{1-K'}.

*Proof, first phase.* The order of first updates in V_j is a uniform permutation, so each U_j, given its size, is a uniform subset of V_j. We have sum_{V_j} phi(f_0 - c) = 0, hence sum_{V_j} phi(f_0 - c - eta/2) <= -k m with k = k(eta) > 0.
By Hoeffding's inequality for sampling without replacement and a union bound over j and the sizes, whp sum_{U_j} phi(f_0 - c - eta/2) < 0 whenever |U_j| >= u_0, and the same on the other side.
Let T_0 = floor(n log(m/(2u_0))). The expected size of U_j at T_0 is 2u_0 up to a factor 1+o(1). The indicators of "not updated up to T_0" are negatively associated, so Chernoff bounds hold for |U_j|, and whp u_0 <= |U_j| <= 4u_0 for all j at time T_0. So |U_j| >= u_0 for all j and t <= T_0. By induction all updated values up to T_0 are in [c-eta/2, c+eta/2]:
at an update, the updated neighbours contribute <= 0 to sum phi(y_v - c - eta/2) and the others contribute < 0.

*Second phase, T_0 <= t <= T.* Now |U_j| <= 4u_0. Let Y be the neighbour values at an update, and Y' the same with the entries of vertices in U replaced by c. If all updated values are in [c-1, c+1], then
m_p(Y) <= m_p(Y') + delta, delta = C (u_0/m)^{min(1, 1/(p-1))}.      (1)
Indeed let m' = m_p(Y') and g = m_p(Y) - m' > 0. Then sum phi(Y'_v - m') = 0 and sum phi(Y_v - m' - g) = 0. For an entry outside U, phi(z) - phi(z-g) >= c min(g, g^{p-1}) if p >= 2 [as phi(z)-phi(z-g) >= 2^{2-p} g^{p-1}], and >= c g if p < 2 (all arguments are bounded, and phi' >= c there).
The at most 8u_0 entries in U contribute at most C u_0. So m c g^{max(1,p-1)} <= C u_0.
Let y be the profile with c in place of the not updated values. Then y <= c + eta/2 at T_0, and at each update y(u) <= m_p(y on N(u)) + delta. We claim y_t <= c + eta/2 + delta log W_t, where W = 1 at T_0 and W_t(u) = e K avg_{v ~ u} W_{t-1}(v) at an update of u:
m_p(h) <= log(K avg e^h) for a constant K = K_p is [2, Lemma 4] at z = 0 (equal weights); scale by delta.
The recursion is linear and the chosen vertex independent of the past, so max E W_t <= exp(eK (t-T_0)/n) <= n^C. By Markov and a union bound over t and u, whp all W_t <= n^{C'}. So y <= c + eta/2 + C' delta log n <= c + eta, if B is large. The other side is the same. Until the first violation the condition "in [c-1,c+1]" holds. QED

## Step 2: p = p1 is fast

Here c = 0 for all layers. Take eta = eps/2. Let T_1 be the time at which all vertices have been updated; E T_1 <= n(1+log n). By Lemma 1, with T = ceil((A+1) n log n), whp T_1 <= T and osc f <= eps at time T_1. So tau <= T_1 on an event of probability >= 1 - 2n^{-A}.
On the complement (which is determined by the first T steps) tau <= T + (time from f_T), and by [1, Theorem 1.2(b)] the expected time from any start is at most C n^beta log(n/eps), beta = max(2p1/(p1-1), 3). Taking A > beta + 1,
E tau_{p1}(eps) <= n(1+log n) + 1 <= 4 n log n for large n.

## Step 3: p = p2 is slow

Say a > 0 (the case a < 0 is the same with the two halves exchanged). Put eta = a/8, T = ceil(3 n log n).
*Deep layers.* Compare with the start in which sigma_j = 1 for all j, using the same choices of vertices. At time T the two processes agree at u unless there is a chain of updates at times t_1 < ... < t_k <= T along a path from a layer with sigma = -1 to u. The expected number of chains of length k is at most
n (2m)^k binom(T,k) n^{-k} <= n (2e m T/(k n))^k <= n 2^{-k} for k >= 4 e m T/n. So whp chains have length < D = C m log n. By Lemma 1 (c = a), with probability >= 1 - 2n^{-2}, at time T all values in the layers D <= j <= L/2 - D are >= a - eta. Everywhere f_T >= -1.
*Slow profile.* Let M = L/2 - 2D and, on layer j, G = max( -1, -1 + (1 + a - eta) sin(pi (j-D)/M) ) for D <= j <= L/2 - D, G = -1 elsewhere. Then G <= f_T. G depends on the layer only, so S G(j) is the l^p mean of m copies of G(j-1) and m copies of G(j+1), the midpoint. Hence G - S G <= C/M^2 inside, and G - SG <= 0 where G = -1.
By the proof of [2, Theorem 1] (only the one-sided bound on G - SG is used) and monotonicity, E f_{T+t}(u) >= G(u) - C t/(n M^2) - 2P(F^c) for each u, where F is the event that G <= f_T; on F the process started from G at time T, with the same later choices, stays below f. At a middle vertex u of the left half, E f_{T+t}(u) >= a - 2 eta for t <= c n M^2. By symmetry (f -> -f and exchange of the halves) E f_{T+t}(u') <= -a + 2 eta for a middle vertex u' of the right half.
Together with the failure probability, E osc(f_{T+t}) >= 2a - 4 eta - o(1) >= 5a/4. As osc <= 2, P(osc(f_{T+t}) > a/2) >= 3a/8. The oscillation never increases. So E tau_{p2}(a/2) >= c n M^2. With eps = |a|/2 and L = n/m, D = o(L): E tau_{p2}(eps) >= c n^3/(log n)^{2B}. QED
