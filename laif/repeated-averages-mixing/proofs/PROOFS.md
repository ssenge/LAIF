# Repeated averages on graphs: the L1 mixing time is not of order max{gamma, n log n}, nor max{|E| t_mix, n log n}

Source [1]: arXiv:2205.04535 (Definitions 1 and 2, Theorems 1, 2 and 4, Conjecture 1).

## 0. Setting
G is connected and simple with n vertices, edge set E, Laplacian L = D - A, second eigenvalue lambda_2, gamma = |E|/lambda_2.
One step picks a uniform edge and replaces both end values by their average.
t_(eps,1) is the least t with E|v(t) - vbar|_1 <= eps for every start with |v(0)|_1 = 1. A start e_x is allowed, and there vbar = 1/n. Write p = 1/(2|E|).

- **Mean walk.** E v(t) = M^t v(0) with M = I - pL. M is the transition matrix of the walk that crosses each incident edge with probability p per step.
- **(J)** By Jensen, E|v(t) - vbar|_1 >= |M^t e_x - 1/n|_1 = 2 TV(law of X_t, uniform). Hence for every vertex set S, E|v(t) - vbar|_1 >= 2(P_x(X_t in S) - |S|/n).
- t_mean(eps) is the least t with max_x |M^t e_x - 1/n|_1 <= eps. This is |E| times the total variation mixing time of the walk with rate 1/2 per edge, for fixed eps up to constants and a change of eps. By (J), t_(eps,1) >= t_mean(eps).
- **(U)** Implied by [1], Theorem 4 (which has log sqrt(n) in place of log n): t_(eps,1) <= 4 gamma (log n + log(1/eps)).

Every lower bound below holds for each fixed eps < 2, the whole meaningful range, as |e_x - 1/n|_1 < 2.

## 1. Theorem 1 (tree and clique): Conjecture 1 fails by a factor log n
G_h: binary tree of depth h with m = 2^h leaves, plus a clique on m further vertices, plus a perfect matching between leaves and clique.
Then n = 3m - 1, |E| = (m^2 + 5m - 4)/2, and for h >= 1:

(a) 1/8 <= lambda_2 <= 2n/(n-1), so |E|(n-1)/(2n) <= gamma <= 8|E|. In particular gamma/(n log n) -> infinity.
(b) For 0 < eta < 1 and t <= (1-eta)|E|h, from the root, E|v(t) - vbar|_1 >= 2(1 - 4/(eta^2 h) - 2^(-eta h/2)).

Consequently t_(eps,1) >= (1 - o(1)) |E| h >= (1/8 - o(1)) gamma log_2 n, and with (U) t_(eps,1) is of exact order gamma log n.

**Proof of (a).** Upper bound: the root has degree 2, and lambda_2 <= (n/(n-1)) min deg (test function e_x - 1/n).
Lower bound: let f be any function, a its mean on the clique K, g = f - a. Let E_T, E_M, E_K be the Dirichlet energies on tree, matching and clique.
The clique gives sum_K g^2 <= E_K/m. The matching gives S_h := sum_leaves g^2 <= 2E_M + 2E_K/m.
Let S_k be the sum of g^2 over depth k. For v with children c1, c2, g(v) = avg g(c) - avg(g(c) - g(v)), so g(v)^2 <= (3/2) avg g(c)^2 + 3 avg (g(c) - g(v))^2.
Summing over depth k gives S_k <= (3/4) S_(k+1) + (3/2) E_(k,k+1). Summing over k < h, with S the sum of all S_k, gives S - S_h <= (3/4) S + (3/2) E_T, so S <= 4 S_h + 6 E_T.
In total sum g^2 <= 6E_T + 8E_M + (9/m) E_K <= 8(E_T + E_M + E_K), as m >= 2. The sum of (f - mean f)^2 is at most sum g^2, so lambda_2 >= 1/8.

**Proof of (b).** From a tree vertex the depth rises with probability at most 2p = 1/|E| per step (two children, or one matching edge at a leaf). Give clique vertices depth h+1.
The depth at time t is then at most N, where N is dominated by Bin(t, 1/|E|), with mean at most (1-eta)h and variance at most h.
By Chebyshev P(N >= (1-eta/2)h) <= 4/(eta^2 h). The set S of depth at most (1-eta/2)h has at most 2^((1-eta/2)h+1) vertices, and n >= 2*2^h, so |S|/n <= 2^(-eta h/2). Use (J). QED

## 2. Theorem 2 (bounded degree): the same failure, at every polynomial order of gamma
Let H be a connected simple cubic graph on m vertices with Laplacian gap lambda (take an expander family, lambda >= lambda_0 > 0; existence is classical).
Let G be H with every edge replaced by a path of l edges, l >= 2. Then n = m + 3m(l-1)/2, |E| = 3ml/2, the maximum degree is 3, and

(a) 1/(l^2 (1 + 7/lambda)) <= lambda_2(G) <= pi^2/l^2, so gamma is of order n l^2.
(b) For every integer r >= 1 and t <= |E| l^2 r/12, from a branch vertex, E|v(t) - vbar|_1 >= 2(1 - 4/r - 3*2^r/m).

With r = floor((1/2) log_2 m): t_(eps,1) >= (1/24 - o(1)) |E| l^2 log_2 m >= (1/24 - o(1)) (1 + 7/lambda_0)^(-1) gamma log_2 m.
For l = ceil(m^beta) with fixed beta > 0, gamma is of order n^(1 + 2beta/(1+beta)) >> n log n and log m is of order log n, so t_(eps,1) has exact order gamma log n.
The exponent of gamma takes every value in (1,3).

**Remark.** If the degree is bounded and lambda_2 >= c, then gamma is of order n, and for eps < 1 Theorem 1 of [1] with (U) gives order n log n, as conjectured. For bounded degree the failure needs lambda_2 -> 0, and Theorem 2 shows that it then occurs in full.

**Proof of (a).** Upper bound: take two disjoint edges of H and on each of the two paths the function sin(pi i/l). Both functions have disjoint, non-adjacent supports and Rayleigh quotient 2 - 2cos(pi/l) <= pi^2/l^2; min-max gives the claim.
Lower bound: let f be a function with energy Q, F its restriction to branch vertices V(H), a the mean of F.
By Cauchy-Schwarz on each path the energy of F on H is at most l Q, so sum_V(H) (F-a)^2 <= lQ/lambda.
Orient the edges of H. For the i-th interior vertex x on the path from u, |f(x) - F(u)|^2 <= i * (path energy), so
(f(x)-a)^2 <= 2i*(path energy) + 2(F(u)-a)^2. Summing i = 1..l-1 and over paths (at most 3 per u): at most l^2 Q + 6 l * lQ/lambda.
Together the sum of (f-a)^2 is at most l^2 Q (1 + 7/lambda).

**Proof of (b).** From a branch vertex u let R be the distance to u and tau the hitting time of the set of the three neighbouring branch vertices.
Before tau, E[change of R^2 per step] is 2p for R > 0 and 3p for R = 0. So P(tau <= T) <= E R^2(min(tau,T))/l^2 <= 3pT/l^2, which is 1/2 at T = |E| l^2/3.
By the strong Markov property and regularity, the successive times tau_1, tau_2, ... between new branch vertices are i.i.d.
If r transitions happen by time t <= rT/4, fewer than r/4 of tau_1..tau_r are larger than T, as their sum is at most t. Each is larger than T with probability at least 1/2, so by Chebyshev this has probability at most (r/4)/(r/4)^2 = 4/r.
Otherwise the last branch vertex visited is within H-distance r-1 of the start (at most 3*2^(r-1) vertices), and X_t is there or inside one of its three paths.
This set S has at most 3*2^(r-1)(3l-2) vertices and n = m(3l-1)/2, so |S|/n <= 3*2^r/m. Use (J). QED

## 3. Theorem 3: the order max{|E| t_mix(walk), n log n} is not right either
**Lemma (entropy in a set of low degree).** Let A be a vertex set such that every y in A has at most D neighbours in A and at most s outside. For x in A, n >= 2 and all t,
E|v(t) - vbar|_1 >= 2(1 - s t/(2|E|) - (2D + s) t/(|E| log_2 n) - n^(-1/2)).

*Proof.* Define w on A by w(0) = e_x and the following updates: an edge inside A averages w, an edge from y in A to the outside replaces w_y by w_y/2, other edges do nothing. By induction 0 <= w <= v on A.
Let W = sum w <= 1. Each step loses in expectation at most s W/(2|E|), so E W(t) >= 1 - st/(2|E|).
Let H = -sum w_y log_2 w_y >= 0. Averaging w_i, w_j with sum z changes H from at least -z log_2 z to z - z log_2 z, so H rises by at most z.
An edge to the outside changes H by w_y/2 + (w_y/2) log_2 w_y <= w_y/2. So H rises in expectation per step by at most (D W + sW/2)/|E|, and E H(t) <= (D + s/2) t/|E|.
Let S = {y : w_y >= n^(-1/2)}, so |S| <= n^(1/2). Every y outside S has -log_2 w_y > (1/2) log_2 n, hence w(A \ S) <= 2H/log_2 n.
Then |v - vbar|_1 >= 2(v(S) - |S|/n) >= 2(W - 2H/log_2 n - n^(-1/2)). Take expectations. QED

**Graph.** For q >= 3 and s = ceil(q^(3/4)) <= q: A = [q] x [q], two points adjacent if they agree in exactly one coordinate. B is a clique on q groups of s vertices, and group i is joined to all of row i, {i} x [q].
Each y in A has 2(q-1) neighbours in A and s in B. Each u in B has q neighbours in A.
n = q^2 + qs, and |E| = q^2(q-1) + q^2 s + qs(qs-1)/2, which is (1/2 + o(1)) q^2 s^2, of order q^(7/2).

**Theorem 3.** As q -> infinity, for each fixed eps in (0,2):
(a) q/3 <= lambda_2 <= 6q, so gamma is of order |E|/q, that is q^(5/2).
(b) t_mean(eps) <= C_eps |E|/q.
(c) n log n = O(q^2 log q) = o(|E|/q).
(d) t_(eps,1) >= c_eps (|E|/q) log n. More precisely, for 0 < eta < 1 and t <= eta |E| log_2 n/(5q), E|v(t) - vbar|_1 >= 2(1 - eta - o(1)) from x in A.

So t_(eps,1)/max{gamma, t_mean(eps), n log n} >= c'_eps log n, and by (U) t_(eps,1) has exact order gamma log n = |E| t_mix log n.
Both Conjecture 1 and the order max{|E| t_mix, n log n} fail, by the largest factor that (U) allows: t_(eps,1) <= C_eps log n * gamma on every graph.

**Proof.** (a) Upper: lambda_2 <= (n/(n-1)) min deg <= 2(2(q-1) + s) <= 6q. Lower: the graph on A has gap q (Cartesian square of K_q). With a the mean of f on A, sum_A (f-a)^2 <= Q_A/q.
For u in group i average over row i: (f(u)-a)^2 <= (2/q) sum_j (f(u)-f(i,j))^2 + (2/q) sum_j (f(i,j)-a)^2. Sum over u: at most (2/q) Q_AB + (2s/q) Q_A/q <= (2/q)(Q_AB + Q_A).
In total at most (3/q) times the energy.

(b) Write the moves of X in A as: with probability qp the column is refreshed to a uniform value (possibly the old one), with probability qp the row, and with probability sp the walk leaves to B. From B it enters A with probability qp per step.
Fix K >= 1, N = ceil(K/(qp)), t = 2N. From any start the walk is in A at some time up to N, except with probability e^(-K).
In the following N steps both coordinates are refreshed unless X leaves A, except with probability 2e^(-K). The chance to leave A between the entry and t is at most spt <= 2(K+1)s/q.
Refreshed values are uniform and independent of the times of refreshes and exits. So the law of X_t is within 2(3e^(-K) + 2(K+1)s/q) of uniform(A) in L1, and uniform(A) is within 2qs/n <= 2s/q of uniform(V).
As s/q -> 0, a large K = K(eps) gives distance at most eps for all large q, at t = 2N <= 4K|E|/q + 2.

(c) Clear: n <= 2q^2, and |E|/q is of order q^(5/2).

(d) Lemma with D = 2(q-1): 2D + s <= 5q, so the third term is at most eta. The second is at most eta s log_2 n/(10 q) -> 0. QED

**Order of t_mean.** The walk has not left x in A by time t with probability at least (1 - 3q/(2|E|))^t, as x has at most 3q neighbours. So |M^t e_x - 1/n|_1 >= 2((1 - 3q/(2|E|))^t - 1/n), and t_mean(eps) >= c_eps |E|/q for large q. With (b), t_mean(eps) and gamma have the same order.

**Mechanism (heuristic).** At a vertex of degree d the mean walk gains up to log d units of entropy per jump, the averaging process at most one bit per update. The term n log n sees only the average degree, and here a set B of o(n) vertices carries most edges. The bulk A then needs log n updates per vertex, at the low rate q/|E|.
