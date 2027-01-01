# Repeated averages and the random walk: comparison of the L1 mixing times

References [1], [2] are those of the [README](../README.md).

## 0. Setting and statements
G is a connected graph with n >= 2 vertices, edge set E (parallel edges are allowed, a simple graph has none) and maximum degree Delta. One step chooses a uniform edge and replaces both end values by their average.
t_eps is the least t with E|v(t) - vbar|_1 <= eps for every start with |v(0)|_1 = 1. By convexity one may take the starts e_x, and then vbar = 1/n.
The mean is E v(t) = M^t v(0) with M = I - pL, p = 1/(2|E|), L the Laplacian. M is the transition matrix of the walk that crosses each incident edge with probability p per step.
T = T_eps is the least t with max_x |M^t e_x - 1/n|_1 <= eps. Put rho(t) = (1/2) max_(x,y) |M^t e_x - M^t e_y|_1. Then rho(T) <= eps and rho(s+t) <= rho(s) rho(t).
gamma = |E|/lambda_2 with the smallest positive eigenvalue lambda_2 of L. eps in (0,1) is fixed, log is the natural logarithm, and H is the entropy.
Known facts:
- t_eps >= T, by Jensen's inequality.
- t_eps >= ((1-eps)/(2 log 2)) n log n - O(n) [1].
- (U) t_eps <= 4 gamma (log n + log(1/eps)), implied by [1]. The proof allows parallel edges: a step lowers |v - vbar|_2^2 by <v,Lv>/(2|E|) on average, so E|v(t) - vbar|_2^2 <= (1 - 1/(2 gamma))^t, and |.|_1 <= n^(1/2) |.|_2.
  This gives t_eps <= 4 gamma (log(n)/2 + log(1/eps)) + 1, and 2 gamma log n >= 1 since gamma >= (n-1)/2.
- (G) gamma <= C_eps T for n >= 3. An eigenvector z of lambda_2 has (1 - lambda_2 p)^T |z|_1 = |M^T z|_1 <= eps |z|_1, and lambda_2 p <= 1/(n-1) <= 1/2, as lambda_2 <= (n/(n-1)) min deg and n min deg <= 2|E|.
  So T log(1/(1 - lambda_2 p)) >= log(1/eps), and log(1/(1-u)) <= (2 log 2) u for 0 <= u <= 1/2 gives T >= log(1/eps) gamma/log 2, as lambda_2 p = 1/(2 gamma).

So T <= t_eps <= C_eps T log n on every graph. The question is when the factor log n is needed. Graphs on which it is needed are given in [2] and in Section 4.

**Theorem 1 (bounded degree).** With Lam = log(e Delta), T <= t_eps <= C_eps Lam^2 log^2(e Lam) T. So on connected graphs of maximum degree at most Delta, t_eps has the same order as T, with constants that depend on Delta and eps only.

**Theorem 2 (every graph).** For 0 < beta < 1 - eps/2 let t_ent(beta) be the least t with min_x E H(v^x(t)) >= beta log n, where v^x is the process started at e_x.
There are C = C(beta,eps) and n_0 = n_0(beta,eps) with max(T, t_ent(beta)) <= t_eps <= C (T + t_ent(beta)) for n >= n_0.

**Theorem 3 (simple regular graphs).** For every a > 0 there is C = C(a,eps) such that for a connected simple d-regular graph
(a) if d >= n^a, then c_eps max(T, n log n) <= t_eps <= C max(T, n log n) for n >= n_0(eps);
(b) if T >= n^(1+a), then T <= t_eps <= C T.
(c) For all connected simple regular graphs, t_eps <= C_eps (log n)^(2/3) (e + log log n)^2 (T + n log n) for n >= 3.

**Theorem 4 (parallel edges).** There are regular graphs with parallel edges on which t_eps has the order log n * max(T, n log n).

**Theorem 5 (return probabilities).** Let T_inf be the least t with max_x M^t(x,x) <= 3/(2n). Then t_eps <= C_eps T_inf on every connected graph.

## 1. A bound by the gradient of the walk

For an edge e = ij let delta_e = e_i - e_j, and kappa(t) = (1/2) max_e |M^t delta_e|_2^2. So kappa(0) = 1.
For c > 0 let R_c be the least t with kappa(t) <= n^(-c).

**Proposition 6.** Let G be a connected graph, 0 < c <= 2, 0 < eps < 1, n >= 4/eps^2, N = 1 + ceil(16/c).
If U is an integer with
rho(U) <= eps/(8N), kappa(U) <= n^(-c), U >= (c/4) log n, then t_eps <= N U.

One may take U = max(ceil(log(8N/eps)/log(1/eps)) T, R_c, ceil((c/4) log n)),
since rho(T) <= eps, rho(s+t) <= rho(s) rho(t), and kappa is non-increasing.

**Proof.** *Facts on M.* The eigenvalues of L are at most 2 d_max <= 2|E|, so 0 <= M <= 1.
Hence t -> |M^t delta_e|^2/2 is a sum of terms w_j mu_j^t with w_j, mu_j >= 0. It is non-increasing and log-convex, with value 1 at t = 0.
So it is at most n^(-ca/U) for 0 <= a <= U, and at most n^(-c) <= n^(-ca/(2U)) for U <= a <= 2U. With q = n^(-c/(2U)),

(1) kappa(a) <= q^a for 0 <= a <= 2U.

If z has sum 0, then |M^U z|_1 <= rho(U) |z|_1, as z is |z|_1/2 times a difference of two probability vectors.

*One step.* Let A be the random averaging matrix of a step, E A = M. If e is the chosen edge and g_e = <delta_e, v>, then Av = v - (1/2) g_e delta_e, so

(2) |v|^2 - E|Av|^2 = (1/2) E g_e^2 (the dissipation), and for the noise zeta = Av - Mv,
E|M^a zeta|^2 <= E|M^a(Av - v)|^2 = (1/4) E g_e^2 |M^a delta_e|^2 <= kappa(a) (|v|^2 - E|Av|^2),

because a variance is at most the second moment about any point.

*Blocks with removal.* By convexity it suffices to start from y_0 = e_x. Let Phi_k be the product of the averaging matrices of the steps in block k, ((k-1)U, kU].
Define y_k = Phi_k y_(k-1) - M^U y_(k-1). Then

(3) v(NU) = y_N + sum_(k=1..N) Phi_N ... Phi_(k+1) M^U y_(k-1).

Each Phi is an L1 contraction that fixes 1/n. The term k = 1 is 1/n plus an error of L1 norm at most |M^U e_x - 1/n|_1 <= 2 rho(U).
For k >= 1, y_k has sum 0, |y_1|_1 <= 2, and |y_(k+1)|_1 <= (1 + rho(U)) |y_k|_1.
So the terms k = 2..N have total norm at most 2(N-1) rho(U) (1 + rho(U))^N. As N rho(U) <= eps/8 <= 1/8,

(4) |v(NU) - 1/n|_1 <= |y_N|_1 + 2N rho(U) e^(1/8) <= |y_N|_1 + 0.3 eps.

*L2 bound for y_N.* Let w(s) be the vector of the process with removals: inside block k it starts at y_(k-1) and is averaged by each step, and at time kU it is set to y_k.
Put F(s) = E|w(s)|^2, taken after the removal at the times kU. Since Phi_k y_(k-1) = M^U y_(k-1) + y_k with E[y_k | y_(k-1)] = 0, the removal does not increase F.
So F is non-increasing, and the dissipation of step sigma+1 is at most F(sigma) - F(sigma+1), which also contains the loss at a removal.
Let zeta_sigma be the noise of step sigma+1. Unrolling one block, y_(k-1) = sum over sigma in [(k-2)U, (k-1)U) of M^((k-1)U-1-sigma) zeta_sigma for k >= 2.
Hence for s in [(k-1)U, kU), k >= 2, w(s) is the sum of M^(s-1-sigma) zeta_sigma over (k-2)U <= sigma < s. This uses the linearity of the steps and no term from the start.
The zeta_sigma are martingale differences, so the summands are orthogonal. All exponents are below 2U. By (1) and (2), for all U <= s <= NU,

(5) F(s) <= S(s) := sum_(0 <= sigma < s) q^(s-1-sigma) (F(sigma) - F(sigma+1)).

By definition S(s+1) = q S(s) + F(s) - F(s+1). Put Y = F + S. By (5), S >= Y/2 for s >= U, so
Y(s+1) = q S(s) + F(s) = Y(s) - (1-q) S(s) <= ((1+q)/2) Y(s).
Also S(U) <= F(0) - F(U), so Y(U) <= F(0) = 1. Hence F(NU) <= ((1+q)/2)^((N-1)U).
Write q = e^(-b) with b = c log n/(2U) <= 2. Then (1+q)/2 = e^(-b/2) cosh(b/2) <= e^(-b/2 + b^2/8) <= e^(-b/4). So
F(NU) <= e^(-b(N-1)U/4) = n^(-c(N-1)/8) <= n^(-2).

Finally E|y_N|_1 <= (n F(NU))^(1/2) <= n^(-1/2) <= eps/2. With (4), E|v(NU) - 1/n|_1 <= eps. QED

**Why L1 mixing suffices.** The part M^U y is removed by L1 contraction, at a cost rho(U), before its L2 norm matters.
What is left is noise on noise, and each block of it gains a power of n. Only a fixed number N of blocks is needed when c is fixed.

**Return probabilities.** |M^t delta_e|^2 <= 2 M^(2t)(i,i) + 2 M^(2t)(j,j), so

(6) kappa(t) <= 2 max_x M^(2t)(x,x).

**Proof of Theorem 5.** For 2t >= T_inf, |M^t e_x - 1/n|_1^2 <= n M^(2t)(x,x) - 1 <= 1/2, so rho(t) <= 2^(-1/2) and rho(jt) <= 2^(-j/2).
By (6) kappa(t) <= 3/n <= n^(-1/2) for n >= 9. Also M^t(x,x) >= (1 - Delta p)^t >= 2^(-t), so T_inf >= log_2(2n/3). Apply Proposition 6 with c = 1/2, for n >= n_0(eps).
For smaller n use (U) with gamma <= C T_inf, which follows from rho(T_inf) <= 2^(-1/2) as in (G). For n = 2 one step finishes. QED

## 2. Simple regular graphs: proof of Theorem 3(a), (b)

Now G is simple and d-regular, so |E| = nd/2, p = 1/(nd), and the walk jumps with probability pd = 1/n per step, to a uniform neighbour.

**Lemma 7.** M^t(x,x) <= (1-1/n)^t + 1/d.
*Proof.* Given that there was a jump, the last jump went to a uniform neighbour of its starting vertex. In a simple graph it hits x with probability at most 1/d. QED

**Proof of Theorem 3(a).** Let n be so large that d >= 16. For U >= (1/2) n log d, Lemma 7 and (6) give kappa(U) <= 2(1/d + 1/d) = 4/d <= d^(-1/2) <= n^(-a/2).
Proposition 6 with c = a/2 and U = max(C'T, ceil(n log n)) gives the upper bound for n >= n_0(a,eps). For smaller n use (U) and (G). The lower bound is the one of [1] and t_eps >= T. QED

**Lemma 8.** For a connected simple d-regular graph and all t >= 1, M^(2t)(x,x) <= max(2/n, (20n/t)^(1/2)).

*Proof.* Let f = M^t e_x, D = |f|_2^2 = M^(2t)(x,x), and suppose D >= 2/n. Let m = max f, attained at z. As sum f = 1, m >= D >= 2/n.
Let S = {f > m/2}. Then |S| < 2/m <= n, so S is not everything. Let Q(f) be the sum of (f_i - f_j)^2 over edges. Claim: Q(f) >= d m^3/40.
- If md >= 4, then |S| < d/2 and z has at least d/2 neighbours outside S, so Q >= (d/2)(m/2)^2 >= d m^3/8, as m <= 1.
- If md < 4, let k be the distance from z to the complement of S, and z = x_0, ..., x_k a shortest path. If k >= 2 and j = floor((k-2)/3),
the closed neighbourhoods of x_0, x_3, ..., x_(3j) are disjoint and lie in S, so (j+1)(d+1) < 2/m. Then k <= 3(j+1) + 1 < 6/(md) + 4/(md) = 10/(md).
For k = 1 the same bound holds. By Cauchy-Schwarz along the path, Q >= (m/2)^2/k >= d m^3/40.

Since M^2 <= M, one step lowers D by <f,(I - M^2)f> >= <f,(I - M)f> = Q/(nd) >= D^3/(40n).
By convexity of u^(-2), D^(-2) grows by at least 2/(40n) = 1/(20n) per step while D >= 2/n. D is non-increasing. QED

**Proof of Theorem 3(b).** We may take a <= 2. For U >= T, (6) and Lemma 8 give kappa(U) <= max(4/n, 9 n^(-a/2)) <= n^(-a/4) for large n. Proposition 6 with c = a/4 and U = C'T applies, as T >= log n. QED

**Corollary 9.** Let Lam' = max(1, log n / max(1, log d)). On connected simple d-regular graphs t_eps <= C_eps Lam' log(e Lam') (T + n log n).

*Proof.* Let n >= max(16, 4/eps^2), otherwise use (U) and (G). For d >= 16 take c = log d/(2 log n). As in the proof of Theorem 3(a), kappa(U) <= d^(-1/2) = n^(-c) for U >= (1/2) n log d. Here N is of order Lam', and U = max(C_eps log(eN) T, ceil(n log d)) is allowed in Proposition 6.
N U gives the bound, as N n log d = O(n log n). For d < 16, Lam' is of order log n, and (U) and (G) give the bound. QED

## 3. Entropy: proof of Theorems 1, 2 and 3(c)

The letters q, b, D, R, U and Phi_k are defined anew in this section. The edges of the steps are a_1, a_2, ... Phi(s,t) is the product of the averaging matrices of steps s+1..t. Write Phi e_y for the column y. X is the walk in the environment (a_1, a_2, ...):
if X_(s-1) is an end of a_s, then X_s is a fair choice of the two ends. So P(X_t = . | X_0 = x, a_1..a_t) = v^x(t), and without the environment X is the chain M.

### Step 1. Entropy lemma

Take X_0 uniform; then every X_s is uniform. Let H_a = H(X_a | X_0), h_x(t) = E H(v^x(t)), h(t) = avg_x h_x(t) = H(X_t | X_0, a_1..a_t), and
J_a = I(X_(a+1); X_1 | X_0, a_1).

**(C1)** h(t) >= sum_(0 <= a < t) J_a.
*Proof.* H_t - h(t) = sum_s I(X_t; a_s | X_0, a_(<s)). As a_s is independent of (X_0, a_(<s), X_(s-1)), each term is at most
I(X_t; a_s | X_(s-1), X_0, a_(<s)) = I(X_t; a_s | X_(s-1)) = I(X_(a+1); a_1 | X_0) with a = t-s, by the Markov property and stationarity.
This equals H_(a+1) - H(X_(a+1) | X_0, a_1) = H_(a+1) - (H(X_(a+1) | X_1) + J_a) = H_(a+1) - H_a - J_a. Sum over a; H_0 = 0. QED

Let P_y = M^a e_y, hel^2(P,Q) = sum (P^(1/2) - Q^(1/2))^2, and D_a = sum over edges ij of hel^2(P_i, P_j).
Given X_0 = z and a_1 = zj, X_1 is a fair coin, so J_a = (2/(n|E|)) sum_(ij) JS(P_i,P_j). Since JS >= hel^2/4 pointwise, **J_a >= D_a/(2n|E|)**.

**(C2)** With q = Delta/(2|E|) <= 1/2 and b = ceil(1/q): H_(a+b) - H_a <= C_* Lam b J_a, C_* absolute.
*Proof.* Pad every vertex with loops to degree Delta. A step is an attempt with probability q, and an attempt uses a uniform one of the Delta slots.
So the number k of attempts in b steps is Bin(b,q), independent of X_0, with 1 <= bq <= 3/2 and P(k) >= k^(-k)/8.
Put pi = M^b and R_z = sum_y pi(z,y) P_y = M^(a+b) e_z. Then H_(a+b) - H_a = I(X_(a+b); X_b | X_0) = avg_z sum_y pi(z,y) KL(P_y || R_z).
As P_y <= R_z/pi(z,y), KL(P_y||R_z) <= (2 + log(1/pi(z,y))) hel^2(P_y,R_z).
If k attempts led from z to y, then pi(z,y) >= P(k) Delta^(-k), so the first factor is at most g(k) = 2 + log 8 + k log(k Delta).
By convexity hel^2(P_y,R_z) <= 2 hel^2(P_y,P_z) + 2 sum_y' pi(z,y') hel^2(P_z,P_y').
Given k, each attempt uses a uniform (vertex, slot) pair, so by Cauchy-Schwarz along the path E[hel^2(P_(X_0),P_(X_b)) | k] <= k^2 * 2 D_a/(n Delta).
Hence H_(a+b) - H_a <= (4 D_a/(n Delta)) (E g(k)k^2 + E g(k) E k^2) <= C_* Lam D_a/(n Delta), and b J_a >= (2|E|/Delta) D_a/(2n|E|) = D_a/(n Delta). QED

H_a is non-decreasing. Since sum_(a<t) (H_(a+b) - H_a) = sum_(t<=a<t+b) H_a - sum_(a<b) H_a >= b (H_t - H_b), summing (C2) over a < t, with H_b <= E k log Delta + H(k) <= C Lam,

**(C3)** h(t) >= (H_t - C Lam)/(C_* Lam).

*From the average to every start.* By concavity of H and independence, h_x(t_1+t_2) >= sum_y M^(t_1)(x,y) h_y(t_2) >= h(t_2) - rho(t_1) log n.
Take rho(t_2) <= 1/8; the continuity bound for entropy, for each start and then averaged, gives H_(t_2) >= (7/8) log n - 1. Take rho(t_1) <= 1/(4 C_* Lam). Then for log n >= C Lam,

**(C4)** h_x(t_0) >= beta log n for all x, with beta = 1/(4 C_* Lam) and t_0 = t_1 + t_2 <= C_eps log(e Lam) T.

### Step 2. Light and heavy entries

Let delta = beta/2 and log n >= 4/beta. Suppose h_x(t_0) >= beta log n for all x. Let lam be the mass of v^x(t_0) on entries <= n^(-delta).
Then H <= delta log n + lam log n + 1/e, so E lam >= beta/4, for every x.
Take K independent blocks Phi_1..Phi_K of length t_0 and split the entries of each, Phi_k = Lt_k + Hv_k (light, heavy). Put Phi = Phi_K...Phi_1, R = Hv_K...Hv_1, and
Gam = Phi - R = sum_k Phi_K...Phi_(k+1) Lt_k Hv_(k-1)...Hv_1.
- Every expected column mass of R is at most (1 - beta/4)^K, by independence.
- Every entry of Gam is at most K n^(-delta): column masses of Hv are at most 1, and averaging does not raise a maximum.

So for K = ceil((4/beta) log(1/eta)): Phi = Gam + R over time K t_0, with E(column mass of R) <= eta. The same holds for any longer block: multiply Gam and R by the further averagings.

### Step 3. One round

Let U = K max(t_0, j T) with an integer j to be chosen, Phi' the product of steps 1..U, Phi'' = Gam + R that of steps U+1..2U, and y a vector independent of both. Telescoping in the other order than in Proposition 6,

Phi' y = M^U y + xi, xi = sum_(0 <= s < U) Phi(s+1,U) (A_(s+1) - M) u_s, u_s = M^s y.

Here u_s is not random given y. Apply Gam, which depends on Phi'' only, and put B_s = Gam Phi(s+1,U), which does not depend on A_(s+1).
The terms B_s (A_(s+1) - M) u_s are orthogonal: for s < s', the term s has mean 0 given all other steps, and the term s' does not contain A_(s+1).
For a probability vector w, |B_s w|^2 <= max entry * mass <= K n^(-delta). Entries are non-negative, so |B_s delta_e|^2 <= 2K n^(-delta). Hence
E|B_s(A_(s+1) - M)u_s|^2 <= (1/4) E g_e(u_s)^2 |B_s delta_e|^2 <= K n^(-delta) <u_s,(I-M)u_s> <= K n^(-delta) (|u_s|^2 - |u_(s+1)|^2), and

**(R1)** E|Gam xi|^2 <= K n^(-delta) E|y|^2.

The rest is small in L1: E|R xi|_1 <= eta E|xi|_1 <= 2 eta E|y|_1, as xi is independent of R, and |Phi'' M^U y|_1 <= rho(U)|y|_1 if y has sum 0
(for y = e_x it is 1/n plus an error of at most 2 rho(U)).
Let y^+ be Gam xi minus its mean. Its L2 norm is no larger, and as xi has sum 0 the mean part has L1 norm at most |R xi|_1.
So Phi''Phi' y = y^+ + (1/n if y = e_x) + error, with E|error|_1 <= (2 rho(U) + 4 eta) E|y|_1. Also E|y^+|_1 <= (2 + 2 rho(U) + 4 eta) in the first round, and <= (1 + 2 rho(U) + 4 eta) E|y|_1 later.

### Step 4. Iterate

Use N = ceil(8/delta) rounds from y_0 = e_x, with eta = eps/(128N), K = ceil((4/beta) log(1/eta)) and j = ceil(1/log(1/eps)).
As U >= KjT, rho(U) <= eps^(jK) <= e^(-K) <= eta^4 <= eta, so 2 rho(U) + 4 eta <= 6 eta <= eps/(16N). Later rounds contract the errors in L1, so they add up to at most N * 3 * eps/(16N) < eps/4 (all E|y_k|_1 are at most 3).
If K <= n^(delta/2), (R1) gives E|y_N|^2 <= n^(-N delta/2) <= n^(-4), so E|y_N|_1 <= n^(-3/2) <= eps/2. Hence **t_eps <= 2NU**.

**Proof of Theorem 2.** beta is a constant, so delta, N, eta, K, j are constants, t_0 = t_ent(beta), and the conditions hold for n >= n_0(beta,eps).
(h_x is non-decreasing in t.) Conversely t_eps >= T, and at t_eps the continuity bound for the entropy and its concavity give E H >= (1 - eps/2) log n - log 2. QED

**Proof of Theorem 1.** beta = 1/(4 C_* Lam), so N <= C Lam, K <= C_eps Lam log(e Lam), and j depends on eps only. As t_0 <= C_eps log(e Lam) T, U = K max(t_0, jT) <= C_eps Lam log^2(e Lam) T. So 2NU <= C_eps Lam^2 log^2(e Lam) T.
The conditions (log n >= C Lam, log n >= 4/beta, K <= n^(delta/2), n >= n_0(eps)) all hold if log n >= C_eps Lam^2 log^2(e Lam).
Otherwise log n <= C_eps Lam^2 log^2(e Lam), and (U) with gamma <= C_eps T (see (G)) gives t_eps <= C_eps T log n, which is the claim. For n = 2 one step finishes. QED

**Proof of Theorem 3(c).** If log d <= (log n)^(1/3) use Theorem 1, and otherwise Corollary 9 with Lam' <= (log n)^(2/3). QED

## 4. Parallel edges: proof of Theorem 4

**Proposition 10.** Let n be even, l = ceil(log n), and let G be K_n plus n l further parallel copies of each edge of a fixed perfect matching. G is regular of degree d = n - 1 + n l. For each fixed eps in (0,1), as n -> infinity:
(a) T <= ceil(d log(2/eps)), and n log n <= d. So max(T, n log n) = O_eps(d).
(b) t_eps >= (c_eps - o(1)) d log n with c_eps > 0. More precisely E|v(t) - 1/n|_1 >= 2(1 - 8t/(d log_2 n) - 2 n^(-1/2)) from any vertex.
(c) t_eps <= C_eps d log n.
So t_eps has exact order d log n and exceeds max(T, n log n) by a factor of order log n. By (U) and (G) no graph has a larger factor relative to T.

**Proof.** |E| = nd/2, p = 1/(nd).
(a) The edges of K_n move the walk to each other vertex with probability p. So with probability np = 1/d per step the position is replaced by a uniform vertex (possibly the same one).
The matching moves keep the uniform law. Hence |M^t e_x - 1/n|_1 <= 2(1 - 1/d)^t.
(b) Let V_P be the mass of the matched pair P and H the base 2 entropy of (V_P). Matching edges inside a pair do not change V.
An edge between P and P' keeps V_P + V_P' and changes the entropy by at most V_P + V_P'. Each pair has 2(n-2) edges to other pairs, so E H rises per step by at most 2(n-2)/|E| <= 4/d, and E H(t) <= 4t/d.
Let B be the set of pairs with V_P >= n^(-1/2), so |B| <= n^(1/2). The mass outside B is at most 2H/log_2 n. With S the union of the pairs in B, |S|/n <= 2 n^(-1/2), and
|v - 1/n|_1 >= 2(v(S) - |S|/n) >= 2(1 - 2H/log_2 n - 2 n^(-1/2)). Take expectations.
(c) lambda_2 = n, so gamma = d/2. The proof of (U) holds with parallel edges: by (2), E|v(t) - 1/n|^2 <= (1 - lambda_2/(2|E|))^t = (1 - 1/d)^t, and Cauchy-Schwarz gives t_eps <= d(log n + 2 log(1/eps)) + 1. QED

So the proofs for simple regular graphs must use that one edge carries at most the fraction 1/d of the rate of a vertex, as Lemmas 7 and 8 do.
