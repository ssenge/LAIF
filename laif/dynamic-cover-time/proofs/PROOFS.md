# Cover time of a changing chain against the largest static cover time

[1] is arXiv:2102.08002.

Question ([1, Section 8]): for irreducible, reversible, lazy P_1, P_2, ... on n states with one
common stationary law, is t_cov((P_t)) = O(max_t t_cov(P_t))? Here t_cov is the expected cover time from the
worst start. Answer: no, and the loss can be of order log n, the largest possible order.

**Theorem 1.** There are absolute constants c > 0 and n_0 such that for every n >= n_0 there is a connected
simple graph G on n vertices and a fixed (non-adaptive) sequence G_1, G_2, ... of graphs on the same vertex set,
all isomorphic to G, such that the d_max-lazy walks P_t = P_DM(G_t) satisfy
t_cov((P_t)) >= c log n * max_t t_cov(P_t).

(P_DM(u,v) = 1/(2 d_max) on edges, the rest is holding. It is symmetric, so the stationary law is uniform, and
it is lazy. All G_t have the same d_max.)

**Theorem 2.** There are c > 0, n_0 such that for every n >= n_0 there is a fixed sequence of n-cycles G_t on one
vertex set such that the lazy simple walks satisfy
t_cov((P_t)) >= c (log n / sqrt(log log n)) * max_t t_cov(P_t).
So the answer is no for regular graphs and for vertex-transitive graphs as well.

**Theorem 3.** (max_t stands for the supremum over t.) Write rho((P_t)) = max_t t_cov(P_t) / max_t t_hit(P_t). For all irreducible, reversible, lazy P_t with one stationary law,
t_cov((P_t)) <= C (log n / rho) max_t t_cov(P_t). Conversely, for n >= n_0 and every 1 <= r <= (ln n)/2 there is a
fixed sequence of d_max-lazy walks on connected graphs with c r <= rho <= C r and
t_cov((P_t)) >= c (log n / r) max_t t_cov(P_t). (c, C absolute.)

**Corollary 4 (a class with answer yes).** If t_cov(P_t) >= a t_hit(P_t) log n for all t, then
t_cov((P_t)) <= (C/a) max_t t_cov(P_t).

Order of quantifiers: constants, then n, then the sequence (fixed before the walk starts), then the walk. A start
x_0 is fixed in advance and the lower bound holds from it, hence for the worst start. Upper bounds hold from
every start.

Notation: lg = log_2. "n large" means n >= an absolute constant.

---

## 1. The graph G

Let m = floor(lg(n)/2), L = 4 ceil(lg n)^2, lambda_i = lg(i+1), and for i = 1..m
ell_i = ceil(L/lambda_i), s_i = floor(n 2^(-i-2)).

* h is one vertex.
* Leg i is a path of ell_i edges from h to a vertex c_i, where c_i belongs to a clique C_i on s_i vertices.
* The body B is a clique on the b remaining vertices, and h is joined to all of B.

Different legs and B meet only in h. For n large:

* s_i >= n 2^(-i-3) >= 1, and sum s_i <= n/4, sum ell_i <= mL + m = O(log^3 n), so b >= n/2.
* deg h = b + m. Vertices of B have degree b, those of C_i at most s_i <= n/8, path vertices 2. So
  d := d_max = b + m, and n/2 <= d <= n <= 2b.
* L/lambda_i <= ell_i <= L/lambda_i + 1 <= 2L/lambda_i, ell_1 = L, and ell_i >= L/lg(m+1) >= 2(1 + ln n).

Q denotes P_DM(G). An *excursion* is the piece of the walk from a time at h to the next time at h (a holding step
at h is an excursion of length 1). Excursions are i.i.d. with mean length n, since the law is uniform (Kac).

**Lemma 1.** An excursion reaches c_i with probability q_i = 1/(2 d ell_i), and it reaches at most one leg.

Proof. The first step enters leg i with probability 1/(2d). Then the walk on the path is symmetric with holding,
so it reaches c_i before h with probability 1/ell_i. Legs meet only in h. QED

**Lemma 2.** E_x tau_h <= dLn for every x.

Proof. To cross a bridge edge from its end, when a vertices lie behind it (the end included), takes expected time
2da: apply Kac to the walk restricted to these a vertices and the far end of the edge, a + 1 states in all; the mean return time a + 1 to the far end is 1 + E/(2d), where E is the crossing time. Hence
E_{c_i} tau_h <= 2d ell_i (s_i + ell_i), and this also bounds the time from path vertices. From another vertex of
C_i the walk hits c_i with probability 1/(2d) per step, which adds 2d. From B the time is 2d. Altogether
E_x tau_h <= 2d(1 + (L)(n/8 + L)) <= dLn for n large, since ell_i <= L. QED

**Lemma 3.** Started at c_i, the walk visits all of C_i before h with probability at least 1/2.

Proof. Suppose r >= 1 vertices of C_i are unvisited. Each step from c_i goes to an unvisited one with probability
r/(2d), and starts a path excursion that reaches h before c_i with probability 1/(2 d ell_i). So in each round
between visits to c_i the two outcomes have probabilities at least r/(2d) and exactly 1/(2 d ell_i), and h comes
before a new vertex with probability at most 1/(r ell_i). From a visited vertex other than c_i, the walk finds a
new vertex or passes c_i first, so the same bound holds. Sum over r = 1..s_i - 1: failure has probability at most
(1 + ln n)/ell_i <= 1/2. QED

**Proposition 4 (static cover time).** t_cov(Q) <= 29 dLn.

Proof. Wait until h is hit, and let R be the number of excursions after that until every vertex of B has been
visited and, for every i, some single excursion has visited all of leg i. All vertices are then visited. An
excursion visits a given vertex of B with probability at least 1/(2d), and all of leg i with probability at least
q_i/2 = 1/(4 d ell_i) >= lambda_i/(8dL) (on the way to c_i it visits the whole path). For integers N, with t = N/(8dL) >= 2,

P(R > N) <= sum_i exp(-t lambda_i) + n exp(-4Lt) <= sum_{i>=1} (i+1)^(-t) + 2^(-t) <= 4 * 2^(-t),

as exp(-t lg(i+1)) = (i+1)^(-t/ln 2) and sum_{j>=2} j^(-t) <= 2^(-t) + 2^(1-t)/(t-1). Hence
E R <= 1 + 8dL(2 + int_2^oo 4 * 2^(-t) dt) <= 28 dL. R is a stopping time for the sequence of excursions, so by
Wald the expected length of the first R excursions is n E R. With Lemma 2, t_cov(Q) <= dLn + 28 dLn. QED

## 2. One phase

Let N_0 = dL/2 and T = floor(N_0 b/2) (N_0 is an integer, as 4 | L). Then T >= dLn/9 for n large.

Let Y be the Q-walk started from the **uniform** law and run for T steps. Let J be the smallest i <= m such that Y
does not visit C_i, and J = m+1 if Y visits all of them.

**Lemma 5.** E J <= C_0 for an absolute constant C_0.

Proof. *Number of excursions.* Let beta_j be the time spent in B during the j-th excursion after the first hit of
h. The first step goes to B with probability b/(2d), and then the time in B is geometric with success probability
1/(2d). So E beta_j = b and E beta_j^2 <= (b/2d) * 2(2d)^2 = 4bd. By Chebyshev

P(beta_1 + ... + beta_{N_0} <= N_0 b/2) <= 4 * 4bd N_0/(N_0 b)^2 = 16 d/(N_0 b) <= 32/N_0.

Outside this event (call it F) the N_0-th excursion is not finished within T steps, so after the first hit of h
only cliques reached by the first N_0 excursions are visited. Before the first hit of h the walk stays in the leg
or body in which it starts, so it visits at most one clique.

*Occupancy.* Let A_i be the event that one of the first N_0 excursions reaches C_i. For a set I of legs,
P(all A_i, i in I) <= prod_{i in I} P(A_i). Indeed, given that A_i fails, the excursions are still i.i.d. and
reach C_j with probability q_j/(1 - q_i) >= q_j, so by coupling P(A_j for j in I' | not A_i) >= P(A_j for j in I')
for i not in I'. This gives P(A_i | A_j for j in I') <= P(A_i), and induction on |I| finishes.
Moreover q_i <= lambda_i/(2dL) <= 1/2, and 1 - q >= 4^(-q) on [0, 1/2], so

P(not A_i) = (1 - q_i)^{N_0} >= 4^(-lambda_i/4) = (i+1)^(-1/2).

*Sum.* If J > x, then outside F all A_i with i <= x hold except for at most one index i_0. Therefore, for
1 <= x <= m,

P(J > x) <= 32/N_0 + sum_{i_0 <= x} prod_{i <= x, i != i_0} (1 - (i+1)^(-1/2)) <= 32/N_0 + x exp(1 - x/sqrt(x+1)).

So E J = sum_{x=0}^{m} P(J > x) <= 1 + 32m/N_0 + sum_{x>=1} x exp(1 - x/sqrt(x+1)) <= C_0. QED

Remarks. The correlation between legs is handled by the occupancy step, the position at the start of a phase by
giving away one clique, and the residence times in legs by counting only time in B.

## 3. Random relabelling

Let sigma_1, sigma_2, ... be independent uniform permutations of V, independent of the randomness of the walk. In
phase k, that is for times (k-1)T < t <= kT, put P_t = Q^{sigma_k}, where
Q^sigma(sigma u, sigma v) = Q(u,v): the walk on the relabelled copy sigma_k(G). Fix a start x_0. Let x_k be the
position at time (k-1)T (so x_1 = x_0) and F_{k-1} the sigma-field of everything before phase k. Let
Y^k = sigma_k^{-1}(X) during phase k.

**Lemma 6.** Given F_{k-1}, the walk Y^k is a Q-walk with uniform start. Given F_{k-1} and the whole path Y^k, and
for a set M, determined by Y^k, of vertices not visited by Y^k, the set sigma_k(M) is uniform among the subsets
of V \ {x_k} of size |M|.

Proof. sigma_k is independent of F_{k-1} and x_k is F_{k-1}-measurable, so Y^k_0 = sigma_k^{-1}(x_k) is uniform.
Given F_{k-1} and sigma_k, Y^k is a Q-walk from Y^k_0. So its law given F_{k-1}, sigma_k depends on sigma_k only
through Y^k_0, and given F_{k-1} and Y^k the permutation is uniform on {sigma : sigma(Y^k_0) = x_k}. M does not
contain Y^k_0. QED

Let J_k be the J of Y^k. By Lemmas 5 and 6, E J_k <= C_0. Put M_k = C_{J_k} if J_k <= m, and M_k empty otherwise.
Define U_0 = V \ {x_0} and U_k = U_{k-1} ∩ sigma_k(M_k). No vertex of U_k is visited up to time kT. In
particular x_{k+1} is not in U_k, so U_{k-1} is a subset of V \ {x_k} for every k >= 1.

**Proof of Theorem 1.** Let K = floor(c_1 lg n) with c_1 = min(1/16, 1/(16 C_0)). By Markov, the event
E_1 = {J_1 + ... + J_K > lg(n)/4} has probability at most 4 K C_0/lg n <= 1/4. Outside E_1 every J_k <= m, because
m + 1 > lg(n)/4.

Given F_{k-1} and Y^k with J_k <= m, |U_k| is hypergeometric with mean mu_k = |U_{k-1}| s_{J_k}/(n-1) and variance at
most mu_k. Let E_2 be the event that for some k <= K we have J_k <= m, mu_k >= sqrt(n)/4 and |U_k| < mu_k/2. By
Chebyshev and a union bound over the steps P(E_2) <= K * 16/sqrt(n) -> 0.

Outside E_1 and E_2 we get by induction
|U_k| >= (n-1) prod_{j<=k} 2^(-J_j - 4) >= (n-1) 2^(-lg(n)/4 - 4K) >= (n-1)/sqrt(n) >= sqrt(n)/2,
because s_J/(n-1) >= 2^(-J-3) and 4K <= lg(n)/4. The same product without the last factor 1/2 shows
mu_k >= sqrt(n)/4, so the induction goes through. Hence U_K is not empty with probability at least 3/4 - o(1) >= 1/2,
and then the walk has not covered V by time KT.

This probability is an average over (sigma_1, ..., sigma_K). So there are **fixed** permutations for which the walk
from x_0 has not covered V by time KT with probability at least 1/2. Fix them, and let P_t = Q for t > KT. Then
t_cov((P_t)) >= KT/2 >= K dLn/18, while every P_t has t_cov(P_t) = t_cov(Q) <= 29 dLn by Proposition 4. The ratio is
at least K/522 >= c log n. QED

The order is optimal: [1, Theorem 1.4(ii)] gives t_cov((P_t)) <= C log n max_t t_hit(P_t) <= C log n max_t t_cov(P_t). Here max_t t_cov(P_t) is of order
n^2 log^2 n.

## 4. Cycles (Theorem 2)

Q is now the lazy simple walk on the n-cycle: steps +1, -1 with probability 1/4 each, 0 with probability 1/2. It
is the d_max-lazy walk of a 2-regular graph, and t_cov(Q) = n(n-1) (twice the classical n(n-1)/2).

Let T = floor(n^2/(64 ln ln n)) and K = floor((1/6) ln n sqrt(ln ln n)). Use the random relabellings of Section 3
with these T and K. Lemma 6 holds for every Q with uniform stationary law.

*Range of one phase.* Lift the walk to S on Z and let r be its range (maximum minus minimum) within T steps. As
E exp(theta S_1) = cosh^2(theta/2) <= exp(theta^2/4), Doob gives P(max|S| >= a) <= 2 exp(-a^2/T). By Doob's L^2
inequality E max|S| <= 2 sqrt(T/2), so E r <= 2 sqrt(2T) <= 3 sqrt(T). If r <= (n-1)/2, the phase visits exactly
r + 1 vertices and misses n - 1 - r.

*Large ranges.* r > (n-1)/2 forces max|S| >= (n-1)/4, which has probability at most
2 exp(-(n-1)^2/(16T)) <= 2 (ln n)^(-3) for n large. So with probability 1 - o(1) none of the K phases has a large
range.

*Loss.* Let w_k = 1 - r_k/(n-1) be the missed fraction of V \ {x_k}. For r_k <= (n-1)/2,
-ln w_k <= (2 ln 2) r_k/(n-1) <= 1.4 r_k/(n-1). The sum over k <= K of 1.4 r_k/(n-1) has expectation at most
4.2 K sqrt(T)/(n-1) <= (4.2/48 + o(1)) ln n <= 0.1 ln n. By Markov it exceeds (ln n)/3 with probability at most
0.3.

*Survival.* Let M_k be the full missed set of phase k. Given F_{k-1} and Y^k, |U_k| is hypergeometric with mean
mu_k = |U_{k-1}| w_k. Let the bad event be: for some k <= K, mu_k >= n^(2/3)/5 and |U_k| < (1 - 1/K) mu_k. Its probability
is at most K * K^2 * 5 n^(-2/3) -> 0. Outside all bad events
|U_k| >= (n-1) n^(-1/3) (1 - 1/K)^K >= n^(2/3)/5 for n large, as (1 - 1/K)^K >= 1/4 for K >= 2. So V is not covered by
time KT with probability at least 0.7 - o(1) >= 1/2.

Fix good permutations as before. Then t_cov((P_t)) >= KT/2 >= c n^2 ln n/sqrt(ln ln n), against n(n-1). QED

## 5. Hitting and cover time both given (Theorem 3, Corollary 4)

*Upper bound.* t_cov((P_t)) <= C log n max_t t_hit(P_t) = C (log n/rho) max_t t_cov(P_t). Corollary 4 is the case
rho >= a log n: taking suprema in t_cov(P_t) >= a log n t_hit(P_t) gives rho >= a log n. It applies, for
example, to sequences of lazy simple walks on regular expanders of bounded degree, or on relabelled discrete tori of
a fixed dimension >= 3, where t_hit is of order n and t_cov of order n log n (classical).

*Construction.* Use the sequence of Theorem 1 up to time KT, and for all t > KT the d_max-lazy walk P' of the
following graph G'. Let M = ceil(e^r) + 1. Join h to a clique B' and attach M paths of L edges each at h, with
|B'| = n - 1 - ML. As r <= (ln n)/2, ML = o(n). Let d' = |B'| + M be the largest degree, so n/2 <= d' <= n.

Give each edge conductance 1/(2d'). The commute time between x and y is n times the effective resistance. So
t_hit(P') <= n * 2d' * 2L = 4 d'Ln. For two path ends u, v, E_u tau_v >= E_h tau_v = 2d'Ln - E_v tau_h, and
E_v tau_h <= 2d'L^2 by the bridge identity, so E_u tau_v >= d'Ln. Matthews' lower bound for the M path ends gives
t_cov(P') >= d'Ln (1 + 1/2 + ... + 1/(M-1)) >= d'Ln r. For the upper bound count excursions from h as in
Proposition 4: P(R > N) <= M exp(-N/(2d'L)) + n exp(-N/(2d')), so E R <= C d'L r (as L >= ln n and r >= 1), and
t_cov(P') <= C d'Ln r.

For the graph G, t_hit(Q) <= t_cov(Q) <= 29 dLn, and by the commute identity and the bridge identity
t_hit(Q) >= E_h tau_{c_1} >= 2dLn - 2dL(n/8 + L) >= dLn. Since d and d' lie in [n/2, n], max_t t_hit(P_t) is of order
n^2 L and max_t t_cov(P_t) of order r n^2 L, so rho is of order r. The lower bound KT/2 >= c log n * n^2 L of
Theorem 1 does not depend on later matrices. QED

## 6. Scope

Used from the literature: [1, Theorem 1.4] (only in the upper bounds), Kac's formula, the commute time identity, Matthews' lower bound, and in the examples after Corollary 4 the classical orders of t_hit and t_cov.

Open: the full factor log n for lazy simple walks on regular graphs, the right order for relabelled cycles and for vertex-transitive graphs, and a characterization of the classes with answer yes. In Theorem 3 the large static cover time comes from a graph used after time KT.
