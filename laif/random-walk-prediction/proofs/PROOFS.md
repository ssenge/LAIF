# Proofs

Notation. G is a connected simple graph with n >= 2 vertices and m edges, P the lazy random walk (stay with probability 1/2, otherwise move to a uniform neighbour), pi(x) = deg(x)/(2m), H = max_{x,y} E_x T_y the maximum hitting time, log the natural logarithm. Sums over t <= H run over the integers 0,...,floor(H); they have N = floor(H)+1 terms, and H < N <= H+1. For a start u and a sequence x_0, x_1, ... put

    L = sum_{t<=H} P^t(u,x_t),     S = sum_{t<=H} pi(x_t).

A predictor path satisfies x_t = x_{t+1} or x_t ~ x_{t+1}. R(x,y) is the effective resistance with unit resistances.
The ratio of (G,u,x) is L/S.

Standard facts used: P is reversible with eigenvalues in [0,1]; sum_{t>=0} (P^t(v,v) - pi(v)) = pi(v) E_pi T_v; for the lazy walk E_xT_y + E_yT_x = 4m R(x,y); the Dirichlet principle; symmetry of Green functions.

# Part A. All graphs

**Theorem 1.** For every G, every u and every sequence x (no path condition),

    L <= (1 + 2/sqrt(pi_min)) S.

So L < (1+2n) S for every graph on n vertices, and L <= (1 + 2 sqrt(2(n-1))) S for every tree.

Proof. Let q_t(v) = P^t(v,v)/pi(v) - 1. It is nonnegative and nonincreasing in t, and sum_t q_t(v) = E_pi T_v <= H. So q_t(v) <= H/(t+1). By the spectral theorem and Cauchy-Schwarz,

    P^t(u,x)/pi(x) - 1 <= sqrt(q_t(u) q_t(x)) <= H/(t+1).     (*)

Let k = 1/sqrt(pi_min). If t+1 >= H/k, then P^t(u,x_t) <= (1+k) pi(x_t) by (*), and these t contribute at most (1+k) S. There are fewer than H/k other values of t, and each contributes at most 1. Since S >= N pi_min > H pi_min, we have H/k < S/(k pi_min) = k S. Together L <= (1+2k) S. Finally 1/pi_min <= 2m <= n(n-1) < n^2, and 2m = 2(n-1) for a tree. QED

**Theorem 2.** For every n >= 5 there are a graph on n vertices, a start u and a predictor path with L >= ((n-2)/72) S. For odd n the constant is better: L >= ((n-1)/64) S.

Proof. Let first n = 2k+1 with k >= 2. Take a centre v with leaves l_1,...,l_k, a clique on k further vertices c_1,...,c_k, and the edge v c_1. Let W = 2m = k^2+k+2. The start is u = v, and the predictor is x_t = v for t < k and x_t = l_1 for t >= k.

*L is large.* Let a_t and b_t be the probabilities that the walk has not used the edge v c_1 before time t and is at v, respectively at a leaf, at time t. Each step uses this edge with probability at most 1/(2(k+1)), so a_t + b_t >= 1 - t/(2(k+1)) >= 1/2 for t <= k. Since a_{t+1} = (a_t+b_t)/2 and a_0 = 1, P^t(v,v) >= a_t >= 1/4 for t <= k. So L >= k/4, once H >= k.

*The range of H.* By symmetry E_{l_1} T_{l_2} is half of the commute time 2W*2, so H >= 2W >= k. All effective resistances are at most 1 + 1 + 2/k <= 3, so H <= 2W*3 = 6W.

*S is small.* S <= k pi(v) + (H+1) pi(l_1) = k(k+1)/W + (H+1)/W <= 1 + 6 + 1 = 8. So L/S >= k/32 = (n-1)/64.

*Even n = 2k+2, k >= 2.* Give v one more leaf and keep the rest, including the times. Now W = k^2+k+4, the walk uses the edge v c_1 with probability at most 1/(2(k+2)) per step, and L >= k/4 as before. The bounds on H are unchanged. Since k(k+2)/W <= 2, S <= 2 + 6 + 1 = 9, and L/S >= k/36 = (n-2)/72. QED

**Theorem 3.** For every n >= 8 there are a tree on n vertices, a start u and a predictor path with L >= (a/32) S, where a is the largest integer with a^2+a+2 <= n. So the factor is at least of order sqrt n.

Proof. Here a >= 2. Let k = n-2-a, so k >= a^2. Take a centre v with a leaves, a centre w with k leaves, and the edge vw. Then W = 2m = 2(a+k+1). Use u = v, x_t = v for t < a and x_t = l_1, a leaf of v, for t >= a. As before, with a in place of k, L >= a/4. All distances are at most 3, so H <= 6W, and H >= 2W >= a from two leaves of v. Also a(a+1) <= k+a <= W. So S <= a(a+1)/W + (H+1)/W <= 8. QED

# Part B. Regular graphs

For a regular graph pi = 1/n and S = N/n <= (H+1)/n for every sequence. Let R(G) be the supremum of L/S over u and predictor paths, and R*(n) the supremum of R(G) over all connected simple regular graphs with at most n vertices.

**Theorem 4 (upper bound).** Let G be a connected simple graph on n >= 2 vertices with degrees in [delta, Delta], not
necessarily regular. For every u and every sequence x_0, x_1, ... of vertices (no path condition needed),

    sum_{t<=H} P^t(u,x_t)  <=  N pi_max (1 + sqrt(2 + log n)).

So L <= (Delta/delta)(1+sqrt(2+log n)) S for graphs with degrees in [delta, Delta], and R(G) <= 1+sqrt(2+log n) for regular G.

**Theorem 5 (lower bound).** For every J >= 7 there is a connected simple cubic graph G_J with
n_J <= 6.75 * 32^J vertices and R(G_J) >= sqrt(J)/8160.

**Corollary 6.** For all n >= 2: sqrt(log n)/17000 <= R*(n) <= 1+sqrt(2+log n). So R*(n) = Theta(sqrt(log n)). For large n
the lower bound already holds for cubic graphs, and the order is the same with or without the path condition.

## Proof of Theorem 4

In this part q_t(v) = P^t(v,v) - pi(v), without the division by pi(v).

P is reversible and, by laziness, positive semidefinite on L^2(pi). Let Q = P - Pi, with Pi the projection on constants.
Then Q >= 0, Q^t = P^t - Pi for t >= 1, and for t = 0 we use I - Pi >= 0 in place of Q^0.

(a) q_t(v) >= 0 is nonincreasing in t (spectral theorem, eigenvalues in [0,1]).

(b) sum_{t>=0} q_t(v) = pi(v) E_pi T_v <= pi(v) H. The equality is the standard identity for the fundamental matrix.
With (a), (t+1) q_t(v) <= sum_{r<=t} q_r(v) <= pi(v) H. Also q_t(v) <= 1. So q_t(v) <= min(1, pi_max H/(t+1)).

(c) With f_v = 1_v/pi(v): P^t(u,x)/pi(x) - 1 = <f_u, (P^t-Pi) f_x>_pi. Cauchy-Schwarz for the semidefinite form gives
|P^t(u,x)-pi(x)| <= sqrt(pi(x)) sqrt(q_t(u)/pi(u)) sqrt(q_t(x)). There is no parity problem, since P >= 0.

(d) Cauchy-Schwarz in t, with (b):

    sum_{t<=H} |P^t(u,x_t)-pi(x_t)| <= sqrt(pi_max) (sum_t q_t(u)/pi(u))^{1/2} (sum_{t<=H} min(1, a/(t+1)))^{1/2},  a = pi_max H.

The first bracket is at most H. Since s -> min(1,a/s) is nonincreasing and a <= H+1, the second is at most
int_0^{H+1} min(1,a/s) ds = a(1+log((H+1)/a)) = a(1 + log(1/pi_max) + log(1+1/H)) <= a(2+log n), using H >= 1 and
pi_max >= 1/n. The product is at most pi_max H sqrt(2+log n) <= N pi_max sqrt(2+log n).
Add sum_t pi(x_t) <= N pi_max. Finally N pi_max <= (Delta/delta) N pi_min <= (Delta/delta) S. QED

## The cubic graph G_J

*Cap.* Vertices s,a,b,c,d, edges sa, sb, ac, ad, bc, bd, cd. Here s has degree 2 and the others degree 3.

*Capped tree.* Let T be a tree with all degrees in {1,3}. Identify each leaf of T with the vertex s of its own cap. The
result is simple, connected and cubic, and every edge of T is a bridge in it.

*The tree.* Let k_i = J+4i and V_i = 6*2^{k_i} for i = 1..J.
- Spine: a path z_1,...,z_J. Each of z_1 and z_J gets one extra leaf (for its degree).
- Arm i: a path of J edges from z_i to a vertex w_i. Each of its J-1 inner vertices gets one leaf.
- Trap i: w_i is the root of a complete binary tree of depth k_i.

All degrees are 1 or 3, and G_J is the capped tree. Let B_i be the capped binary tree at w_i. Then
|B_i| = (2^{k_i}-1)+5*2^{k_i} = V_i-1. Outside the traps there are N_0 = J+6J(J-1)+10 = 6J^2-5J+10 <= 6J^2 <= 6*2^{J+1} vertices.

Fix j and let A_j = {w_i : i >= j}, u = z_1, and D_j = the component of G - A_j containing u.

**(1) Sizes.** |D_j| <= V_j/8 and n <= (9/8) V_J = 6.75*32^J.
Proof. D_j consists of the N_0 outer vertices and the traps i < j. So
|D_j| <= 6*2^J (2 + sum_{1<=i<j} 16^i) = 6*2^J (2 - 16/15 + 16^j/15) <= 6*2^J 16^j (1/15 + (14/15)/16) = V_j/8.
Moreover n = |D_J| + |B_J|.

**(2) Hitting time.** 3n(7J-1) <= H <= 84nJ, so H+1 <= 85nJ, and H >= (7/2) J V_J.
Proof. For the lazy walk on a cubic graph, E_xT_y + E_yT_x = 2*3n*R(x,y) = 6n R(x,y). The distance from any vertex to
the spine is at most J+k_J+2 = 6J+2, so R(x,y) <= dist(x,y) <= 13J+3 <= 14J. Conversely, from z_1 to a leaf of the
binary tree of trap J there are (J-1)+J+5J = 7J-1 bridges in series. The larger of the two hitting times is at least
half the commute time. Last, 3n(7J-1) >= 3(V_J-1)(7J-1) >= (7/2)J V_J.

**(3) Harmonic measure.** Let h_j(y) = P_y(the walk hits A_j first at w_j) and h_j = h_j(u). Then J h_j >= sqrt(J)/2.
Proof. Every path from u to A_j passes z_j, so h_j = h_j(z_j). Arm j meets the rest of G only at z_j, so
h_j(z_j) = (1/J)/(1/J + C_j), where C_j is the effective conductance from z_j to {w_i : i > j} (C_J = 0).
By the Dirichlet principle C_j is at most the energy of any f with f(z_j) = 1 and f(w_i) = 0 for i > j. Let M = ceil(sqrt J).
Put f = 1 on z_i for i <= j, with their extra parts, arms and traps. Put f(z_{j+l}) = max(0,1-l/M). Let f be linear along arm
i > j down to 0 at w_i, zero in trap i > j, and constant on each cap and the edge leading to it. The spine costs at most
M/M^2 = 1/M <= 1/sqrt J. The arms cost at most sum_{l=1}^{M-1} (1-l/M)^2/J <= M/(3J) <= 1/(3 sqrt J) + 1/(3J). So
1/J + C_j <= 4/(3 sqrt J) + 4/(3J) <= 2/sqrt J, since sqrt J >= 2. Hence J h_j = 1/(1/J+C_j) >= sqrt(J)/2.

**(4) Arrival in time.** P_u(T_{w_j} <= 3 J V_j) >= h_j/3.
Proof. Let G_A(u,y) be the expected number of visits to y before T = T_{A_j}. By symmetry of P,
G_A(u,y) = G_A(y,u) <= G_A(u,u) = 6 R(u<->A_j) <= 6(j-1+J) <= 12J. By the Markov property
E_u[T; X_T = w_j] = sum_{y in D_j} G_A(u,y) h_j(y). If y is in D_j but not in arm j (inner vertices and their caps),
the walk must pass z_j before w_j, so h_j(y) <= h_j(z_j) = h_j. Arm j has 6(J-1) vertices, where h_j(y) <= 1. So by (1)

    E_u[T; X_T=w_j] <= 12J (V_j/8) h_j + 72 J^2 <= (3/2) J V_j h_j + (1/2) J V_j h_j = 2 J V_j h_j.

The second step needs 144 J <= V_j h_j. This holds as V_j >= 96*2^J, h_j >= 1/(2 sqrt J), and 3 J^{3/2} <= 2^J for J >= 7.
By Markov's inequality P_u(T > 3JV_j, X_T = w_j) <= 2h_j/3.

**(5) Holding.** P^t(w_j,w_j) >= 1/(8V_j) for all 0 <= t <= 4J|B_j|.
Proof. Write w, z, B, k, V for w_j, z_j, B_j, k_j, V_j, and let Q be the lazy walk on B in which the exit step from w
(probability 1/6) is replaced by staying. Q is symmetric and positive semidefinite (I-Q is 1/6 of the graph Laplacian of B,
whose norm is at most 6).

*Excursions.* Watch X, started at w, only while it is in B, until T_z. From w the walk steps into the arm with probability 1/6.
From there it reaches z before w with probability 1/J. So the watched process moves like Q, but at each visit to w it is
killed with probability 1/(6J), in place of part of the holding probability of Q. If T_z <= s, the watched process is
killed within its first s steps. So for integer s

    P_w(T_z <= s) <= (1/(6J)) sum_{r<s} Q^r(w,w) <= (1/(6J)) (s/|B| + Z),   Z = sum_{r>=0} (Q^r(w,w) - 1/|B|) = E_unif T_w/|B|.

*Z < 7.* E_yT_w = sum_x g(y,x), with g the Green function of Q killed at w. Here g(y,x) = 6 v(y,x), where v(y,x) is the
potential at y for unit current from x to w. In the binary tree v(y,x) is the number of tree edges shared by the paths from x and
from y to w. This stays true for vertices in caps, except that x, y in one cap add at most R(x,s) <= 2, for the 16
pairs x,y != s. An edge between depths l-1 and l has 6*2^{k-l}-1 vertices below it, so

    sum_{x,y} v(y,x) <= sum_{l=1}^k 2^l (6*2^{k-l})^2 + 32*2^k = 36*4^k(1-2^{-k}) + 32*2^k <= 36*4^k = V^2.

So Z <= 6 V^2/|B|^2 = 6 V^2/(V-1)^2 < 7.

*Conclusion.* With s = 2J|B| and J >= 7: P_w(T_z <= s) <= (2J+7)/(6J) <= 1/2. Let U be the component of G - z containing w.
Then |U| = |B|+6(J-1) <= 2V, and P_w(X_s in U) >= 1/2. By symmetry and Cauchy-Schwarz
P^{2s}(w,w) = sum_y P^s(w,y)^2 >= P_w(X_s in U)^2/|U| >= 1/(8V). Since P^t(w,w) is nonincreasing, this holds for all t <= 2s.

## Proof of Theorem 5

Let I_j = [3JV_j, (7/2)JV_j]. It contains at least JV_j/2 integers. Since V_j >= 8, (7/2)JV_j <= 4J(V_j-1) = 4J|B_j|.
For t in I_j, decompose at T_{w_j} and use that P^r(w_j,w_j) is nonincreasing in r, then (4) and (5):

    P^t(u,w_j) >= P_u(T_{w_j} <= t) P^t(w_j,w_j) >= h_j/(24 V_j).

The predictor stays at w_1 up to the end of I_1, and is at w_j during I_j. Between I_j and I_{j+1} there are
at least 48JV_j - (7/2)JV_j - 1 steps, more than dist(w_j,w_{j+1}) = 2J+1, so it can walk there. (It may even start at x_0 = u, since
3JV_1 > 2J.) All windows lie in [0,H] by (2). By (3)

    sum_{t<=H} P^t(u,x_t) >= sum_{j=1}^J (J V_j/2) h_j/(24V_j) = sum_j J h_j/48 >= J^{3/2}/96.

By (2), (H+1)/n <= 85J. So R(G_J) >= J^{3/2}/(96*85 J) = sqrt(J)/8160. QED

**Proof of the corollary.** The upper bound is Theorem 4. For the lower bound, averaging over constant predictors gives
R(G) >= 1 for every G, and R*(n) is over a nonempty class for n >= 2. This suffices if n < 6.75*32^7, where log n < 27.
Otherwise let x = log_32(n/6.75) >= 7 and J = floor(x) >= (7/8)x. Since x/log n increases in n and is at least 0.267 at
x = 7, J >= 0.233 log n, and sqrt(0.233)/8160 > 1/17000. QED

