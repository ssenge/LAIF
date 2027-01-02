# Dispersion time of the two-dimensional torus and grid

Notation. H is either the torus (Z/N)^2 or the box {0,...,N-1}^2, n = N^2. tau_seq^o, tau_par^o: largest
number of steps of a particle in the sequential or parallel process started at o; t_seq = max_o E tau_seq^o,
t_par likewise. c, C > 0 are absolute constants that may change from line to line; n is large. [1] = arXiv:1808.09219.

## Results

**Theorem 1.** There is c > 0 such that, as n -> infinity,
P(tau_seq^o >= c n log^2 n) -> 1, for the torus with any origin o and for the box with o a corner.
Hence t_seq >= c n log^2 n for both graphs.

**Corollary 2.** For the torus and the box, t_seq and t_par are both of order n log^2 n.
Proof. tau_seq is stochastically at most tau_par ([1, Theorem 4.1]), and t_par = O(n log^2 n) ([1, Table 1]). QED

This determines the order asked for in Open Problem 1 of [1].

**Theorem 3 (where the last vacant vertices are).** Put z* = antipode of o, in centred coordinates y = x - z* below.
Let rho = ceil(n^0.3), k = floor(rho^2 / (C0 log n)), with C0 from (5). With probability at least
1 - exp(-n^0.1), all vertices that are vacant after n-k particles have settled lie in {|y|_inf <= 20 rho}.
The same proof works for every rho with C sqrt(n) log^{3/2} n <= rho^2 <= c n, with probability at least 1 - 2n^{-3}.

Idea. No shape theorem is needed. The n^{1/2+} last vacant vertices lie in one box of polynomially smaller side
than N. Each of the last k walks must reach that box, which takes order n log n steps with an
exponential tail, independently, and k is a power of n. The containment needs only the first-moment argument plus
concentration of the classical inner bound for internal DLA, because the Green function grows quadratically
around the antipode.

## 0. Chain and coordinates

P is the walk on the torus; on the box, P moves to each of the 4 neighbours with probability 1/4 and stays put
when the neighbour is missing. P is symmetric in both cases. On the box, simple random walk is the jump
chain of P, so both walks give the same sequence of clusters, path by path.
By translation o = (0,0) on the torus; on the box o = (0,0) is a corner.
Centred coordinates: y = x - (N/2, N/2) on the torus, with |y_i| <= N/2; y = x - (N-1/2, N-1/2) on the box, so
y_i is in {-1/2, -3/2, ..., -N+1/2}. Let B_r = {x : |y|_inf <= r}.

## 1. The Green function near the antipode

Let f : H -> R solve (I-P) f = n 1_o - 1, with min f = 0. (Unique, since the right side sums to 0.)

**Lemma 1.** For n large, f is a nondecreasing function of each |y_i|, and
(1) f <= 7 rho^2 on B_rho, for 1 <= rho <= N/16;
(2) f >= 12 rho^2 off B_{20 rho}, for C <= rho <= cN.

*Proof, torus.* Fourier series in y_2. Let th_j = 2 pi j/N and cosh(a_j) = 2 - cos(th_j), a_j > 0. Then
  f(y) = const + 2 y_1^2 + sum_{j=1}^{N-1} (-1)^j cos(th_j y_2) 2N cosh(a_j y_1) / (sinh(a_j) sinh(a_j N/2)),  |y_1| <= N/2.
Check: for |y_1| < N/2 the sum of the 4 neighbours minus 4f is 4 (from 2y_1^2) plus 0 (each other term is discrete
harmonic). In the row y_1 = N/2 the zero mode gives 4 - 4N, and mode j gives -4N (-1)^j cos(th_j y_2); the total is
4 - 4n 1_o, as required. The formula holds for even and odd N.
Let E(y) = f(y+e_1) - f(y) and t = y_1 + 1/2. From cosh(a(y_1+1)) - cosh(a y_1) = 2 sinh(a t) sinh(a/2),
  E = 4t + sum_j (-1)^j cos(th_j y_2) 2N sinh(a_j t) / (cosh(a_j/2) sinh(a_j N/2)),
so |E - 4t| <= 4t S_N(t) for t > 0, with S_N(t) = sum_j N sinh(a_j t) / (2t cosh(a_j/2) sinh(a_j N/2)).
S_N is increasing in t. At t = N/8, pair j with N-j. Since sinh(a/2) = sin(th/2), a_j -> th_j for fixed j, and by
concavity a_j >= 0.56 th_j for j <= N/2. For t < N/2 each term is decreasing in a. So dominated
convergence applies and S_N(N/8) -> 8 sum_{j>=1} sinh(pi j/4)/sinh(pi j) = 0.678... < 0.7. Hence for n large
(3) 1.2 t <= E(y) <= 6.8 t for 0 <= t = y_1 + 1/2 <= N/8, for every y_2.
Monotonicity: claim E >= 0 on the strip 0 <= y_1 <= N/2 - 1. There (I-P)E >= 0, because the only source, n, sits in the
last row (y+e_1 = o). By the evenness of f, E is antisymmetric about y_1 = -1/2 and about y_1 = N/2 - 1/2, so a
neighbour outside the strip carries minus the value of E at the point of the strip next to it. (For odd N the left
symmetry makes E = 0 on the row y_1 = -1/2, and the strip starts at y_1 = 1/2.) If min E = -m < 0 on the
strip, then at a minimum E >= average of the neighbours forces all neighbours to equal -m. Moving to the first row,
this contradicts the neighbour outside (value +m, or 0). So E >= 0.
By the symmetry y_1 <-> y_2 the same holds in direction 2.
The sum of t over the steps from |y_1| = s0 in {0, 1/2} to R is (R^2 - s0^2)/2. So on B_rho, (3) in both
directions gives f <= 2 * 3.4 rho^2 <= 7 rho^2. If |y|_inf = R >= 20 rho, say R = |y_1|, lower |y_2| to its
minimum and then use (3) on the steps with t <= N/8 and E >= 0 on the others. Since R <= N/2,
f >= 0.6 ((R/4 - 1)^2 - 1/4) >= 0.03 R^2 >= 12 rho^2 for R large.

*Proof, box.* The box with loops is the quotient of the torus of side M = 2N by the reflections x_i -> -1-x_i.
Lifted to that torus, f solves (I-P)f = n (sum of the 4 unit masses at (0 or -1, 0 or -1)) - 1, and M^2 = 4n. So, up to a
constant, f is the average of the four translates of the torus function f_M by (+-1/2, +-1/2) in y coordinates.
A step of f in direction 1 at t = |y_1| + 1/2 >= 1 is the average of steps of f_M at t - 1/2 >= 1/2 and t + 1/2. So it is
nonnegative, and (3) holds for it when t + 1/2 <= M/8. The rest is as before. QED

## 2. Theorem 3

Let B = B_rho, T_B the hitting time of B, G(x,z) = E_x #{0 <= s < T_B : X_s = z} for x, z off B. G is symmetric.
(5) G(x,z) <= G(z,z) <= C0 log n: G(z,z) is at most the mean number of visits to z before one fixed point b of B, which is 4
times the effective resistance between z and b (unit edges), and that is O(log n) on both graphs (classical).

**Lemma 2.** With m = n-k, k = floor(rho^2/(C0 log n)), and u(z) = m G(z,o) - E_z T_B: u(z) >= 4 rho^2 for all z off B_{20 rho}.
*Proof.* Optional stopping for f gives E_z f(X_{T_B}) = f(z) - n G(z,o) + E_z T_B. So
u(z) = f(z) - E_z f(X_{T_B}) - k G(z,o) >= 12 rho^2 - 7 rho^2 - rho^2. QED

**Proof of Theorem 3.** Let particle i follow the walk S^i from o, all independent, and let A_i be the occupied set
after i particles. Modified process: particle i also stops for ever, without occupying anything, when it hits B. Let A'_i be its
occupied set, a subset of H \ B. Then A'_i is contained in A_i. Indeed, suppose this holds for i-1 and that particle i settles at x in the
modified process. Before that it saw only sites of A'_{i-1}, hence of A_{i-1}; so in the
true process it settles at x, or x was occupied already.

Fix z off B_{20 rho}. Let
N_z = #{i <= m : S^i hits z before B},
L_z = #{i <= m : particle i settles in the modified process, and S^i hits z at or after that time and before B}.
If z is not in A'_m, nobody met z before settling (the first to do so would settle there) and nobody settled at z, so
every walk counted in N_z is counted in L_z. So N_z <= L_z on {z not in A'_m}.
Each site y is settled at most once. Hence we may construct the walks as follows: give each y off B an
independent walk W^y from y, and let the particle that settles at y continue along W^y. By the strong Markov
property the S^i are still independent walks from o. Then L_z <= L~_z = #{y off B : W^y hits z before B}.
N_z is a sum of m, and L~_z a sum of at most n, independent indicators (the two sums may depend on each other).
P_x(hit z before B) = G(x,z)/G(z,z) and sum_y G(z,y) = E_z T_B, so
  E N_z - E L~_z = u(z)/G(z,z) >= delta := 4 rho^2/(C0 log n).
Splitting at the midpoint of the means, Hoeffding's inequality gives P(z not in A_m) <= P(N_z <= L~_z) <= 2 exp(-delta^2/(2n)).
For rho = ceil(n^0.3), delta^2/n >= c n^0.2/log^2 n. For rho^2 >= C sqrt(n) log^{3/2} n with C large, the bound is at most 2n^{-4}.
Sum over the at most n points z. QED

## 3. Hitting a small box has an exponential tail on the scale n log n

**Lemma 3.** Let r = 20 ceil(n^0.3) and T = T_{B_r}. There are c, C with P_o(T > t) >= c exp(-C t/(n log n)) for all t >= 0.
*Proof.* Let P' be P restricted to H \ B_r, lambda its largest eigenvalue, and phi >= 0 an eigenvector (Perron-Frobenius), extended by 0.
Trial function h = min(1, log(|y|_inf/r)/log(R/r)) off B_r and 0 on B_r, with R = N/4. At distance j there are O(j) edges,
with increments at most 1/(j log(R/r)). So the Dirichlet form of h is at most sum_{j=r}^{R} C j/(j log(R/r))^2 <= C/log(R/r) <= C/log n.
Also ||h||^2 >= #{h = 1} >= n/2. Hence 1 - lambda <= C/(n log n).

max phi against phi(o): use the lazy walk (I+P)/2 with transition probabilities q_s, and mu = (1+lambda)/2. Choose s = C1 n with
|n q_s(x,y) - 1| <= 1/2 for all x, y (mixing of the lazy walk, classical). Then mu^s = 1 - O(1/log n).
First, mu^s max phi <= (3/2) avg phi, so max phi <= 2 avg phi.
Second, mu^s phi(o) = E_o[phi(X_s); T > s] >= avg phi/2 - 2 avg phi P_o(T <= s), all for the lazy walk.
Third, P_o(T <= s) = O(1/log n). By heat kernel bounds q_j(x,y) >= c/j for |x-y| <= C sqrt(j), r^2 <= j <= s, the lazy walk started
in B_r makes at least c r^2 log(n/r^2) >= c r^2 log n visits to B_r in s steps, on average. From o the expected number of
visits in 2s steps is at most C r^2, since q_j(o,y) <= C/n for |o-y| >= N/4 and j <= 2s. Divide.
So phi(o) >= c max phi. For the walk P itself, lambda^t phi(o) = E_o[phi(X_t); T > t] <= max phi P_o(T > t), which gives
P_o(T > t) >= c lambda^t. QED

## 4. Proof of Theorem 1

Take rho = ceil(n^0.3), k as in Theorem 3, so k >= n^0.55. Let F be the event of Theorem 3. On F every one of the
last k particles settles in B_r, r = 20 rho, so its number of P-steps is at least the hitting time T^i of B_r by S^i.
The T^i are independent and distributed as T. With t = c1 n log^2 n and c1 small, Lemma 3 gives P(T > t) >= c n^{-1/2}. So
  P(all particles use at most t steps) <= P(not F) + (1 - c n^{-1/2})^k <= o(1) + exp(-c n^{0.05}) -> 0.
On the torus this is the claim. On the box, count real moves: each P-step is a loop with conditional probability at most 1/2.
So a given particle's walk has fewer than t/4 real moves in its first t steps with probability at most exp(-t/8), and
summing over n walks gives o(1). Hence some particle makes at least t/4 moves, with probability 1 - o(1). QED

## Premises from the literature

- [1, Theorem 4.1] and the upper bound O(n log^2 n) of [1]: only for Corollary 2.
- Effective resistance O(log n) between any two points of the two-dimensional torus and box.
- Lazy walk on torus and box: uniform mixing in O(n) steps, and two-sided heat kernel bounds of order 1/j for j <= Cn (local
  central limit theorem with Gaussian tails on Z^2, projected by summing over images).
- Hoeffding's inequality, Perron-Frobenius. The method of Section 2 is the known inner-bound argument for internal DLA
  on Z^d (stopped process and comparison N against L), applied with absorption in a box at the antipode.

No shape theorem is used.

## Scope

Open: the sharp constant in t_seq ~ const * n log^2 n, whether t_par/t_seq tends to 1, and the box with an arbitrary origin (Theorem 1 covers the corner, which is enough for the maximum over origins). Theorem 3 is for at least about sqrt(n) vacant vertices, up to logarithms. The constants are not explicit, and "n large" is not quantified.

## Numerical checks (check.py)

For N = 32, 33, 64, 101, torus and box: E >= 0; E/t lies in [1.85, 6.72] for t <= N/8 (box: t + 1/2 <= M/8), inside (3); the
optional-stopping identity for u holds to solver precision. S_N(N/8) < 0.7 for 32 <= N <= 512, limit 0.678.
Simulated mean of tau_seq/(n log^2 n) for N = 16, 32, 64, 128: torus 0.120, 0.100, 0.097, 0.105; box from a corner
0.380, 0.383, 0.381, 0.371 (200, 100, 40, 8 runs). The last n^0.6 vacant sites stayed near the antipode in all runs
for N >= 64 (largest sup-distance at N = 128: 13 on the torus, 24.5 on the box). These sizes are too small to test
the constants 20 and n^0.3 of Theorem 3.
