# Mean entropy of a walk when the rates go up

## Setting and results

V is a finite set, n = |V| >= 2. Symmetric rates l(x,y) = l(y,x) >= 0 (x != y) give (Lf)(x) = sum_y l(x,y)(f(x)-f(y)) and P_t = e^{-tL}, the transition
matrix of the walk Z. P_t is symmetric, positive semidefinite and doubly stochastic. A second set l'(x,y) >= l(x,y) for all pairs gives L', P'_t and the
walk X. Rates 0 are allowed, so edges may also be added. All walks start uniformly, so they are stationary and reversible. Logarithms are natural, 0 log 0 = 0.
For a doubly stochastic A put Ent(A) = -(1/n) sum_{x,y} A(x,y) log A(x,y), and let

  H(t) = Ent(P_t),   H'(t) = Ent(P'_t)   (a prime never means a derivative).

The graph of l' has an edge where l' > 0. Further theta is an independent Exp(1) time,

  U = (1+L)^{-1} = int_0^inf e^{-t} P_t dt,   U' = (1+L')^{-1},   u_x = U'(x,x),

and for x,z in one component of l'

  d(x,z) = -log( U'(x,z) / sqrt(u_x u_z) ).                                                   (D)

**Theorem 1 (outerplanar graphs and products).** Let l' be a Cartesian product of rates l'_i on V_i, i = 1..k (k = 1 allowed): l'(x,y) = l'_i(x_i,y_i) if x,y differ in
coordinate i only, and 0 otherwise. Let the graph of every l'_i be outerplanar, with any weights, or let l'_i be constant on all pairs of V_i. Let l <= l' be
arbitrary; l need not be a product. Then H'(t) >= H(t)/3.6 for every t > 0.
For k = 1 and l' outerplanar also Ent(U) <= Ent(U'): at an independent exponential time (of any mean, by scaling) the mean entropy is monotone.

Outerplanar graphs are for example forests, cycles, cactus graphs and polygon triangulations. Products include boxes in Z^k, tori, hypercubes and Hamming graphs with product
rates, and l may live on any subgraph, for example a percolation subgraph.

**Theorem 2 (general form).** Let D >= 1 and suppose d <= rho <= D d for some rho = sum_S a_S |1_S(x)-1_S(z)|, a_S >= 0 (a cut metric; on each component of l' separately),
where d is formed with the rates t l'. Then H'(t) >= H(t)/(1+2.6 D). The same holds for products if every factor has distortion at most D. In particular, if every block
(maximal 2-connected piece) of the graph of l' has at most k vertices, then H'(t) >= c H(t)/(1+log k) with c > 0 universal, and the same holds for products of such graphs.

**Theorem 3 (all graphs, size).** For all n >= 2, l <= l', t > 0: H'(t) >= H(t) / (1444 + 235 sqrt(log n)).

**Theorem 4 (all graphs, local entropy).** Let K*(t) = max_x Ent(P'_t(x,.)), the largest entropy of the law at time t over the starts. For all l <= l', t > 0:
H'(t) >= H(t) / (256 + 1232 K*(t)). If l' is vertex-transitive, then K* = H', so H(t) <= 256 H'(t) + 1232 H'(t)^2.

**Theorem 5 (abelian Cayley graphs).** Let V = G be a finite abelian group, g_1..g_d nonzero elements, p_1..p_d > 0, and
  l'(x,y) = sum_i p_i ( 1[y-x = g_i] + 1[y-x = -g_i] ).                                            (C)
Every invariant l' has this form (an involution g with rate r gets p = r/2). Let l <= l' be arbitrary; l need not be invariant. For all t > 0:
 (a) H(t) <= H'(t) + 1.5 d.
 (b) If the generators are dissociated, that is, sum e_i g_i = 0 with all e_i in {-1,0,1} forces e = 0, then H'(t) >= H(t)/10.
 (c) If t p_i >= 1/4 for all i, then H(t) <= (1 + 4 log(4+r)) H'(t) with r = 2(p_1+..+p_d)/min_i p_i. For equal rates r = 2d, so the factor is at least c/log(2+d).
Independent generators are dissociated; {1,2,4,..,2^{d-1}} in Z_n, n >= 2^d, is dissociated and, for d >= 2, not independent.

**Theorem 6 (lamplighters over any base graph).** Let B be a finite graph with maximal degree D >= 1 and symmetric weights m(v,w) on its edges,
F a finite set, q = |F| >= 2, V = F^B x B. Let l' have the moves (f,v) -> (f,w) at rate m(v,w), and (f,v) -> (f with f(v) replaced by b, v) at rate
sigma/q for each b in F, b != f(v). Suppose sum_w m(v,w) <= a sigma for all v. Then for every l <= l' and t > 0
  H(t) <= 22 (1+a) ( 1 + (log D + 2.07)/log q ) H'(t).
So the factor is universal for a <= 1 and bounded D, whatever the base graph and its size.

**Example 7.** Ent(U) can decrease for general graphs. Take the complete bipartite graph on A, B with |A| = |B| = 200 and rate 0.3/200 per edge, a vertex y joined to A and a
vertex z joined to B with rate 0.1 per edge. Raising the rate of yz from 0 to 1000 lowers Ent(U) from 2.306040 to 2.294809 (numerical, sim/example.py).
At a fixed time the mean entropy can decrease already for trees: two centres joined by an edge, with 4 leaves of rate 1272.526 and 101 leaves of rate 0.102875.
Raising the rate of the centre edge from 12.98687 to 719.20471 lowers H(1) from 0.921418 to 0.917194 (numerical, sim/example.py).

# Part I. Proofs of Theorems 1 and 2

## I.1 Three lemmas

**Lemma 1 (cuts).** For S in V let p_S = P(exactly one of Z_0, Z_1 is in S), p'_S the same for X, and r_S, r'_S the same at time theta. Then
r_S <= r'_S and p_S <= 1.3 p'_S.
*Proof.* With f = 1_S, p_S = (2/n)<f,(1-P_1)f> and r_S = (2/n)<f,(1-U)f>. L <= L' as quadratic forms, and inversion is operator
monotone decreasing, so U >= U' and r_S <= r'_S. For a >= 0, a/(1+a) <= 1-e^{-a} since e^a >= 1+a, hence r'_S <= p'_S. Also
1-e^{-a} <= 1.3 a/(1+a): this says F(a) = 0.3a - 1 + (1+a)e^{-a} >= 0. F(0) = 0, F' = 0.3 - a e^{-a}. F rises, then falls, then
rises, so its minimum over a >= 0 is 0 or the value at the larger root b of b e^{-b} = 0.3, where F(b) = 0.3(b+1/b) - 0.7. This is
>= 0 iff b+1/b >= 7/3, which holds for b >= 1.768. At 1.768 the function a e^{-a}, decreasing for a > 1, is > 0.3017 > 0.3, so b > 1.768.
Hence p_S <= 1.3 r_S <= 1.3 r'_S <= 1.3 p'_S. []

**Lemma 2 (crossing).** Let the graph of l' be connected and outerplanar, its vertices placed on a circle such that all
edges can be drawn in the disc without crossing (every outerplanar graph has such a drawing: take the order of first visits on a walk around the outer face). For distinct i,j,k,m in this cyclic order,
U'(i,k) U'(j,m) <= U'(i,m) U'(j,k) and U'(i,k) U'(j,m) <= U'(i,j) U'(k,m).
*Proof.* All entries are positive. Let c = U'(j,k)/U'(j,m) and f = U'(.,k) - c U'(.,m), so (1+L')f = delta_k - c delta_m and f(j) = 0.
Suppose f(i) > 0. Let C be the component of {f > 0} containing i. If k were not in C, then (1+L')f <= 0 on C; at a maximum point v
of f on C all neighbours have values <= f(v) (outside C they are <= 0), so (1+L')f(v) >= f(v) > 0, a contradiction. So a path
from i to k runs in {f > 0}. Let C* be the component of {f <= 0} containing j. If m were not in C*, then (1+L')f >= 0 on C*.
At a minimum point v of f on C* we have f(v) <= f(j) = 0 and all neighbours have values >= f(v) (outside C* they are > 0), so
0 <= f(v) + sum_w l'(v,w)(f(v)-f(w)) <= 0. Hence f(v) = 0 and f = 0 at all neighbours of v, which thus are in C* and again
minimum points. By connectedness C* is the whole graph, which contains m, a contradiction. So a path from j to m runs in {f <= 0}.
The two paths are disjoint, but i,k separate j,m on the circle, so they must cross in the disc. This is impossible in
a plane drawing. So f(i) <= 0, which is the first inequality. The second is the first for the cyclic order (j,k,m,i), by symmetry of U'. []

**Lemma 3 (d is a cut metric).** In the setting of Lemma 2, d = sum_S a_S |1_S(x)-1_S(z)| with a_S >= 0 over arcs S of the circle.
*Proof.* d is symmetric with d(x,x) = 0. U'(x,z) = P_x(X hits z before theta) u_z and the strong Markov property give
U'(x,z) u_y >= U'(x,y) U'(y,z), which is the triangle inequality for d (so d >= 0). Number the vertices 0..n-1 in circular
order, indices mod n. For two different gaps (i,i+1), (j,j+1) of the circle let S be the arc {i+1,..,j} and
  a_S = (1/2)[ d(i,j) + d(i+1,j+1) - d(i,j+1) - d(i+1,j) ],
which is symmetric in the two gaps. If i,i+1,j,j+1 are distinct, a_S >= 0 is the logarithm of Lemma 2, since the pairs {i,j}, {i+1,j+1} cross
and the u-terms cancel. If j = i+1, or i = j+1, it is the triangle inequality. Let x < z. The arcs separating x and z are given by one gap
i in [x,z) and one gap j outside, j in [z,x+n). The double sum of the second differences telescopes:
  sum a_S = (1/2)[ d(x,z) - d(x,x+n) - d(z,z) + d(z,x+n) ] = (1/2)[ d(x,z) + d(z,x) ] = d(x,z). []

(The cut decomposition of a metric with these inequalities, a Kalmanson metric, is classical.)

If the graph of l' is not connected, apply Lemmas 2 and 3 in each component. X and Z never leave a component, and all sums below are
over pairs in one component; the cuts S are then subsets of one component.

**Constant rates.** If l' = q > 0 on all pairs of V (for q = 0 all components are single points and d = 0), U' has one value off the diagonal and one on it, so d = b 1_{x != z}, and
d = (b/2) sum_v |1_{v}(x)-1_{v}(z)| is a cut metric.

## I.2 Exponential times

By Gibbs' inequality row by row, Ent(U) <= -(1/n) sum_{x,z} U(x,z) log U'(x,z); this is finite since l <= l'. By (D),
-log U'(x,z) = (1/2) log(1/u_x) + (1/2) log(1/u_z) + d(x,z), and by Lemma 3 and Lemma 1, as both marginals are uniform,

  -(1/n) sum U log U' = (1/n) sum_x log(1/u_x) + sum_S a_S r_S <= (1/n) sum_x log(1/u_x) + sum_S a_S r'_S = Ent(U'). []

## I.3 From exponential to fixed time

**Lemma 4.** For every l' (no condition on the graph), (1/n) sum_z log(1/u_z) <= H'(1) and E d(X_0,X_1) <= 2 H'(1), where (X_0,X_1) are the positions of X at times 0 and 1.
*Proof.* Since 1/(1+a) >= e^{-a}, the spectral theorem gives u_z >= P'_1(z,z). Positivity of P'_1 gives -log P'_1(x,z) >= (1/2)(-log P'_1(x,x) - log P'_1(z,z)); averaging
under (X_0,X_1), (1/n) sum_z -log P'_1(z,z) <= H'(1). This is the first claim. As 1-g <= -log g, also P(X_1 != X_0) <= H'(1). For x != z,
  U'(x,z) >= int_0^inf e^{-1-s} P'_{1+s}(x,z) ds >= e^{-1} P'_1(x,z) int_0^inf e^{-s} P'_s(z,z) ds = e^{-1} P'_1(x,z) u_z,
so d(x,z) <= 1 - log P'_1(x,z) + (1/2) log u_x - (1/2) log u_z, and d(x,x) = 0. Since -log P'_1(x,x) + (1/2) log u_x - (1/2) log u_x >= 0 and both marginals of (X_0,X_1) are uniform,
  E d(X_0,X_1) <= P(X_1 != X_0) + H'(1) <= 2 H'(1). []

## I.4 Conclusion

Replace l, l' by tl, tl' and take t = 1. Let U'_i = (1+L'_i)^{-1} on V_i, and A(x,z) = prod_i U'_i(x_i,z_i), a doubly stochastic matrix; for k = 1, A = U'. Let u^i and d_i be as in
(D) for l'_i, and d_i <= rho_i <= D d_i with rho_i a cut metric. In Theorem 1, D = 1 by Lemma 3 and the remark on constant rates. Then

  -log A(x,z) = sum_i [ (1/2) log(1/u^i_{x_i}) + (1/2) log(1/u^i_{z_i}) + d_i(x_i,z_i) ].

rho(x,z) = sum_i rho_i(x_i,z_i) is a nonnegative combination of cuts of V (the cut S of V_i becomes {x : x_i in S}), so Lemma 1, applied on V
to L <= L', gives E rho(Z_0,Z_1) <= 1.3 E rho(X_0,X_1). Let B = sum_i |V_i|^{-1} sum_v log(1/u^i_v). By Gibbs' inequality, with uniform marginals,

  H(1) <= E[-log A(Z_0,Z_1)] <= B + E rho(Z_0,Z_1) <= B + 1.3 D sum_i E d_i(X_0^i,X_1^i).

X has independent coordinates X^i, which are walks with rates l'_i, so Lemma 4 for each of them gives H(1) <= (1+2.6 D) sum_i H'_i(1) = (1+2.6 D) H'(1). []

*Small blocks.* If y separates x from z, then U'(x,z) u_y = U'(x,y) U'(y,z) by the strong Markov property, so d(x,z) = d(x,y)+d(y,z).
Hence d(x,z) is the sum of the d-lengths of the pieces that the blocks between x and z contribute. Each block B has at most k points, so d on B
lies within a factor O(1+log k) of a cut metric rho_B (Bourgain's embedding theorem). A cut of B extends to V: every vertex v outside B goes to
the side of the vertex of B through which v is reached. The sum of the extended rho_B is a cut metric rho with d <= rho <= O(1+log k) d. Apply the first part of Theorem 2. []

# Part II. Proof of Theorem 3

## II.1 Standard facts

**F1.** If A, B, K are doubly stochastic then Ent(AKB) >= Ent(K); Ent is concave. *Proof.* Entropy is concave. Rows of AK are
mixtures of rows of K with weights A(x,.), and the columns of A sum to 1, so Ent(AK) >= Ent(K). Ent(KB) >= Ent(K) is the
same for transposes. []

**F2.** H(t) is nondecreasing, concave, H(0) = 0. So H(at) <= a H(t) for a >= 1, and the derivative at s is <= H(s)/s.
*Proof.* Monotone by F1. H(u+e)-H(u) = H(Z_{u+e}|Z_0) - H(Z_{u+e}|Z_e,Z_0) = H(Z_e|Z_0) - H(Z_e|Z_0,Z_{u+e}), and the last
entropy is nondecreasing in u by the Markov property. []

**F3.** For Q = P'_s and y,z in one component of l' put J(y,z) = sum_x (Q(x,y)-Q(x,z)) log(Q(x,y)/Q(x,z)). Then
D := dH'/ds (s) = (1/2n) sum_{y,z} l'(y,z) J(y,z). (Differentiate and symmetrize.) As J >= 0,

  D_L := (1/2n) sum_{y,z} l(y,z) J(y,z) <= D <= H'(s)/s.     (1)

This is where the edge-by-edge order enters.

**F4.** For S in V let sigma be the hitting time of S and theta an independent Exp(1) time. Then
(1/n) sum_x P_x(sigma <= theta) = (1/n) min{ <f,(1+L)f> : f = 1 on S }, so it is nondecreasing in the rates.
*Proof.* u(x) = E_x e^{-sigma} is the minimizer: (1+L)u = 0 off S and u = 1 on S. So <u,(1+L)u> = sum_S (1+L)u
= <1,(1+L)u> = <1,u>. []
Since P(theta >= 1) = 1/e and, by stationarity, P'(sigma <= theta) <= sum_{k>=0} e^{-k} P'(hit S in [k,k+1]),

  P(Z hits S in [0,1]) <= (e^2/(e-1)) P'(X hits S in [0,1]) <= 4.31 P'(X hits S in [0,1]).   (2)

**F5.** Let q_x = 1-P_1(x,x), q'_x = 1-P'_1(x,x). Then q_x <= 3.72 q'_x for every x, and with h(q) the binary entropy
H'_x := entropy of P'_1(x,.) >= max( h(q'_x), q'_x/2 ), and h(q_x) <= 10.4 H'_x.
*Proof.* (1+L)^{-1}(x,x) is nonincreasing in the rates (operator monotonicity of the inverse). u -> 1-P_u(x,x) is
nondecreasing and concave, as P_u(x,x) is a positive mixture of e^{-u lambda}. So q_x/e <= 1-(1+L)^{-1}(x,x)
<= 1-(1+L')^{-1}(x,x) <= q'_x int_0^inf e^{-u} max(1,u) du = (1+1/e) q'_x, and e+1 < 3.72. Grouping gives H'_x >= h(q'_x).
Positivity gives P'_1(x,y) <= sqrt(P'_1(x,x)) for all y, so H'_x >= (1/2) log(1/(1-q'_x)) >= q'_x/2. If 3.72 q'_x <= 1/2
then h(q_x) <= h(3.72 q'_x) <= 3.72 h(q'_x). Otherwise q'_x > 0.134 and h(q_x) <= log 2 <= 10.4 q'_x/2. []

## II.2 The coding argument

Scale the rates so that t = 1.

Fix s >= 1, T = 1+s, Q = P'_s. Z is the L-walk on [0,1], X the L'-walk.

**3.1 Two functions of Q.** phi_y = sqrt(Q(y,.)) is a unit vector of R^V, and |phi_y-phi_z|^2 <= J(y,z)/4, because
(a-b)log(a/b) >= 4(sqrt a - sqrt b)^2. Let h_y be the least a >= 0 with Q(y,S_y) >= 15/16 for S_y = {w : Q(y,w) >= e^{-a}}.
Then |S_y| <= e^{h_y}. By minimality, Q(y,{w : Q(y,w) <= e^{-m}}) > 1/16 for all 0 <= m <= h_y.

**3.2 Counting.** (i) #{z : |phi_y-phi_z| <= 1} <= 16 e^{h_y}. (ii) #{z : J(y,z) <= j} <= e^{h_y+2j+1}.
*Proof.* (i) sum_w sqrt(Q(y,w)Q(z,w)) >= 1/2, and the part off S_y is <= 1/4, so Q(z,S_y) >= 1/16. Since the columns of Q sum
to 1, sum_z Q(z,S_y) = |S_y| <= e^{h_y}. (ii) KL(Q(y,.)||Q(z,.)) <= j. With b = Q(z,S_y), data processing gives
(15/16) log(1/b) <= j + log 2, so b >= e^{-2j-1}. Sum over z again. []

**3.3 A cost with a Kraft inequality.** From y allow two kinds of steps: type 1 to any z with |phi_y-phi_z| <= 1, at cost h_y+4;
type 2 to any z in the l'-component of y with J(y,z) >= 1, at cost h_y+2J(y,z)+4. Let c(y,z) be the least total cost of a chain
of steps from y to z. By 3.2, sum over one step of e^{-2 cost} is at most
16 e^{-8} + sum_{j>=1} e^{-2h_y-4(j-1)-8} e^{h_y+2j+1} <= 16e^{-8} + e^{-5}/(1-e^{-2}) < 0.02
(j = ceil J). Summing over nonempty chains gives sum_{z != y} e^{-2c(y,z)} <= 1 for every y.

**3.4 The walk gives a chain.** Let tau_0 = 0, and let tau_{i+1} be the first u > tau_i with |phi(Z_u)-phi(Z_{tau_i})| >= 1/2.
Let N be the number of these times in (0,1], M = max_{u<=1} h_{Z_u}, and B = sum of J(Z_{u-},Z_u) over the jumps of Z in [0,1]
with |phi(Z_{u-})-phi(Z_u)| > 1/2. For those jumps J >= 1. From Z_{tau_i} go to Z_{tau_{i+1}} by one type 1 step if the jump
at tau_{i+1} has |.| <= 1/2, otherwise by a type 1 step to Z_{tau_{i+1}-} and a type 2 step. End with a type 1 step to Z_1. So
  c(Z_0,Z_1) <= (2N+1)(M+4) + 2B.     (3)

**3.5 E N <= 25 D_L and E B <= 2 D_L.** The second holds as the jump intensity is (1/n) l(y,z). For the first, let
A_u = phi(Z_u)-phi(Z_0)+int_0^u (L phi)(Z_r)dr, a square integrable martingale with
E|A_1|^2 = (1/n) sum_{y,z} l(y,z)|phi_y-phi_z|^2 <= D_L/2. Let A^ be the same for the reversed walk Z^_u = Z_{(1-u)-}, which has the
same law. For a < b the integrals cancel and
  phi(Z_b)-phi(Z_a) = (1/2)[ (A_b-A_a) - (A^_{(1-a)-} - A^_{(1-b)-}) ].
(This is the Lyons-Zheng decomposition; here it is just the two definitions.) So on each interval [tau_i,tau_{i+1}] one of the two
martingales moves by at least 1/2. Mark greedily the times at which A has moved by at least 1/5 since the last mark. If no mark
lies in (tau_i,tau_{i+1}], A moves by at most 2/5 there. So the intervals on which A moves by >= 1/2 contain distinct marks.
The expected number of marks is at most 25 E|A_1|^2 by optional stopping and orthogonality of increments. The same holds for A^
(with [1-b,1-a) and left limits). In total E N <= 50 D_L/2. []

**3.6 E (M-m_0)^+ <= 138 H'(T), m_0 = log 32.** Let S_m = {y : h_y >= m}. Claim: for every x,
P_x(X hits S_m in [0,1]) <= 32 P_x( P'_T(x,X_T) <= 32 e^{-m} ). Let sigma be the hitting time and r its probability. For y in S_m
and |F| <= e^m/32, 3.1 gives Q(y,F) <= 15/16+1/32 = 31/32. The same bound holds for Q(y,.)A with A doubly stochastic: Q(y,.)A(F)
is the integral of a function f with 0 <= f <= 1 and sum f = |F|, and the maximum of such linear functionals of Q(y,.) is at most
15/16 + e^{-m} sum f <= 31/32, by splitting V into {Q(y,.) > e^{-m}}, of mass < 15/16, and the rest. As T-sigma >= s, the strong Markov
property gives P'_T(x,F) <= 1-r/32. Take F = {w : P'_T(x,w) > 32 e^{-m}}, which has fewer than e^m/32 points. This is the claim.
Average over x, use (2), and integrate over m >= m_0:
E(M-m_0)^+ <= 4.31 * 32 * int_0^inf P(-log P'_T(X_0,X_T) >= v) dv <= 138 H'(T). []

**3.7 Conclusion.** Let q_x = P_x(Z_1 != x), and let pi_x be the law of Z_1 from x given Z_1 != x. Then
H(1) = (1/n) sum_x [h(q_x) + q_x Ent(pi_x)], with Ent(pi_x) the entropy of pi_x. By F5 the first part is <= 10.4 H'(1), and
(1/n) sum q_x <= 3.72*2 H'(1) = 7.44 H'(1).

Put R = 2 log n and v = -log pi_x(Z_1). The points with pi_x < n^{-2} contribute at most 2 log n / n < 1 to Ent(pi_x). By 3.3,
pi_x(v > 2c+r) <= e^{-r}, so E_pi (v-2c)^+ <= 1. Hence Ent(pi_x) <= 2 + E_pi min(2c,R). By (3), with M <= m_0+M^+, M^+ = (M-m_0)^+,
  2c <= 15 + 2M^+ + 29.9 N + 4 N M^+ + 4B   (rounded: 14.94 and 29.88 suffice),
and min(4NM^+,R) <= sqrt(4R N M^+), whose mean is <= sqrt(4R E N E M^+) by Cauchy-Schwarz. With 3.5, 3.6 and (1),

  H(1) <= [10.4 + 16.94*7.44] H'(1) + 276 H'(T) + (747+8) D_L + sqrt( 27600 log n D_L H'(T) )
       <= 137 H'(1) + 276 H'(T) + 755 D_L + 167 sqrt( log n D_L H'(T) ).     (4)

Since D_L <= H'(s)/s <= H'(T)/s and H'(1) <= H'(T), this bounds H(1) by H'(T) for every s >= 1. For s = 1 use
H'(2) <= 2H'(1) and D_L <= H'(1): H(1) <= (137+552+755+sqrt(55200 log n)) H'(1) <= (1444+235 sqrt(log n)) H'(1). []

**Remark (the order of the quadratic forms is not enough).** Let L = I - (1/n)11^T (complete graph, total rate about 1) and L' =
L_G/gap(G) for a 3-regular expander G on n vertices. Then L' >= L as quadratic forms, H(1) >= (1-1/e) log n - O(1), and
H'(1) = O(1), as at most O(1) jumps with 3 choices each happen on average. So a proof of a universal factor must use
the order edge by edge, as F3 does. This is no counterexample to a universal factor, since l' >= l fails.


# Part III. Proof of Theorem 4

Write Q = P'_1, phi_y, J(y,z), h_y, S_y as in II.2 (3.1) with s = 1, and D_L as in F3 with s = 1, so D_L <= H'(1).

## III.1 Two lemmas

**Lemma 5 (exit).** P(Z_1 != Z_0) <= 1.3 P(X_1 != X_0) <= 1.3 H'(1).
*Proof.* 2P(Z_1 != Z_0) = sum_v P(exactly one of Z_0, Z_1 is v). Apply Lemma 1 to each term. The second inequality is in the proof of Lemma 4. []

By Markov's inequality for -log Q(y,.) under Q(y,.), h_y <= 16 Ent(Q(y,.)) <= 16 K*(1).

**Lemma 6 (cost of a step).** Let y != z be in one component of l'.
 (i) If |phi_y-phi_z| <= 1 then d(y,z) <= h_y + h_z/2 + 4.88.
 (ii) Always d(y,z) <= h_y + h_z/2 + 2J(y,z) + 3.11.
*Proof.* P'_2(y,z) = sum_w Q(y,w)Q(z,w) >= e^{-h_y} Q(z,S_y). By 3.2, Q(z,S_y) >= 1/16 in case (i), and Q(z,S_y) >= e^{-2J-1} always. Next,
U'(y,z) >= int_2^inf e^{-r} P'_r(y,z) dr >= e^{-2} P'_2(y,z) int_0^inf e^{-r} P'_r(z,z) dr = e^{-2} P'_2(y,z) u_z.
As u_y <= 1, d(y,z) <= 2 - log P'_2(y,z) + (1/2) log(1/u_z). Finally r -> P'_r(z,z) is nonincreasing, so
u_z >= (1-e^{-2}) P'_2(z,z) >= (1-e^{-2}) sum_{w in S_z} Q(z,w)^2 >= (1-e^{-2})(15/16) e^{-h_z} > 0.81 e^{-h_z}, and (1/2) log(1/u_z) <= h_z/2 + 0.106.
Sum up: 2 + log 16 + 0.106 < 4.88 and 2 + 1 + 0.106 < 3.11. []

## III.2 Conclusion

Use the chain of 3.4 from Z_0 to Z_1 with s = 1: at most 2N+1 steps, each either with |phi_y-phi_z| <= 1 or a jump counted in B. d satisfies the triangle inequality (proof of
Lemma 3, valid for every l'), and d(Z_0,Z_1) = 0 if Z_1 = Z_0. With h* = max_y h_y, Lemma 6 gives d(Z_0,Z_1) <= (2N+1)(1.5 h* + 4.88) + 2B on {Z_1 != Z_0}. By 3.5, E N <= 25 D_L
and E B <= 2 D_L, so by Lemma 5 and D_L <= H'(1)
  E d(Z_0,Z_1) <= (24 K* + 4.88)(1.3 + 50) H'(1) + 4 H'(1) <= (254.4 + 1231.2 K*) H'(1).
As in Part I with the matrix U', H(1) <= (1/n) sum_z log(1/u_z) + E d(Z_0,Z_1) <= (256 + 1232 K*) H'(1), by Lemma 4. []

# Part IV. Proof of Theorem 5

Add to the displacement of Z an independent copy of the displacement of X. This cannot lower the entropy, and the sum costs H'(t) plus the mutual information between signal and
sum. That information is bounded in Z^d before projecting to G, where the noise has independent coordinates.

Scale the rates so that t = 1. Let N_p be the difference of two independent Poisson(p) variables, Hm(v) the largest entropy of an integer variable with second moment
at most v, and A(p) = Hm(4p) - Ent(N_p).

## IV.1 Two lemmas

**Lemma 7 (lift).** Let w_1..w_d in Z^m and h_1..h_m in G with g_i = sum_a w_i(a) h_a. There is a random vector n in Z^m with
Z_1 - Z_0 = sum_a n_a h_a and E n_a^2 <= 2 sum_i p_i w_i(a)^2 for every a.
*Proof.* Split l(x,y) = sum_i [ l_i(x) 1[y = x+g_i] + l_i(x-g_i) 1[y = x-g_i] ] with 0 <= l_i <= p_i. This is possible: split l(x,y) in proportion to the
terms in (C), symmetrically in x,y. For M a multiple of |G| let pi(c,x) = c + sum_a x_a h_a, a well defined map from V_M = G x (Z_M)^m to G.
Let Z^ on V_M jump (c,x) -> (c,x+w_i) at rate l_i(pi(c,x)) and (c,x) -> (c,x-w_i) at rate l_i(pi(c,x)-g_i). These rates are symmetric. pi(Z^) is a
walk with rates l, and its start is uniform when Z^ starts uniformly. Let n be the sum in Z^m of the signed steps in [0,1]; it is
integrable, its law does not depend on M (the steps depend on pi(Z^) only), and Z_1 - Z_0 = sum n_a h_a.
For a function F on V_M with values in C, E|F(Z^_1)-F(Z^_0)|^2 = 2<F,(1-P_1)F> <= 2<F,L^F> <= 2<F,L^'F> (normalized inner product), as 1-e^{-u} <= u and the
rates are at most p_i. Take F = (M/2pi) e^{2 pi i x_a/M}. The left side is E (M/pi)^2 sin^2(pi n_a/M). The right side is
2 sum_i p_i (M/pi)^2 sin^2(pi w_i(a)/M) <= 2 sum_i p_i w_i(a)^2. Let M -> infinity and use Fatou's lemma. []

**Lemma 8 (one coordinate).** Put e(p) = H( N_p | floor(N_p/2) ).
 (i) A(p) <= 1.34 and e(p) >= 0.21 for p >= 1/4.  (ii) A(p) <= 1.5 and A(p) <= 9 e(p) for all p > 0.
 (iii) -Ent(N_p) <= (1/2) log( pi/(16p) ).
*Proof.* Let u = 2p, P(k) = P(N_p = k) = e^{-u} I_|k|(u), Var N_p = u. An integer variable Y has entropy at most (1/2)log(2 pi e (Var Y + 1/12)).
(iii) P(k) <= P(0) = (1/pi) int_0^pi e^{-u(1-cos s)} ds, and 1-cos s >= 2s^2/pi^2 gives P(0) <= (1/2) sqrt(pi/(2u)). Use Ent(N_p) >= -log P(0).
(i) With (iii), A(p) <= (1/2) log[ (pi^2 e/8)(4 + 1/(12p)) ] <= (1/2) log 14.54 < 1.34 for p >= 1/4.
For e(p): given floor(N_p/2), N_p is one of two neighbours whose absolute values are w, w+1 for some w >= 0. P is symmetric and log-concave, hence
decreasing in |k|. Let R = P(w+1)/P(w) <= 1. The Bessel recurrence I_w - I_{w+2} = (2(w+1)/u) I_{w+1} gives 1/R <= 1 + 2(w+1)/u. By Chebyshev
|N_p| < 2 sqrt(u) with probability >= 3/4, and then w+1 <= 2 sqrt(u) + 1, so 1/R <= 1 + 4/sqrt(u) + 2/u <= 10.66 for u >= 1/2. The smaller of the two conditional
probabilities is then >= 0.0857, with binary entropy > 0.29. So e(p) >= 0.75*0.29 > 0.21.
(ii) For p >= 1/4, 1.34 <= 9*0.21. Let p < 1/4. Then A(p) <= Hm(4p) <= (1/2) log(2 pi e *13/12) < 1.5. With the reference law proportional to b^{k^2}, b = 2p <= 1/2,
Gibbs' inequality gives Hm(4p) <= log(1 + 2b/(1-b^3)) + 4p log(1/b) <= 4.58 p + 4p log(1/(2p)) <= 4p log(1/p) + 1.81 p.
The pair {0,1} alone gives e(p) >= P(1) log( (P(0)+P(1))/P(1) ) >= e^{-2p} p log(1+1/p), since I_1(u) >= u/2 and I_1(u)/I_0(u) <= u/2 = p.
As log(1+1/p) >= log 5 > 1.6 and e^{-2p} >= 0.606, the ratio is at most (4 + 1.81/1.6)/0.606 < 9. []

## IV.2 Conclusion

**Main inequality.** Let n be as in Lemma 7, D = Z_1 - Z_0, and let N be a random vector in Z^m with independent coordinates, independent of Z, and W = sum_a N_a h_a. Then
  H(1) <= Ent(W) + sum_a [ H(n_a + N_a) - H(N_a) ].                                                 (IV.1)
*Proof.* H(1) = H(Z_1|Z_0) = H(D|Z_0) <= H(D) <= H(D+W) = H(W) + I(D; D+W). D+W is a function of n+N and D is a function of n, so
I(D;D+W) <= I(n;n+N) = H(n+N) - sum_a H(N_a) <= sum_a [ H(n_a+N_a) - H(N_a) ]. []

*A first bound.* H(1) <= H'(1) + sum_i A(p_i). Take m = d, h_i = g_i, w_i the unit vectors, N_i = N_{p_i}. Then W has the law of X_1 - X_0, so Ent(W) = H'(1). By Lemma 7 and
E N_i = 0, E(n_i+N_i)^2 = E n_i^2 + E N_i^2 <= 4 p_i. So each bracket in (IV.1) is at most A(p_i). []

*Lower bound for H'.* Let S be a set of indices with (g_i)_{i in S} dissociated. Then
  H'(1) >= sum_{i in S} e(p_i).                                                                      (IV.2)
Indeed X_1 - X_0 has the law of sum_i N_{p_i} g_i with independent terms, and dropping the terms outside S does not raise the entropy. Condition on
floor(N_{p_i}/2), i in S. Each N_{p_i} then takes one of two neighbouring values, independently, and different choices give different
elements of G, because the difference of two choices is a combination with coefficients in {-1,0,1}. So the conditional entropy is sum_S e(p_i).

*Part (b).* The first bound, Lemma 8(ii) and (IV.2) with all indices: H(1) <= H'(1) + 9 sum e(p_i) <= 10 H'(1). []
*Part (a).* A <= 1.5 in the first bound. []

*Part (c).* Let S be a maximal set of indices with (g_i)_S dissociated, m = |S| >= 1. By (IV.2) and Lemma 8(i), m <= H'(1)/0.21. For i not in S, maximality
gives a relation in which g_i has coefficient +-1, so g_i = sum_{a in S} w_i(a) g_a with w_i(a) in {-1,0,1}. For i in S let w_i be the unit vector.
Lemma 7 gives E n_a^2 <= 2 sum_i p_i =: Lam. In (IV.1) take N_a = N_{p_a}, a in S; then Ent(W) <= H'(1), again by dropping terms. By Lemma 8(iii),
  H(n_a+N_a) - H(N_a) <= (1/2) log[ (pi^2 e/8)( Lam/p_a + 2 + 1/(12 p_a) ) ] <= (1/2) log( 3.36 (r+2.34) ) <= 0.84 log(4+r),
the last step since r >= 2, log(4+r) > 1.79 and (1/2)log 3.36 < 0.61. Sum over a: H(1) <= H'(1)(1 + (0.84/0.21) log(4+r)). []

# Part V. Proof of Theorem 6

**Lemma 9 (short times).** Let Lam = max_x sum_y l(x,y). Then H'(t) >= H(t)/(5 max(1, ceil(Lam t))) for all l <= l', t > 0.
*Proof.*  First let Lam t <= 1, and scale to t = 1. Put a_x = sum_y l(x,y) <= 1 and K = I - L/2, which is symmetric and stochastic
with 1-K(x,x) = a_x/2. Let R = L'-L, a generator of the same type. As L = 2(I-K), the Dyson series is
e^{-L'} = e^{-2} sum_{m>=0} 2^m int_{0<u_1<..<u_m<1} e^{-u_1 R} K e^{-(u_2-u_1)R} K ... K e^{-(1-u_m)R} du,
a mixture of doubly stochastic matrices in which the terms m >= 1 have total weight 1-e^{-2} and the form AKB. By F1,
H'(1) >= (1-e^{-2}) Ent(K).

Upper bound for H(1). Let k(x,.) = l(x,.)/a_x be the jump law at x and g_x its entropy (g_x = 0 if a_x = 0). Let N be the
number of jumps of Z in [0,1] and w(.|x) its law from x. Give the path (x_0,..,x_j), N = j, the weight
w(j|x_0) prod k(x_i,x_{i+1}). For fixed x_0 the weights sum to at most 1, so Gibbs' inequality gives
H(1) <= H(path | Z_0) <= H(N|Z_0) + E sum_{jumps} -log k(Z_-,Z) = H(N|Z_0) + (1/n) sum_x a_x g_x
(the last step by the compensator of the jumps and stationarity). Let p_x = P_x(N>=1) = 1-e^{-a_x} <= a_x. After the first
jump the expected number of further jumps is at most 1, so given N >= 1 the mean of N is at most 2. The largest entropy on
{1,2,..} with mean <= 2 is 2 log 2 (geometric law). So H(N|Z_0=x) <= h(p_x) + 2 a_x log 2. By concavity h(p) <= 2h(p/2) <= 2h(a_x/2),
and a_x log 2 <= h(a_x/2). Hence H(1) <= (1/n) sum_x [4 h(a_x/2) + a_x g_x] <= 4 Ent(K), since
Ent(K) = (1/n) sum_x [h(a_x/2) + (a_x/2) g_x]. So H'(1) >= ((1-e^{-2})/4) H(1) >= H(1)/5.

If m = ceil(Lam t) >= 2, then H'(t) >= H'(t/m) >= H(t/m)/5 >= H(t)/(5m) by F2. []

Scale so that t = 1. If sigma < 1, the total rate at any point is at most (1+a)sigma < 1+a, and Lemma 9 gives H(1) <= 5 ceil(1+a) H'(1), which
is below the claim. Let sigma >= 1. Let R_Z and R_X be the sets of base points visited by Z and X during [0,1].

*The range is monotone up to a constant.* For v in B let S_v be the set of all (f,v) in V. By (2) in F4, which holds for every subset of V,
E|R_Z| = sum_v P(Z hits S_v in [0,1]) <= 4.31 sum_v P(X hits S_v in [0,1]) = 4.31 E|R_X|.                (V.1)

*Upper bound for H.* Given Z_0 = (f_0,v_0), the point Z_1 is determined by the set R = R_Z, which is connected in B and contains v_0, by the final position in R and
by the final lamps on R. B has at most (eD)^k connected vertex sets of size k containing v_0. Give (R,v_1,f|_R), |R| = k, the weight 2^{-k} (eD)^{-k} k^{-1} q^{-k}.
For fixed Z_0 the weights sum to at most 1. By Gibbs' inequality and log k <= k/e,
  H(1) <= E|R_Z| ( log q + log D + 1 + log 2 + 1/e ) <= E|R_Z| ( log q + log D + 2.07 ).              (V.2)

*Lower bound for H'.* Describe the lamp moves of X by rings at rate sigma at the current site, each replacing the lamp by a uniform element of F. The base
path of X is a walk with rates m, independent of the values chosen; given the path, the rings are a Poisson process. Let R* be the set of sites at which a ring occurs
in [0,1]. Given X_0, the base path and R*, the lamps at time 1 on R* are independent and uniform, so H'(1) >= log q E|R*|. Let v be a site visited in [0,1/2], and let
m_v = sum_w m(v,w). After the first visit X stays at v, within [0,1], for at least min(T,1/2) with T exponential of rate m_v, so a ring
occurs there with probability at least
  (sigma/(sigma+m_v)) (1 - e^{-(sigma+m_v)/2}) >= (1-e^{-1/2})/(1+a) > 0.393/(1+a).
By stationarity the expected number of sites visited in [0,1/2] is at least E|R_X|/2. So
  H'(1) >= ( 0.1965/(1+a) ) log q E|R_X|.                                                            (V.3)
(V.1), (V.2), (V.3) give H(1) <= (4.31/0.1965)(1+a)(1 + (log D+2.07)/log q) H'(1), and 4.31/0.1965 < 22. []

# Outside facts used

Gibbs' inequality, concavity of entropy, data processing for the Kullback-Leibler divergence; operator monotonicity of the inverse; strong Markov property and optional stopping; planarity of the
disc (two disjoint curves cannot join crossing pairs of boundary points); Bourgain's theorem that a k-point metric embeds in L^1 with distortion O(log k) (small blocks only);
the bound (1/2) log(2 pi e (Var+1/12)) for the entropy of integer variables, log-concavity of a convolution of log-concave sequences, the Bessel recurrence and Fatou's lemma (Part IV);
the bound (eD)^k for the number of connected vertex sets of size k containing a given vertex (Part V);
existence of 3-regular expanders (only in the last remark of Part II).

# Scope

- Whether there is a universal factor for all finite graphs stays open. For general l' the bounds are Theorems 3 and 4.
- In Theorem 1 the weights on a box or torus with k >= 2 are product rates. All conditions are on the faster rates l'.
- For abelian Cayley graphs a universal factor stays open when there are many generators with many short relations. In Theorem 6 the lamp rate is at least of the order of the base rate.
- The constants are not optimized.
