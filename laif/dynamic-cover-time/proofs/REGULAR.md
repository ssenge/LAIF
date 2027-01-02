# The full factor log n on regular graphs of bounded degree

**Theorem A.** There is an absolute c > 0 such that for every fixed d >= 3 there is n_0(d) with the following
property. For every n >= n_0(d) with nd even there are a connected simple d-regular graph G on n vertices and a
fixed sequence G_1, G_2, ... of graphs on the same vertex set, all isomorphic to G, whose lazy simple walks P_t satisfy
t_cov((P_t)) >= c log n * max_t t_cov(P_t).

With d = 4 this covers every large n, with d = 3 every large even n. The order log n is the largest possible
([1, Theorem 1.4(ii)], where [1] is arXiv:2102.08002).

**Theorem B (relabelled cycles, random scheme).** There are absolute C, n_0 such that for n >= n_0, every
deterministic increasing sequence of switching times and independent uniform relabellings of the n-cycle at these
times, the lazy simple walk has expected cover time (walk and relabellings averaged) at most
C n^2 log n / sqrt(log log n), from every start.
So the loss log n/sqrt(log log n) of Theorem 2 of [PROOFS.md](PROOFS.md) is the exact order for independent uniform relabellings at the worst switching times.
It is not an upper bound for arbitrary fixed sequences of cycles.

**Proposition C (any cycles, long stretches).** There are absolute C, n_0 such that for n >= n_0 and every fixed
sequence of n-cycles on one vertex set which changes only at multiples of S = ceil(128 n^2/ln ln n), the expected
cover time is at most C n^2 (ln n)^(1/4).

Notation: lg = log_2; R(x,y) is the effective resistance in G with unit edge resistances; tau is a hitting time
(>= 0), tau^+ a return time (>= 1). o(1) is for n -> oo with d fixed.

Standard facts for the lazy simple walk on a connected d-regular graph on n vertices:

* (F1) P_h(tau_v < tau_h^+) = 1/(2d R(h,v)).
* (F2) E_x tau_h <= (commute time) = 2dn R(x,h).
* (F3) P_x(tau_a < tau_b) = (R(x,b) + R(a,b) - R(x,a))/(2R(a,b)) <= R(x,b)/R(a,b), by the triangle inequality.
* (F4) The expected number of visits to y before tau_h, from any x, is at most 2d R(y,h).
* (F5) R is at most the graph distance, and resistances add up across a cut vertex.

---

## 1. The graph

**Lemma 1 (completion).** Let T be a tree on s vertices, and f an integer function with deg_T <= f <= d, sum f even, and
sum f - 2(s-1) > 4d(d+1) + d(d+1). Then T is a subgraph of a simple graph with degrees exactly f.

Proof. Among simple graphs T ∪ F (F disjoint from T) with degrees <= f take one with |F| maximal, and suppose some
degree is below f. The total deficiency sum(f - deg) is even, so there are deficient u != v, or one u with
deficiency >= 2; then put v = u. If |F| <= 2d(d+1), the total deficiency exceeds d(d+1), so more than d+1 vertices
are deficient. One of them is neither u nor a neighbour of u, and joining it to u contradicts maximality. If
|F| > 2d(d+1), then some ab in F has no end in N[u] ∪ N[v], as this set has at most 2(d+1) vertices, each of degree
<= d. Replace ab by ua and vb. These are new and distinct edges, the degrees of a, b do not change, and |F| grows by 1, a
contradiction. QED

The *heap tree* on {1..s} joins i to floor(i/2). Its degrees are <= 3, its diameter is <= 2 lg s, and at least
(s-1)/2 of its vertices are leaves.

**Parameters.** m = floor(lg(n)/2), L = ceil(lg n)^5, lambda_i = lg(i+1), ell_i = ceil(L/lambda_i),
s_i = 2 floor(n 2^(-i-3)) for i = 1..m, D = 3 lg n, and rho = 1/2 + 3/(2(d-2)), so 1/2 < rho <= 2.

**Link.** A block is K_{d+1} with the two edges wx, wy removed, for three of its vertices w, x, y. So w lacks 2 edges and
x, y lack 1 each. (For d = 3 it is a triangle x, y, z with the pendant edge zw.) Distances in a block are <= 2.

**Leg i.** Take a vertex a_i =: w_{i,0} of the body and blocks A_{i,1}, ..., A_{i,ell_i}. Join w_{i,j-1} to the
vertices x and y of A_{i,j}, and let w_{i,j} be the w of A_{i,j}. Put c_i = w_{i,ell_i}, and join c_i to two vertices of an
*end piece* D_i. This D_i has s_i vertices, contains a heap tree, and has all degrees d except for two leaves of the tree,
which have degree d-1 and are joined to c_i.

**Body.** B has the b remaining vertices, contains a heap tree with root h, and has all degrees d except for m leaves
a_1, ..., a_m of the tree, which have degree d-2 in B.

*Existence.* n 2^(-i-3) >= sqrt(n)/8, so n 2^(-i-3) <= s_i <= n 2^(-i-2) and sum s_i <= n/4. The blocks have
(d+1) sum ell_i <= (d+1)m(L+1) = o(n) vertices, so b >= n/2. Degree sums: d s_i - 2 is even as s_i is even. And
d b - 2m is even, since dn, d s_i and d(d+1) are even. All targets are at least the tree degrees (leaves have tree
degree 1 <= d-2). The size condition of Lemma 1 holds for n large, as (d-2)s - 2m -> oo for s >= sqrt(n)/8. So G exists; it
is simple, connected and d-regular, and the stationary law is uniform.

**Resistances.** All w_{i,j} are cut vertices. By symmetry x and y have the same potential for a flow from w_{i,j-1} to
w_{i,j}. So the link has resistance 1/2 (two parallel edges) plus 3/(2(d-2)) (the d-2 other vertices in parallel, each with
1/2 + 1), which is rho. With (F5), for n large:

* R(x,y) <= D for x, y in B, and for x, y in D_i ∪ {c_i};
* rho ell_i <= R_i := R(h,c_i) <= rho ell_i + D; also R(h,v) >= rho ell_i for v in D_i;
* rho(j-1) <= R(h,v) <= D + rho j + 2 for v in A_{i,j};
* R(h,v) <= 2D + rho(L+1) for all v.

An *excursion* is the walk between consecutive visits to h. Excursions are i.i.d. with mean length n. It *reaches
leg i* if it visits c_i; by (F1) the probability is q_i = 1/(2d R_i). Put

eps = sum_i D/(rho ell_i) <= 2 D m lg(m+1)/L = O(lg^2 n lg lg n / lg^5 n).

## 2. Static cover time

**Proposition 2.** t_cov(Q) <= 52 d rho L n for n large, where Q is the lazy simple walk on G.

Proof. Since D = o(ell_i) and ell_i = (1+o(1))L/lambda_i uniformly in i, q_i >= lambda_i/(4 d rho L) for n large. Take a
round of two batches of N_1 = ceil(12 d rho L) excursions each. We show that a round covers V with probability >= 1/2.

*(a) Each leg is reached in each batch.* This fails with probability at most
2 sum_i exp(-3 lambda_i) = 2 sum_{j=2}^{m+1} j^(-3/ln 2) <= 2 sum_{j>=2} j^(-4) < 0.17.

*(b) Body.* By (F1), v in B \ {h} is missed by the round with probability <= exp(-24 d rho L/(2dD)). Times n this is o(1), as
L/D is of order lg^4 n.

*(c) End pieces.* Let an excursion reach c_i. We claim that from c_i it covers D_i before h except with probability
(1 + ln n) D/(rho ell_i). Let v_1, ..., v_s be a uniform random order of D_i, independent of the walk, which continues after it hits h, so that all times below are finite. Let T_k be the
time at which v_1..v_k are all visited, T_0 = 0. If h comes before D_i is covered, then it comes between T_{k-1} and T_k for
some k. Then v_k is the last visited of v_1..v_k, which has probability 1/k. Given the walk up to T_{k-1}, which is then
at a vertex x of D_i (or at c_i, for k = 1), and given that v_k is unvisited, (F3) bounds the probability of h before v_k by
R(x,v_k)/R(h,v_k) <= D/(rho ell_i). Sum over k. Summed over i the failure probability is at most (1+ln n) eps = o(1).

*(d) Blocks near h.* Let j_0 = ceil(L/lg^2 L) and v in A_{i,j} with j <= j_0. Then R(h,v) <= 2 rho j_0 for n large, as
D = o(j_0), so the round misses v with probability <= exp(-24 d rho L/(4 d rho j_0)) <= exp(-5 lg^2 L). There are
at most (d+1)m(L+1) such v, so the sum is o(1).

*(e) Blocks far from h.* Let v in A_{i,j}, j > j_0. An excursion that has reached c_i has to pass w_{i,j} on its way back to h. From
there it reaches h before v with probability at most R(w_{i,j},v)/R(h,v) <= 2/(rho(j-1)) <= 4/(j_0 - 1). The
first excursions reaching c_i in the two batches are independent, so the probability that both batches reach c_i and both of these excursions miss v is
<= 16/(j_0-1)^2. The sum over v is O(d m L lg^4 L/L^2) = o(1).

So a round covers V with probability >= 1 - 0.17 - o(1) >= 1/2. Rounds are independent, so the expected number of excursions
until the end of the first good round is at most 4N_1 <= 49 d rho L. By Wald this takes expected time <= 49 d rho L n.
Before it, h has to be hit: by (F2) at most 2dn(2D + rho(L+1)) <= 3 d rho L n. QED

## 3. One phase

Let N_0 = floor(d rho L/2) and T = floor(N_0 b/2). Then T >= d rho L n/9 for n large. Let Y be the walk from the uniform
law, run for T steps, and J the smallest i <= m such that Y does not visit D_i (J = m+1 if there is none).

**Lemma 3.** E J <= C_0 with C_0 absolute, for n >= n_0(d).

Proof. Each of the following three events has probability o(1/m).

*E_1: the first N_0 excursions after tau_h end within T steps.* Let beta be the time an excursion spends in B. Each
state has mean occupation 1, so E beta = b. By the Markov property and (F4),
E beta^2 <= 2 E beta * max(b, sum_{y in B} max_x E_x(visits to y before tau_h)) <= 2b * 2dD b. Chebyshev gives
P(E_1) <= P(beta_1 + ... + beta_{N_0} <= N_0 b/2) <= 16 dD/N_0 = O(D/L).

*E_2: one of the first N_0 excursions reaches two legs.* After c_i, the walk has to pass a_i in B before it gets to c_j, and by
(F3) it then reaches c_j before h with probability <= D/(rho ell_j). So an excursion reaches two legs with probability
<= eps sum_i q_i. As q_i <= 1/(2 d rho ell_i) <= lambda_i/(2 d rho L), we have N_0 q_i <= lambda_i/4, and
P(E_2) <= eps m lg(m+1)/4 = O(lg^3 n (lg lg n)^2/lg^5 n).

*E_3: before tau_h the walk reaches some c_i other than the one of the leg (blocks and end piece) in which it starts.* To do so it has to
pass B first, so again P(E_3) <= eps.

Let A_i be the event that one of the first N_0 excursions reaches leg i and no other leg. This has probability
q_i' <= q_i per excursion, and for one excursion these events are disjoint for different i. Given not A_i, the
excursions are i.i.d. and reach only leg j with probability q_j'/(1-q_i') >= q_j'. By coupling,
P(A_j for all j in I | not A_i) >= P(A_j for all j in I) for i not in I, hence P(A_i | A_j, j in I) <= P(A_i), and by induction
P(all A_i, i in I) <= prod_{i in I} P(A_i). Since 1 - q >= 4^(-q) on [0,1/2],
P(not A_i) >= 4^(-N_0 q_i) >= 4^(-lambda_i/4) = (i+1)^(-1/2).

A visit to D_i from outside passes c_i. So if J > x (1 <= x <= m) and E_1, E_2, E_3 fail, A_i holds for all i <= x
except at most one index i_0, the leg of the start. Hence
P(J > x) <= P(E_1)+P(E_2)+P(E_3) + x exp(1 - x/sqrt(x+1)),
and E J = sum_{x=0}^m P(J > x) <= 1 + o(1) + sum_{x>=1} x exp(1 - x/sqrt(x+1)) <= C_0. QED

## 4. Proof of Theorem A

Use Section 3 of [PROOFS.md](PROOFS.md) with this G, T and C_0, and with D_i in place of C_i. That section uses only: Q has uniform
stationary law (Lemma 6 there); E J <= C_0; the sets D_i are disjoint with s_i/(n-1) >= 2^(-i-3); and m + 1 > lg(n)/4.
All of this holds here. In short: with K = floor(c_1 lg n), c_1 = min(1/16, 1/(16C_0)), and independent uniform
permutations sigma_k, one per phase of length T, let U_0 = V \ {x_0} and U_k = U_{k-1} ∩ sigma_k(D_{J_k}). Given the past
and the path in the coordinates of G, |U_k| is hypergeometric with mean |U_{k-1}| s_{J_k}/(n-1). By Markov,
sum J_k <= lg(n)/4 with probability >= 3/4. Then all J_k <= m, and by Chebyshev, except with probability o(1),
|U_K| >= (n-1) prod 2^(-J_k-4) >= sqrt(n)/2. So some fixed choice of permutations leaves V uncovered at time KT with
probability >= 1/2. Put P_t = Q for t > KT. Then

t_cov((P_t)) >= KT/2 >= K d rho L n/18, while t_cov(P_t) = t_cov(Q) <= 52 d rho L n for every t.

The ratio is at least K/936 >= c log n, with c absolute. QED

The static cover time here is of order n log^5 n for fixed d: the commute time between h and c_1 is at least 2dn rho L, so t_cov(Q) >= d rho L n.

## 5. Cycles: proofs of Theorem B and Proposition C

S_t is the lazy walk on Z (steps +1, -1 with probability 1/4 each); the walk on the cycle is its projection.

**(1)** For t >= 1, P(|S_t| >= sqrt(t)/2) >= 1/16. Indeed E S_t^2 = t/2 and E S_t^4 = t/2 + 3t(t-1)/4 <= t^2, and
Paley-Zygmund gives P(S_t^2 >= t/4) >= (1/4)(t/2)^2/t^2 = 1/16.

**(2)** If 0 < delta <= 1 and t = delta n^2 >= 9/delta, the walk on a fixed n-cycle covers it within t steps, from any
start, with probability >= exp(-32/delta). Take k = ceil(8/delta) <= 9/delta blocks of t' = floor(t/k) >= t/(2k) steps. By (1) and symmetry,
S gains at least sqrt(t')/2 in each block with probability >= 32^(-k) >= exp(-32/delta). Then the range is at least
k sqrt(t/(2k))/2 = sqrt(kt/8) >= n.

Put delta_0 = 128/ln ln n. By (2), any stretch of at least delta_0 n^2 steps on one cycle covers it with probability
>= (ln n)^(-1/4), whatever the past.

*Proof of Proposition C.* Each stretch of S steps covers with probability >= (ln n)^(-1/4), given the past. So the
expected cover time is at most S (ln n)^(1/4) <= C n^2 (ln n)^(1/4). QED

*Proof of Theorem B.* Let W = A n^2 ln n/sqrt(ln ln n), A an absolute constant. We show that any time window of length W covers V with probability >= 1/2, given
everything before the window. This gives expected cover time <= 2W. The switching times cut the window into pieces. A piece is long if it has at least
delta_0 n^2 steps.

*Long pieces have total length >= W/3.* Cut them into stretches of length between delta_0 n^2 and 2 delta_0 n^2 (+1). There are at least
W/(7 delta_0 n^2) >= c A ln n sqrt(ln ln n) of them, each covering with probability >= (ln n)^(-1/4) given the past.
So the window fails with probability o(1).

*Otherwise* the short pieces have total length >= 2W/3. Drop the first piece of the window, whose relabelling may
depend on the past; if short, it has at most delta_0 n^2 = o(W) steps. The other short pieces have total length >= W/3, and each
starts with a fresh relabelling. Let v be unvisited at the start of a piece with t <= delta_0 n^2 <= n^2 steps, and x the position. In the
coordinates of the cycle, v is uniform on the n-1 vertices other than the start, independently of the path there.
So it is visited with probability E min(r,n-1)/(n-1), where r >= |S_t| is the range. By (1) this is at least sqrt(t)/(32n).
As sqrt(t) >= t/(sqrt(delta_0) n), the expected number of unvisited vertices at the end is at most
n exp(-sum_t sqrt(t)/(32n)) <= n exp(-W/(96 sqrt(delta_0) n^2)) = n exp(-A ln n/(96 sqrt(128))) <= 1/n for A = 2200. QED

Theorem 2 of [PROOFS.md](PROOFS.md) gives the matching lower bound, for the scheme with T of order n^2/ln ln n.

## 6. Scope

Open: the order for the worst fixed sequence of n-cycles, between log n/sqrt(log log n) and log n (Theorem B is an average over independent uniform relabellings, Proposition C is for changes at multiples of 128 n^2/ln ln n); whether connected vertex-transitive graphs can lose the full log n; and Theorem A with d growing with n.

Used from the literature: the upper bound of [1] (only for the optimality), (F1)-(F5), Wald, Kac, Paley-Zygmund.
