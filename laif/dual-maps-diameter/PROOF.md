# The dual of a uniform random plane map with prescribed even vertex degrees, not almost all equal to 2, has diameter O(n^(1/4))

Theorem 1 contains Conjecture 1 of [1]. Sections 1 to 7 are the proof. Section 8 reports computations, which are support only. Section 9 is heuristic and lists open points. References are at the end.

## 0. Statement

d = (d_c)_{c>=1}, n = sum c d_c, |d| = sum d_c. M_d: rooted plane maps with d_c faces of degree 2c for every c (n edges). M† is the dual of M; it is uniform on rooted plane maps with d_c vertices of degree 2c.

Conjecture 1 of [1], quoted: "Fix delta in [0,1) and eps > 0. Then there exists K > 0 such that, for all n in N and any degree statistics sequence d in D_n with d_1 <= delta n, if M† is uniform in M†_d, then it holds that P{diam(M†) <= K n^{1/4}} > 1 - eps."

**Theorem 1.** For every delta in [0,1) there are C, c > 0, depending only on delta, such that for all n >= 1, all d with sum c d_c = n and d_1 <= delta n, and all K >= 1:
P{diam(M†) > K n^{1/4}} <= C e^{-cK}.
The condition on d_1 is needed: for d_1 = n - 2 with one face of degree 4 the dual consists of two cycles with one common vertex and n edges in total, and its diameter is at least n/2 - 1. In particular Conjecture 1 holds, and E[diam(M†)^r] <= C(r,delta) n^{r/4} for every r.

C, c below are absolute positive constants that may change from line to line, unless named. "1-free" means d_1 = 0. Sections 1 to 6 treat 1-free d; Section 7 adds the degree-2 vertices.

**Idea.** Explore M face by face from the root face, towards a uniform vertex, always peeling an edge of the oldest layer. The number of layers bounds dual distances. The pointed exploration is an h-transform of an explicit sub-Markov chain whose killing rate has an exact formula (Lemma 2). Without faces of degree 2, the expected relative perimeter change per step, cut off at 1, is at most an absolute constant times min(sqrt p, sqrt(M/p)) <= M^(1/4) times the killing rate, for every such degree sequence.

**What is known and used.** The exploration of a pointed map towards its marked vertex, with the two kinds of steps below, and its description as an h-transform (Doob transform) are from [2, Section 3], there for Boltzmann maps with a fixed weight sequence; the transform of the finite pointed map uses binom(2p,p) 4^{-p} there; our h has the additional factor p/M, which comes from the fixed degrees. Peeling by layers on the dual map is from [3, Section 2.3]. We use both for fixed face degrees. Lemma 2 is the fixed-degree version of that h-transform, with an exact formula for the killing rate.

## 1. Discs and their numbers

A *disc* (p,D), D = (D_c)_{c>=2} 1-free: a rooted plane map whose root face has degree 2p (boundary, not necessarily simple) and whose other faces have statistics D; for p = 0 only the one-vertex map, D = 0. Put
N = sum c D_c, M = N + p (number of edges), L = M - |D|.
Euler: the disc has L+1 vertices. As D is 1-free, |D| <= N/2, so **L >= M/2**.
W(p,D) = number of discs, Z(p,D) = (L+1) W(p,D) = number of discs with a marked vertex.

Forests. F(p,D) = number of ordered forests of p plane trees with D_c vertices with c children and no other inner vertices (so L leaves, M vertices). m(p,D) = M!/(L! prod D_c!) = number of sequences of M integers with L zeros and D_c entries c. For p >= 1, F(p,D) = (p/M) m(p,D) (cycle lemma). F(0,0) = 1, F(0,D) = 0 for D not 0.

**(1)** Z(p,D) = binom(2p,p) w(D) F(p,D), w(D) = prod binom(2c-1,c)^{D_c}.
*Proof.* By the bijection between pointed bipartite maps and labelled trees, as stated in [1, Section 2.2], rooted maps with a marked vertex v for which the head of the root is closer to v than its tail correspond to labelled trees in which the root vertex stands for the face to the right of the root and a node with c children for a face of degree 2c, with binom(2c-1,c) labellings per node. A root with p children gives F(p,D) trees. So the "negative" objects with root face of degree 2p number binom(2p-1,p) w(D) F(p,D). Around the root face, distances to v change by +1 or -1 and return, so exactly p of its 2p edge sides are negative. Counting pairs of rootings on the same face gives Z = 2 x negative. p = 0 is trivial. QED (Checked against Tutte's recursion by exact computation, Section 8.)

**Peeling.** Take a disc with a marked vertex, p >= 1, and a boundary edge. Across it there is either
 (a) an inner face of degree 2c: removing the edge gives a disc (p+c-1, D-e_c); or
 (b) again the boundary face: then the edge is a bridge, and removing it gives two discs with disjoint vertex sets, (j,D1) and (p',D-D1), p' = p-1-j, 0 <= j <= p-1, where (p',D-D1) contains the marked vertex and is on one of two sides.
These are bijective. The root of each new disc is chosen by a rule that depends only on the explored part. So for a uniform disc with uniform marked vertex the new disc containing the marked vertex is, given its parameters, again uniform with uniform marked vertex, and the steps have probabilities
 P(c) = Z(p+c-1,D-e_c)/Z(p,D),  P(j,D1) = 2 W(j,D1) Z(p',D-D1)/Z(p,D).
In (a) M drops by 1, in (b) by at least 1, so the chain X_t = (P_t,D_t) ends, at (0,0).

## 2. Layers

Let f0 be the root face of M, of degree 2c0, and v a vertex. Given c0, M with a uniform v is a uniform disc (c0, d-e_{c0}) with uniform marked vertex, and its M equals n. Peel towards v with labels: f0 has label 0. Each boundary edge of the current disc carries the label of the explored face on its other side. Phase h = 0,1,2,...: as long as the disc has boundary edges of label h, peel one of them (chosen, like the new root, by a fixed rule that depends only on the explored part). A face found in phase h gets label h+1. By induction all boundary edges at the start of phase h have label h, and label(f) >= dual distance from f0 to f.

A face f incident to v stays in the disc of v until it is found, because in (b) the two discs have disjoint vertex sets. The final disc has no faces. Hence with H(v) = number of phases,
**(2)** dist†(f0,f) <= H(v) for every face f incident to v.

**Lemma 1.** With A_t = min(1, (1+|P_{t+1}-P_t|)/P_t) we have H(v) <= 2 sum_t A_t.
*Proof.* One phase contributes at least 1/2. Let it start with half-perimeter P0. If some A_t = 1, done. Otherwise, if P_t <= 2P0 at all steps of the phase: all 2P0 old edges disappear; a step removes 1 (case a) or 2(j+1) = 2|P_{t+1}-P_t| (case b) edges, at most 2(1+|dP|). So sum(1+|dP|) >= P0 and sum A_t >= P0/(2P0). If P exceeds 2P0 during the phase, then up to the first time after which this holds P_t <= 2P0 and sum |dP| >= P0, so again sum A_t >= 1/2. QED

## 3. The base chain and its killing rate

For p >= 1 put h(p,D) = binom(2p,p) 4^{-p} p/M. Then Z(p,D) = w(D) 4^p m(p,D) h(p,D). Define on the states with p >= 1
 Q(c) = (D_c/M) psi(c), psi(c) = 4^{c-1}/binom(2c-1,c);
 Q(j,D1) = 2 W(j,D1) w(D-D1) 4^{p'} m(p',D-D1) / (w(D) 4^p m(p,D)).
Since m(p+c-1,D-e_c) = m(p,D) D_c/M, for steps x -> y between states with p >= 1:
**(3)** P(x,y) = Q(x,y) h(y)/h(x).
Let kappa(p,D) = 1 - sum_c Q(c) - sum_{j=0}^{p-1} sum_{D1} Q(j,D1). (The terms j = p-1 lead to half-perimeter 0, which is not a state of the base chain; for D1 different from D they are only formal. So the true killing probability of Q is at least kappa.)

**Lemma 2 (killing rate).** With T_p(s) = sum_{j>=p} binom(2j,j)(s/4)^j,
 kappa(p,D) = (1/2) int_0^1 T_p(s) [ p/M + sum_c (c D_c/M)(1 - s^{c-1}) ] ds.
In particular kappa >= 0 and Q is sub-Markov.

*Proof.* Take variables z and y_c (finitely many c), and let R = R(z,y) solve R = z + sum y_c R^c; for small positive z, y this is analytic and increasing in z. Then sum_D F(p,D) z^L y^D = R^p. With R' = dR/dz, R^p R' = (R^{p+1})'/(p+1) has coefficient F(p+1,D)(L+1)/(p+1) = m(p,D) at z^L y^D:
 sum_D m(p,D) z^L y^D = R^p R'.
By (1), W(j,D1) = binom(2j,j) w(D1) F(j,D1)/(L1+1), so sum_{D1} [W(j,D1)/w(D1)] z^{L1+1} y^{D1} = binom(2j,j) int_0^z R(u)^j du =: W_j(z). In (b), L = (L1+1) + L2. Therefore
 sum_D kappa m(p,D) z^L y^D = R^p R' [ 1 - sum_c psi(c) x_c - sum_{j<p} 2 W_j/(4R)^{j+1} ], x_c = y_c R^{c-1}.
Substitute u = r - sum y_c r^c, r = R(z)s: W_j/R^{j+1} = binom(2j,j) int_0^1 s^j (1 - sum_c c x_c s^{c-1}) ds. So the last sum is (1/2) int_0^1 S_p(s)(1 - sum c x_c s^{c-1}) ds with S_p = sum_{j<p} binom(2j,j)(s/4)^j. Further (1/2) int_0^1 (1-s)^{-1/2} ds = 1 and (1/2) c int_0^1 s^{c-1}(1-s)^{-1/2} ds = (c/2) B(c,1/2) = psi(c). So the bracket equals (1/2) int_0^1 T_p(s) (1 - sum_c c x_c s^{c-1}) ds, as T_p = (1-s)^{-1/2} - S_p. Finally the coefficient of z^L y^D in x_c R^p R' = y_c R^{p+c-1} R' is m(p+c-1,D-e_c) = m(p,D) D_c/M. Use 1 = p/M + sum c D_c/M. QED

Define **tau = tau(p,D) = p/M + sum_c (c D_c/M) min(1, c/p)**. Then tau <= 1 and
**(4)** tau >= p/M, tau >= 1/(2p).
(If N >= M/2 the sum is >= (1/2) min(1,2/p) >= 1/(2p), since c >= 2. If N < M/2 then p/M > 1/2.)

**Lemma 3.** kappa >= c tau/sqrt p.
*Proof.* p >= 2: for s in [1-1/p, 1-1/(2p)] we have s^{2p} >= 1/16, binom(2j,j)4^{-j} >= 1/(2 sqrt j), so T_p(s) >= sum_{j=p}^{2p} s^j/(2 sqrt j) >= c sqrt p. Also 1-s^{c-1} >= 1-(1-1/(2p))^{c-1} >= c min(1,(c-1)/p) >= c min(1,c/p) for degrees c >= 2. The interval has length 1/(2p). For p = 1 use s in [1/2,3/4]. QED

## 4. Mean relative change per step

Let g(p,D) = E[A_t | X_t = (p,D)] under the pointed chain P.

**Lemma 4.** g <= C sqrt(tau/p).

*Case p = 1:* g <= 1 and tau >= 1/2. *Let p >= 2* (so M >= 2).

*New faces.* A_t = min(1,c/p). By (3), P(c) = (D_c/(M-1)) psi(c) r(p+c-1)/r(p), r(p) = p binom(2p,p)4^{-p}, between c sqrt p and C sqrt p; psi(c) <= C sqrt c. So the contribution is at most
 C sum_{c<=p} (c D_c/M) sqrt c/p + C sum_{c>p} (c D_c/M)/sqrt p.
The second sum is <= tau/sqrt p <= sqrt 2 sqrt(tau/p). By Cauchy-Schwarz the first is <= (1/p)(sum_{c<=p} c^2 D_c/M)^{1/2} <= (1/p)(p tau)^{1/2}.

*Swallowing.* A_t = min(1,(j+2)/p). By (1), sum over D1,
 P(j) = 2 [binom(2j,j) binom(2p',p')/binom(2p,p)] (1/F(p,D)) sum_{D1} F(j,D1) F(p',D-D1)/(L1+1).
The sum counts forests of p-1 trees with statistics D, weighted by 1/(1 + leaves in the first j trees). And F(p-1,D)/F(p,D) = (p-1)L/(p(M-1)) <= 1. So
 P(j) <= 2 beta_j e_j, beta_j <= C sqrt p/( sqrt(j+1) sqrt(p-j) ), e_j = E_for[1/(1+L_j)],
where E_for is the uniform forest of p-1 trees with statistics D and L_j the number of leaves in its first j trees. e_j is non-increasing in j and e_j <= 1/(j+1).

**Lemma 5.** For 1 <= j <= p-1: e_j <= C rho/j^2 with rho = p tau.

*Lemma 5 implies Lemma 4.* j = 0: contribution <= C/p <= C sqrt(tau/p) by (4). 1 <= j <= p/2: beta_j <= C/sqrt j, contribution <= (C/p) sum_j sqrt j min(1/j, rho/j^2) <= (C/p) sqrt rho (split at j = rho) = C sqrt(tau/p). j > p/2: e_j <= C rho/p^2 = C tau/p, sum beta_j <= C sqrt p, contribution <= C tau/sqrt p <= C sqrt(tau/p). QED

*Proof of Lemma 5.* Let T be the number of vertices in the first j trees. All inner vertices have >= 2 children, so L_j >= T/2 and e_j <= 2 E_for[1/T]. Read child numbers in depth-first order: x_1,...,x_{M-1}, with S_s = sum_{i<=s}(x_i - 1), T = first time S = -j, S_{M-1} = -(p-1). Let P_seq be the uniform arrangement of the same multiset (L-1 zeros, D_c entries c). By the cycle lemma, for j < p-1 and s < M-1,
 P_for(T=s) = P_seq(T=s) (p-1-j)(M-1) / ((p-1)(M-1-s)),
which is <= 2 P_seq(T=s) for s <= (M-1)/2. For s > (M-1)/2 (this includes j = p-1, where T = M-1): 1/T <= 2/(M-1) <= 4p^2/(M j^2) <= 4 rho/j^2, by tau >= p/M. So it remains to bound E_seq[1/T].

(i) For 1/p <= lambda <= 1 and s <= M-1: E_seq e^{-lambda S_s} <= exp(9 s lambda^2 rho). By Hoeffding's comparison (sums drawn without replacement against with replacement, convex functions) it is enough to bound one step x. We use e^{-u} <= 1-u+min(u,u^2) for u >= 0 and e^lambda <= 1+lambda+lambda^2 <= 3. With theta = E x, 1-theta = (p-1)/(M-1) <= p/M, 0 <= theta <= 1, and 1/(M-1) <= 2/M we get (1+lambda+lambda^2)(1-lambda theta) <= 1 + lambda p/M + lambda^2 and
 E e^{-lambda(x-1)} <= 1 + lambda p/M + lambda^2 + 6 sum_c (D_c/M) lambda c min(1, lambda c).
As lambda p >= 1: lambda p/M <= lambda^2 p^2/M <= lambda^2 rho; lambda^2 <= 2 lambda^2 rho by (4); min(1,lambda c) <= lambda p min(1,c/p), so the last term is <= 6 lambda^2 p tau = 6 lambda^2 rho. Total <= 1 + 9 lambda^2 rho.

(ii) P_seq(T <= s) <= exp(-lambda j + 9 s lambda^2 rho). Given T = t <= s and the first t entries, the rest is a uniform arrangement with sum -(p-1)+j <= 0, so E[S_s - S_T | ...] <= 0 and by Jensen E[e^{-lambda(S_s-S_T)} | ...] >= 1. Hence E e^{-lambda S_s} >= e^{lambda j} P_seq(T <= s). Use (i).

(iii) (i) and (ii) are used with the integer part of s; for j <= p-1 we have j^2/rho <= M (p-1)^2/p^2 <= M-1, as rho >= p^2/M. Put lambda = a/j with 1 <= a <= j (then lambda >= 1/p), s = 2^{-i} j^2/rho, i >= 0: P_seq(T <= 2^{-i} j^2/rho) <= exp(-a + 9a^2 2^{-i}). With a = min(j, 2^i/18), if 2^i >= 18, this is <= e^{-a/2}. On {T > j^2/rho}, 1/T < rho/j^2. On 2^{-i-1}j^2/rho < T <= 2^{-i}j^2/rho, 1/T <= 2^{i+1} rho/j^2. Therefore
 E_seq[1/T] <= (rho/j^2) [ 1 + sum_{2^i<18} 2^{i+1} + sum_i 2^{i+1} e^{-2^i/36} + sum' 2^{i+1} e^{-j/2} ],
where sum' is over i for which the event can occur; as T >= j this needs 2^i <= j/rho <= 2j. So sum' <= 8j e^{-j/2} <= C. QED

**Consequence.** By Lemmas 3, 4 and (4),
**(5)** g <= C tau^{-1/2} kappa <= B kappa, B = C min( sqrt p, sqrt(M/p) ) <= C M^{1/4}.

## 5. Expected number of layers, scale by scale

For k >= i >= 0 let S_{i,k} be the states with 2^i <= p < 2^{i+1}, 2^k <= M < 2^{k+1} (p <= M always). Let U_k = sum of A_t over the times with 2^k <= M_t < 2^{k+1}.

**Lemma 6.** From every starting state, E[U_k] <= C 2^{k/4}, and P(U_k >= C' 2^{k/4} q) <= 2^{-q} for integers q >= 1.
*Proof.* Fix S = S_{i,k} and let y0 be the first state visited in S. By (3) the Green function of P is G_Q(y0,y) h(y)/h(y0). On S, h varies by at most a factor 4, as h is (p/M) times a number in [1/(2 sqrt p), 1/sqrt(pi p)]. So by (5)
 E[sum_{t: X_t in S} A_t] <= 4 sup_{y0 in S} sum_{y in S} G_Q(y0,y) g(y) <= 4 B_S sup sum_y G_Q(y0,y) kappa(y) <= 4 B_S,
as sum_y G_Q(y0,y) kappa(y) is at most the probability that Q is killed. B_S <= C min(2^{i/2}, 2^{(k-i)/2}), and the sum over 0 <= i <= k is <= C 2^{k/4}. Let E0 = C 2^{k/4} be this bound. By Markov's inequality U_k < 2E0 with probability >= 1/2 from every state. Each A_t <= 1, so at the time when the sum first reaches 2E0 it is at most 2E0+1; restart there. Hence P(U_k >= q(2E0+1)) <= 2^{-q}. QED

With (2) and Lemma 1 this already gives E H(v) <= C n^{1/4} for uniform v.

## 6. All faces at once, without a logarithm

Let v range over all vertices of M, and let U_k(v) be U_k for the exploration towards v. Explorations towards v and w coincide as long as v and w are in the same disc.

**Lemma 7.** For x >= 0: P(there is v with U_k(v) > x+1) <= 2^{1-k} (n+1) P(U_k(v*) > x), v* uniform.
*Proof.* Let U_k(v) > x+1 and let t be the last time with M_t(v) >= 2^k. This is in class k, and A_t <= 1, so the sum over class-k times before t is > x. All vertices w of the disc at time t have the same exploration up to t, so U_k(w) > x for them. The disc has L+1 > M_t/2 >= 2^{k-1} vertices. So the number of w with U_k(w) > x is at least 2^{k-1}. M has at most n+1 vertices. Markov's inequality. QED

Take q_k = ceil(K + 2 log2(2n/2^k)) for 2^k <= n. By Lemma 6, outside an event of probability <= sum_k C (n/2^k) 2^{-K} (2^k/n)^2 <= C 2^{-K} we have for all v and k: U_k(v) <= C 2^{k/4} q_k. Then for all v
 H(v) <= 2 sum_k U_k(v) <= C sum_{2^k<=n} 2^{k/4} (K+1+2 log2(2n/2^k)) <= C (K+1) n^{1/4}.
By (2) every face is within this dual distance of f0, so diam(M†) <= 2C(K+1)n^{1/4}. This proves Theorem 1 for 1-free d. QED

## 7. Vertices of degree 2 in M†

Let d_1 <= delta n, d' = d with d_1 replaced by 0, n' = n - d_1 >= (1-delta)n > 0. Collapse every maximal bundle of parallel edges that bound faces of degree 2. M becomes M' in M_{d'}; an edge e of M' stands for k_e + 1 edges, sum k_e = d_1. The root of M is one of the k_{e0}+1 edges of the bundle of the root edge e0 of M'. Split k_{e0} into the numbers on the two sides of the root. So M corresponds bijectively to M' together with a composition of d_1 into m = n'+1 nonnegative parts. Hence M' is uniform and, independently, the composition is uniform. In the dual, e† becomes a path of k_e+1 edges.

The uniform composition is a vector of m independent geometric variables G (P(G=k) = (1-q)q^k) given that the sum is d_1, for any q. Take q = d_1/n <= delta; note d_1+m-1 = n. The sum is d_1 with probability (1-q) binom(n,d_1) q^{d_1}(1-q)^{n-d_1} >= (1-delta)/(n+1), since d_1 is the mode of the binomial law. Choose lambda = lambda(delta) > 0 with delta e^lambda < 1 and let A = A(delta) >= 1 bound E e^{lambda G} for q <= delta. For a fixed set of l parts, P(their sum > x) <= (n+1)(1-delta)^{-1} A^l e^{-lambda x}.

Given M' with diam(M'†) <= K n^{1/4}, fix one geodesic for each pair of vertices of M'†: at most n^2 sets of at most K n^{1/4}+1 parts; add the at most n single edges (at most 2 parts). With x = b K n^{1/4}, b = b(delta) large, the union bound shows that, outside an event of probability <= C e^{-cK}, all these sums are <= x. Then diam(M†) <= K n^{1/4} + x + 2(x+1). With Section 6 for M' (n' <= n) this proves the bound with C(delta) K n^{1/4} in place of K n^{1/4}. Rescale K; small K are covered by the constant C in front. This proves Theorem 1. QED

## 8. Computations (support only)

`sim/check.py`, exact rational arithmetic except the last item:
- formula (1) against Tutte's recursion: 106 cases, equal;
- Lemma 2 against the definition of kappa, and total mass 1 of the pointed steps: 864 checks, equal;
- 54 larger states (M up to about 9000), floating point: g sqrt(p/tau) <= 1.64, kappa sqrt(p)/tau >= 0.059, g/(kappa M^{1/4}) <= 6.5.

`sim/constants.py`, floating point: in 160000 tests of step (i) of Lemma 5 the ratio (E e^{-lambda(x-1)} - 1)/(lambda^2 rho) is at most 1.30 (the proof uses 9); for 400 states with one degree the exact law of T satisfies (ii) and the bounds for E[1/T] and e_j with the constants of the proof.

`sim/chain.py`, floating point: E[sum A_t] for all degrees equal to 2c. Largest value over p of E[sum A_t]/M^{1/4}: c = 2: 4.90, 5.61, 5.98, 6.23 at M = 40, 80, 120, 160; c = 5: 3.61 to 4.43 (M = 60 to 240); c = 20: 2.32 to 2.87 (M = 100 to 400). It still grows at these sizes, with shrinking increments.

`sim/maps.py`: uniform maps by labelled trees; explorations on real maps with 34 to 71 edges; (2) and Lemma 1 hold in every case tried.

`sim/ecc.py`: mean dual eccentricity of the face next to a uniform edge side (so chosen with probability proportional to its degree), divided by n^{1/4}, for 40, 16, 7, 3, 2 uniform maps per size, three start faces each, without error bars:

| degrees of the faces | n = 1000 | 4000 | 16000 | 64000 | 100000 |
|---|---|---|---|---|---|
| all 4 | 4.36 | 5.10 | 5.24 | 5.48 | 4.98 |
| one face with half of the edges, rest 4 | 0.89 | 0.74 | 0.58 | 0.47 | 0.52 |
| sqrt n faces of degree 2 sqrt n | 1.03 | 0.83 | 0.82 | 0.89 | 0.69 |
| share n^{-1/3} on faces with c = n^{2/3}, rest 4 | 2.71 | 2.92 | 2.98 | 3.17 | 3.05 |
| share n^{-0.4} on faces with c = n^{1/2}, rest 4 | 3.43 | 4.12 | 4.07 | 3.96 | 4.48 |
| all dyadic scales | 1.47 | 1.20 | 0.90 | 0.70 | 0.73 |
| power law | 2.65 | 2.75 | 2.88 | 2.49 | 2.37 |
| 90% of the edges on faces of degree 2, rest 4 | 14.3 | 16.9 | 18.3 | 20.3 | 23.5 |

The last row still grows at these sizes, so the simulation alone does not show that it stays bounded.

## 9. Extreme sequences (heuristic), and open points

What (5) says at a fixed state, p the half-perimeter: layers spent at scale p are of order at most tau^{-1/2}.
- all c = 2: tau ~ 1/p + p/M; worst p ~ sqrt M, giving M^{1/4}.
- one face of order n: tau is of constant order for all p; only O(1) per scale until it is found.
- sqrt n faces of degree sqrt n: tau ~ min(1, sqrt n/p); O(1) per scale for p <= sqrt n.
- share s of the edges on faces of degree A, rest c = 2: tau ~ 1/p + s min(1,A/p) + p/M. For A = n^{2/3}, s = n^{-1/3}: tau >= n^{-1/3}, so at most n^{1/6}.
These are bounds for the initial D. D changes during the exploration, so they are not proved as diameter bounds.

Open:
1. The product question of [1], diam(M) diam(M†) <= C sqrt n. Heuristic from the list: with sigma^2 = sum c^2 d_c/n, the dual diameter should be at most about n^{1/4}/sqrt(sigma) when sigma is not carried by a few faces, while diam(M) is about n^{1/4} sqrt(sigma). To prove it one needs tau of the remaining D_t to stay comparable with tau of d.
2. Lower bounds. None is claimed; for duals of trees the diameter is small.
3. Dependence of the constants on delta.

## 10. Standard facts used

- The bijection for pointed bipartite plane maps with prescribed face degrees, as stated in [1, Section 2.2]. Used only for (1).
- The cycle lemma of Dvoretzky and Motzkin.
- Hoeffding, Probability inequalities for sums of bounded random variables, J. Amer. Statist. Assoc. 58 (1963), Theorem 4: E f(sum without replacement) <= E f(sum with replacement) for convex continuous f.
- No tree-height theorem and no diameter bound for M is used.

## References

- [1] Diameters of random plane maps. arXiv 2612.48978v1 (30 December 2026).
- [2] The peeling process of infinite Boltzmann planar maps. arXiv 1506.01590.
- [3] Geometry of infinite planar maps with high degrees. arXiv 1602.01328.
