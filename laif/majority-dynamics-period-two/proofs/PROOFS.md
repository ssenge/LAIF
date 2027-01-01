# Majority dynamics on graphs of bounded degree: statements and proofs

## 1. Setting
G is a countable, locally finite, connected simple graph in which all degrees are odd. Opinions X_t(v) in {-1,+1} evolve by

X_{t+1}(v) = sgn( sum of X_t(u) over the neighbours u of v ),

for all vertices at the same time. X_0 is i.i.d. and uniform on {-1,+1}. As all degrees are odd, there are no ties.
The opinion of v *settles* if X_{t+2}(v) = X_t(v) for all large t. It is *eventually periodic* if for some P >= 1, X_{t+P}(v) = X_t(v) for all large t.
A graph has the almost sure period two property [1] if almost surely the opinions of all vertices settle.

## 2. The graph
For even b let G_b be an infinite tree of clusters. A cluster is an independent set of vertices, and adjacent clusters are completely joined.
- C-cluster: 1 vertex, one child, a Y-cluster.
- Y-cluster: 3 vertices, one child, a D-cluster.
- D-cluster: 2 vertices, b children, all C-clusters.

The root is a C-cluster, and every other cluster has one parent. The degrees are 5 for C (3 at the root), 3 for Y and b+3 for D. All are odd.

**Theorem 1.** (a) There is b_0 such that for every even b >= b_0, almost surely no opinion of a vertex of G_b is eventually periodic. In particular no opinion settles.
(b) For b = 400 (maximum degree 403) the opinion of each vertex is not eventually periodic with probability at least 0.30, for b = 800 (maximum degree 803) with probability at least 0.52, and almost surely this holds for infinitely many vertices.

**Theorem 2.** There is a graph of the same kind with maximum degree 131 on which the opinion of each vertex does not settle with probability at least 0.106, and almost surely infinitely many opinions do not settle.

## 3. Reduction to one recursion
Vertices of a cluster have the same neighbours, so each cluster is constant at every t >= 1. Write C(t), Y(t), D(t) for these values. For t >= 1:
- Y(t+1) = sgn(2 D(t) + C(t)) = D(t), with D the child and C the parent of Y;
- C(t+1) = sgn(3 Y(t) + 2 D'(t)) = Y(t), with Y the child and D' the parent (no D' at the root);
- D(t+1) = sgn(C_1(t) + ... + C_b(t) + 3 Y(t)), with C_1, ..., C_b the children and Y the parent.

So Y(t) = D(t-1) for t >= 2, and C_i(t) = D_i(t-2) for t >= 3, where D_i is the D-cluster below C_i. For t >= 3

(1) D(t+1) = sgn( D_1(t-2) + ... + D_b(t-2) + 3 D(t-1) ).

**Independence.** The branch of a D-cluster D consists of D, its parent Y, the parent C of Y, and everything below D. Claim: (D(t)), t >= 1, is a function of X_0 on the branch.
The branch is joined to the rest only by the edges between C and its parent D'. They influence C(1) only, as C(t+1) = Y(t) for t >= 1. C(1) could influence only Y(2), but Y(2) = D(1).
Y(1) is a function of X_0 on C and D. The children of D see X_0 on D, which is in the branch. This proves the claim.
The branches of D_1, ..., D_b are disjoint and isomorphic to the branch of every other D-cluster. So D_1, ..., D_b are i.i.d. processes with the law of D. The dynamics commutes with a global change of sign, so this law is symmetric.

## 4. The flip probability does not decay
For j >= 1 and s >= 1 let f_j(s) = P(D(s) != D(s+2j)). For p in [0,1] let (e_i, e'_i), i <= b, be i.i.d. pairs of signs with P(++) = P(--) = (1-p)/2 and P(+-) = P(-+) = p/2. Let S and S' be the sums of the e_i and of the e'_i, and

g_b(p) = P(S >= 4, S' <= -4) + P(S <= -4, S' >= 4).

**Lemma 1.** f_j(s+3) >= g_b(f_j(s)) for all j, s >= 1, and f_j(1) >= inf over p in [1/4,1] of g_b(p).

*Proof.* By symmetry the pairs (D_i(s), D_i(s+2j)) have the law above with p = f_j(s). By (1) at the times t = s+2 and t = s+2+2j, D(s+3) and D(s+3+2j) are the signs of S + 3D(s+1) and S' + 3D(s+1+2j). If |S|, |S'| >= 4, the last terms do not matter. This is the first claim.
For the second, D(1) is the sign of the sum of the C_i(0) plus three opinions of X_0 on Y, and D(1+2j) the sign of the sum of the C_i(2j) plus 3Y(2j). The pairs (C_i(0), C_i(2j)) are i.i.d. and symmetric, so f_j(1) >= g_b(r_j) with r_j = P(C_i(0) != C_i(2j)). It remains to show r_j >= 1/4.
Let d, d' be the vertices of D_i. For j = 1, C_i(2) = Y_i(1) = sgn(X_0(d) + X_0(d') + C_i(0)) differs from C_i(0) exactly if X_0(d) = X_0(d') = -C_i(0), so r_1 = 1/4.
For j >= 2, C_i(2j) = D_i(2j-2), and by Section 3 C_i(0) enters the process D_i only through Y_i(1). If X_0(d) = X_0(d'), which has probability 1/2, Y_i(1) does not depend on C_i(0). Given this event, C_i(0) is a fair sign independent of D_i, so r_j >= 1/4. QED

**Lemma 2.** g_b(p) -> phi(p) = arccos(1-2p)/pi uniformly on [1/4,1] as b -> infinity.

*Proof.* Let p_b -> p in [1/4,1]. By the central limit theorem (S,S')/sqrt(b) tends in law to a centred Gaussian pair (Z,Z') with variances 1 and covariance 1-2p, which is degenerate for p = 1. As 4/sqrt(b) -> 0 and P(Z=0) = P(Z'=0) = 0, g_b(p_b) -> P(ZZ' < 0) = phi(p). As phi is continuous, convergence along all such sequences is uniform convergence. QED

**Lemma 3.** Suppose f_j(1+3k) >= q for all j divisible by 3 and all k >= k_0. Then the opinion of each vertex is not eventually periodic with probability at least 2q.

*Proof.* Let R >= 1 and m >= 2, and put T_i = 1 + 3k + 6Ri for 0 <= i < m, k >= k_0. All T_i - 1 are divisible by 3, and T_i' - T_i = 2j with j = 3R(i'-i). If N of the values D(T_i) are +1, then the number of pairs with different values is N(m-N) <= m^2/4, and it is 0 if all values agree. So
q m(m-1)/2 <= E N(m-N) <= (m^2/4) P(the values D(T_i) are not all equal), and this probability is at least 2q(1-1/m).
If D is eventually periodic with a period that divides 6R, the values D(T_i) are all equal for all large k. By Fatou's lemma the event A_R that D has such a period has probability at most 1 - 2q(1-1/m) for every m, so at most 1-2q.
Every period divides 6M! for large M, and the events A_{M!} increase with M. So D is eventually periodic with probability at most 1-2q. Since Y(t) = D(t-1) and C(t) = D(t-2) for t >= 3, where D is the D-cluster below, the same holds for all vertices. QED

## 5. Explicit b: proof of Theorem 1(b)
Let K be the number of i with e_i != e'_i, so K has the binomial law Bin(b,p). Given K = k, S = U+V and S' = U-V with independent sums V and U of k and b-k fair signs. S and S' have opposite signs and both absolute values are at least 4 exactly if |V| >= |U|+4. So g_b(p) = E h(K) with h(k) = P(|V_k| >= |U_{b-k}|+4).
Let a(k) be the minimum of h over {k, ..., b}. It is nondecreasing and Bin(b,p) increases stochastically in p, so G(p) = E a(K) is nondecreasing and g_b >= G.
By Lemma 1, f_j(1) >= G(1/4), and f_j(1+3k) >= q implies f_j(1+3(k+1)) >= G(q). Exact rational arithmetic (sim/constants.py) gives, starting from G(1/4) and rounding down to multiples of 1/1000 in each step, values that are monotone (decreasing for b = 400, increasing for b = 800) and constant from some step on, at a q with G(q) >= q. So f_j(1+3k) >= q for all large k and all j, with q = 0.152 for b = 400 and q = 0.264 for b = 800. Lemma 3 gives the bounds 0.304 and 0.528.
For the last claim take the ray of first children. At each D-cluster of this ray take the D-cluster below its second child. These D-clusters have disjoint branches, so the events that they are not eventually periodic are independent, with probabilities bounded below. By the second Borel-Cantelli lemma infinitely many of them occur almost surely. QED

## 6. Proof of Theorem 2
Take the same tree with b = 42 and clusters of 3, 5 and 4 vertices for C, Y and D. The degrees are 5+4 = 9 for C (5 at the root), 3+4 = 7 for Y and 3b+5 = 131 for D, all odd. For t >= 1, Y(t+1) = sgn(4D(t)+3C(t)) = D(t) and C(t+1) = sgn(5Y(t)+4D'(t)) = Y(t). As in Section 3 the processes D_i are i.i.d. and symmetric, and for t >= 3
D(t+1) = sgn( 3(D_1(t-2) + ... + D_b(t-2)) + 5D(t-1) ).
For even b the sum S of b signs is even. If S is not 0, then |3S| >= 6 > 5, and S decides. So f_1(s+3) >= g(f_1(s)) with g(p) = P(S >= 2, S' <= -2) + P(S <= -2, S' >= 2), and Section 5 applies with 2 in place of 4.
Start: D(1) = sgn(T+W) with T the sum of X_0 over the 3b vertices of the children and W its sum over Y. D(3) = sgn(3S' + 5D(1)) with S' the sum of the C_i(2), and C_i(2) = Y_i(1) is the sign of the sum of X_0 over C_i and D_i. So f_1(1) = P(S' != 0 and sgn S' != sgn(T+W)). Exact arithmetic gives f_1(1) = 0.2616... .
For q = 0.10671 exact arithmetic gives G(q) >= q, and f_1(1) >= q. So f_1(1+3k) >= q for all k. By Fatou's lemma D(1+3k) != D(3+3k) for infinitely many k with probability at least q > 0.106, and then D does not settle. The remaining claims follow as in Sections 4 and 5. QED

## 7. Proof of Theorem 1(a)
Let rho(t,s) = E D(t)D(s) = 1 - 2P(D(t) != D(s)). Only even differences s-t are used. Write S(t) = D_1(t) + ... + D_b(t), so that by (1) D(t) = sgn(S(t-3) + 3D(t-2)) for t >= 4. We have D(t) = sgn S(t-3) unless |S(t-3)| <= 2, a *near tie*.
Constants C below are absolute, and n = b-1.

### 7.1 Tools
**Association.** By Section 3 and the monotonicity of (1) and of the majority rule, all values D(t) are increasing functions of X_0. So all families of values of D-clusters at times >= 1 are associated, and rho >= 0.

**Lemma 4.** Let U, V be sign vectors such that (U,V) is associated, and let f(U), g(V) be real functions that change by at most O_a and O'_c under a flip of coordinate a of U or c of V. Then |Cov(f,g)| <= (1/4) sum_{a,c} O_a O'_c Cov(U_a,V_c).

*Proof.* Let F = sum O_a U_a/2 and G = sum O'_c V_c/2. Then F+f, F-f, G+g, G-g are increasing. Adding Cov(F-f,G+g) >= 0 and Cov(F+f,G-g) >= 0 gives Cov(f,g) <= Cov(F,G). Replace f by -f for the other sign. QED

**Lemma 5.** Let t_1, ..., t_m be distinct times of the same parity with rho(t_i,t_i') <= e for i != i'. Then every sign vector is the value of (D(t_1), ..., D(t_m)) with probability at least (1-h)2^(-m), where h = m 2^m e, and at most (1+h)2^(-m).

*Proof.* By Lemma 4 with f = D(t_i1) and g the product of l-1 further values, |E D(t_i1)...D(t_il)| <= (l-1)e for l >= 2, and the mean is 0 for l = 1. Expand the indicator of the sign vector in products and sum over the 2^m subsets. QED

So if h <= 1, the law in Lemma 5 is a mixture with weight 1-h on the uniform law. For n i.i.d. copies, at least M ~ Bin(n,1-h) copies have independent fair values at all m times. Given which copies these are and given the values of the others, the m sums over the copies are independent, and each takes each value with probability at most sqrt(2/(pi M)), the bound for the central binomial probability.

### 7.2 Correlations become small
**Lemma 6.** For every e > 0 there is b_1 such that for even b >= b_1, rho(t,t+2j) <= e for all j >= 1 and all large t, uniformly in j.

*Proof.* By Lemmas 1 and 2, and as 1-2phi(p) = (2/pi) arcsin(1-2p), there are eta_b -> 0 with rho(t+3,s+3) <= (2/pi) arcsin(max(rho(t,s),0)) + eta_b whenever rho(t,s) <= 1/2. As arcsin is convex on [0,1/2] and arcsin(1/2) = pi/6, the right side is at most (2/3)rho(t,s) + eta_b.
So it suffices that rho(t,t+2j) <= 1/3 + o(1) for t = 1, 2, 3, uniformly in j, as b -> infinity. Then the bound 1/2 persists, and the limit superior is at most 3 eta_b.
- *t = 1.* By Lemma 1, P(D(1) != D(1+2j)) >= g_b(r_j) with r_j >= 1/4, and phi(1/4) = 1/3.
- *t = 3.* D(3) is the sign of the sum of the Y_i(1) plus 3Y(2), and D(3+2j) the sign of S(2j) + 3D(1+2j). With probability 1/2 the two vertices of D_i have different initial opinions. Then Y_i(1) = C_i(0), a fair sign. C_i(0) enters the process D_i only through Y_i(1) in the update at time 2, and this matters only if the sum of the b children of D_i at time 1, which are then i.i.d. fair signs, is at most 3 in absolute value. So the pairs (Y_i(1), D_i(2j)) are i.i.d., symmetric, and differ with probability at least 1/4 - C b^(-1/2). Lemma 2, whose proof works on [1/5,1] as well, gives the claim.
- *t = 2.* D(2) is the sign of the sum of the C_i(1) plus 3Y(1), where C_i(1) is the sign of the sum of X_0 over Y_i and D. Off a near tie D(2+2j) is the sign of S(2j-1), which does not depend on X_0 on D.
  If both vertices of D have the initial opinion x, then C_i(1) = x with probability 7/8 independently for all i, so D(2) = x up to probability o(1), and rho contributes o(1).
  If they differ, C_i(1) is the majority of X_0 on Y_i. These three opinions enter the process D_i only through the update at time 1, where they matter only if the sum of the b opinions of the children of D_i at time 0 is at most 3 in absolute value. So the i.i.d. symmetric pairs (C_i(1), D_i(2j-1)) differ with probability 1/2 + O(b^(-1/2)), and by the proof of Lemma 2 given this case D(2) and D(2+2j) differ with probability phi(1/2) + o(1) = 1/2 + o(1). QED

### 7.3 One step for long time differences
Let R(l) = lim_{T -> infinity} sup { rho(t,t+2j) : t >= T, j >= l }. It is nonincreasing in l.
Fix k >= 1. For t large let f_t be the value at time t of the recursion D(u) = sgn(S(u-3) + 3D(u-2)) when it is started with D(t-2k) = +1. So f_t is an increasing function of the values D_i(t-3-2a), 0 <= a < k, and f_t = D(t) unless there are near ties at all the times t-3-2a. Let p_k be the limit superior in t of the probability of this event.
For A >= 0 let q_A be the limit superior in t of the probability that |S(t-3-2a) - D_i(t-3-2a)| <= 3 for all 0 <= a <= A. This sum over the n = b-1 other children is odd. Here and below the limits superior are also taken over the modified families of the next proof.

**Lemma 7.** For l > k, R(l) <= kappa_k R(l-k) + 8p_k, where kappa_k = b sup sum_{a,c<k} P(O_a != 0, O'_c != 0). Here O_a != 0 is the event that for some values of child i at the other times a change of its value at the time t-3-2a changes f_t, O'_c the same for s = t+2j, j >= l, and the supremum is a limit superior as in the definition of R.

*Proof.* As D and f differ with probability at most p (up to o(1)) and E D = 0, rho(t,s) <= Cov(f_t,f_s) + 8p_k up to o(1): the means of D(t)D(s) and f_t f_s differ by at most 4p_k, and |E f_t E f_s| <= (2p_k)^2 <= 4p_k. Let U_i and V_i be the values of child i that enter f_t and f_s. The pairs (U_i,V_i) are i.i.d. over i. Replace them one after another by pairs with independent halves of the same laws. In the end the covariance is 0. Each replacement changes it by the mean of the covariance over the pair (U_i,V_i) given the other children, some of which are already modified. By Lemma 4 with O_a, O'_c in {0,2} the change is at most the sum over a, c of P(O_a != 0, O'_c != 0) rho(t-3-2a, s-3-2c). The differences of these times are at least 2(l-k+1). QED

For a modified child the two halves are independent, so Lemma 5 holds for it with 2h in place of h.

**Lemma 8.** There are an absolute e_0 > 0 and b_2 such that R(1) <= e_0 and b >= b_2 imply
kappa_k <= 0.69 + b sum_{2 <= A < k} (2A+1) q_A for 2 <= k < l, and q_2 <= C n^(-3/2).

*Proof.* Let N_a and N'_c be the sums over the other n children at the times t-3-2a and s-3-2c. As l > k, all these times are distinct and of the same parity. If O_a != 0, then |N_u| <= 3 for 0 <= u <= a, since otherwise the sign at that step does not depend on child i or on earlier values. The same holds for O'_c.
For a = c = 0, suppose first that |N_1|, |N'_1| >= 5. Then the values W and W' at the times t-2 and s-2 are the signs of N_1 and N'_1, and O_0 != 0 means N_0 = -3W, O'_0 != 0 means N'_0 = -3W'. By Section 7.1 for the four times with h <= C e_0, this has probability at most E min(1, 2/(pi M)) with M ~ Bin(n,1-h), which is at most 0.68/b for small e_0 and large b, as 2/pi < 0.637. Otherwise there are three near ties at distinct times, with probability at most C n^(-3/2).
For a, c <= 1 with (a,c) != (0,0) there are also at least three near ties, with probability at most C n^(-3/2).
For A = max(a,c) >= 2 the probability is at most q_A, and there are 2A+1 such pairs. The bound for q_2 is the one for three near ties. QED

### 7.4 Iteration
**Proposition 9.** There is b_0 such that R(l) -> 0 as l -> infinity for every even b >= b_0.

*Proof.* Let L_0 be a large absolute integer, with 2^(-L_0) at most the constant of Lemma 8, and from now on put e_j = 2^(-L_j), L_j = 2^j L_0, so e_{j+1} = e_j^2. Let m_j = floor(L_j/2), g_0 = 1, k_j = g_j m_j and g_{j+1} = g_j + k_j ceil(3L_j). By Lemma 6, R(1) <= e_0 for large b. We show R(g_j) <= e_j by induction, for all b >= b_0 with b_0 independent of j.

(i) *Near ties.* Suppose R(g_j) <= e_j. Consider the times t-3-2a with a = 0, g_j, ..., (m_j-1)g_j. For large t their pair correlations are at most 2e_j, so Lemma 5 applies, also to modified children, with (including the factor 2) h <= 4 m_j 2^(m_j) e_j <= 2L_j 2^(-L_j/2) <= 2^(-L_j/4). Given M >= n/4, all m_j sums are at most 3 in absolute value with probability at most (4 sqrt(8/(pi n)))^(m_j). Further P(M < n/4) <= 2^n h^(3n/4) <= 2^(-nL_j/8). As m_j >= 0.4L_j and L_j >= L_0, both are at most n^(-5) e_j^20 for large b, uniformly in j. Hence p_{k_j} <= n^(-5) e_j^19 and q_A <= n^(-5) e_j^19 for all A >= k_j.

(ii) *Sizes.* g_{j+1} <= g_j(1 + 4L_j^2), so g_j <= 1/e_j for all j by induction, and k_{j+1} <= L_{j+1}/e_{j+1} <= e_j^(-4).

(iii) *kappa.* By Lemma 8 and (i) for the indices i < j, for k = k_j
kappa_k <= 0.69 + b k_0^2 C n^(-3/2) + b sum_{i<j} k_{i+1}^2 n^(-5) e_i^19 <= 0.69 + C k_0^2 b^(-1/2) + b n^(-5) sum_i e_i^11 <= 0.7 for large b, uniformly in j. Here k_0 = m_0 is an absolute constant.

(iv) *Step.* Apply Lemma 7 with k = k_j ceil(3L_j) times, starting from l = g_{j+1}. Every time l > k, and the last value is g_j. So R(g_{j+1}) <= 0.7^(3L_j) e_j + 27 e_j^19. As 0.7^3 < 2^(-1.5), the first term is at most e_j^(2.5), and the sum is at most e_j^2 = e_{j+1}. QED

### 7.5 Conclusion
Let b >= b_0 be even, P >= 1 and m >= 2. Let x be the probability that D(t+P) = D(t) for all large t. For every g >= 1 the values at the times t, t+2Pg, ..., t+2P(m-1)g then agree for all large t. By Proposition 9 and Lemma 5 the probability that they agree is at most 2^(1-m)(1 + m 2^m e(g)) for large t, with e(g) -> 0 as g -> infinity. So x <= 2^(1-m) for every m, and x = 0. There are countably many P and countably many D-clusters, so almost surely no D-cluster is eventually periodic. The other vertices copy a D-cluster with a delay. QED

## 8. Relation to known results
- On unimodular random graphs, for example on transitive unimodular graphs and regular trees, the almost sure period two property holds [1]. No random choice of the root makes G_b a unimodular random graph: let each vertex of a D-cluster send mass 1 to the D-cluster next above it, split equally over its two vertices. With pi_l the probability that the root is in a D-cluster of level l, counted from the top, this would give pi_{l+1} = b*pi_l for all l, so all pi_l vanish. The same transport to the adjacent clusters excludes roots in C- and Y-clusters.
- For bounded degree and slow enough growth every initial opinion leads to period at most two [2]. Here balls grow by a factor b in three steps, which is faster than these theorems allow.
- For small p the map phi lies above p: a majority of many independent inputs amplifies a small flip probability. This is why the flips do not die out.

## References
1. arXiv:1405.2486
2. arXiv:1307.4035
