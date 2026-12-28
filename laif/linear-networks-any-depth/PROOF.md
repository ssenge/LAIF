# Gradient flow of square linear networks

## 1. Results

Let n >= 1 and N >= 3 be integers. Each W_i is a real n x n matrix. The weight space is Euclidean of dimension d = Nn^2, with inner product the sum of the Frobenius inner products <A,B> = tr(A^T B). Write |.| for the Euclidean norm, also on matrices, and ||.|| for the operator norm. Put

 F = W_N ... W_1,    E = F - M,    L = (1/2)|E|^2,

where M is an invertible real n x n matrix. A start is a point W(0) for the equation W' = -grad L(W). Nullity refers to Lebesgue measure in weight space unless another space is specified. A strict saddle is a critical point whose Hessian has a negative eigenvalue. The minimum is zero since one can take W_N = M and all other weights equal to I.

**Theorem 1.** Every solution exists for all positive time, is bounded, has finite length and converges to a critical point. The following sets of starts are null.

 (a) For n = 1, the starts whose limit is not a global minimizer. This also holds for N = 2.

 (b) The starts whose limiting product has rank n - 1.

 (c) The starts whose limiting product is zero.

**Corollary 1.** For n = 2 and every N >= 3 almost every start converges to a global minimizer.

We first prove convergence and (a). We then prove (c) by estimating the change of volume along the flow. Section 5 gives a second proof for N <= 6 by conserved matrices. Sections 6 and 7 treat (b). Section 8 shows that for n = 2 and N = 7 the argument of Section 5 does not apply to two orbits of critical points, since their D images have interior.

## 2. Convergence

### 2.1 Analytic gradient flows

We use the following results with the numbering of the three layer text [1] and the four layer text [2].

**[T1] of [1].** Let phi be real analytic on an open set of R^n and p a critical point of phi. Then there are a in [1/2, 1) and c, delta > 0 with |grad phi(x)| >= c |phi(x) - phi(p)|^a for |x - p| < delta. Every solution of x' = -grad phi(x) that exists for all t >= 0 and stays in a compact subset of the domain converges to a critical point and has finite length.

**Lemma 3.3 of [2].** (Stated there for four layers. The proof uses only smoothness, global forward existence and the centre-stable manifold theorem.) For a smooth Euclidean gradient flow on the whole space with global forward existence, the set of starts converging to strict saddles is null.

For fixed t >= 0 the smooth flow map G_t is a diffeomorphism onto its open image by uniqueness and smooth dependence, using the local backward flow at the endpoint. Thus null sets have null preimages by a countable cover on which the inverse is Lipschitz. The variational equation and the determinant derivative give

 det DG_t(x) = exp(-J_x(t)),    J_x(t) = int_0^t Delta L(G_s x) ds,              (2.1)

since the derivative matrix solves Y' = -Hess L(G_t x) Y with Y(0) = I. Here Delta denotes the Euclidean Laplacian.

### 2.2 Conserved matrices

Write A_i = W_N ... W_{i+1}, B_i = W_{i-1} ... W_1, with empty products equal to I. Inserting a variation gives

 g_i = grad_{W_i} L = A_i^T E B_i^T,    W_i' = -g_i.

**Lemma 2.1.** Along the flow the matrices

 D_j = W_{j+1}^T W_{j+1} - W_j W_j^T,    1 <= j < N,

are constant. All solutions have the properties asserted in the first sentence of Theorem 1.

*Proof.* The identity W_j g_j^T = W_j B_j E^T A_j = g_{j+1}^T W_{j+1}, added to its transpose, gives equality of the two Gram matrix derivatives. Hence the squared layer norms differ by constants. Also L' = -|grad L|^2, so |F| <= |M| + (2L(W(0)))^{1/2}.

If the weights were unbounded, take a sequence of times with b = max_i |W_i| tending to infinity. Pass to a subsequence on which W_i/b -> U_i for every i. The trace identities give |U_i| = 1 for every i and conservation gives U_{i+1}^T U_{i+1} = U_i U_i^T. For Q_k = U_k ... U_1 we have

 Q_k Q_k^T = (U_k U_k^T)^k.

This holds at k = 1. Multiplying by U_{k+1} and its transpose and substituting the Gram identity proves the next equality. Thus Q_N is non-zero whereas F/b^N -> 0. This contradiction proves boundedness on the maximal forward interval. Continuation for a smooth field and [T1] of [1] finish the proof. QED

The stationary starts are null since some component of the gradient is a non-zero polynomial. Indeed L takes different values at products zero and M. We use throughout the fact that the zero set of a non-zero real polynomial is null, by induction on dimension and Fubini's theorem applied off the common zero set of its coefficients in the last variable.

**Lemma 2.2.** For every solution,

 int_0^infinity (1 + log(2+t)) |W'(t)| dt < infinity.

*Proof.* A constant trajectory satisfies the assertion. Otherwise put e(t) = L(W(t)) - L(W(infinity)), positive at every finite time by uniqueness and strict decrease. On a tail [T,infinity) the inequality of [T1] gives -e' >= c^2 e^{2a}. For a = 1/2 this gives exponential decay. For a > 1/2 integration gives

 e(t) <= (e(T)^{1-2a} + (2a-1)c^2(t-T))^{-1/(2a-1)}.

Moreover -(e^{1-a})' = (1-a)e^{-a}|W'|^2 >= (1-a)c|W'|. Thus the remaining length from t is O(t^{-b}) for some b > 0. On [2^j,2^{j+1}] the weighted integral is O((1+j)2^{-jb}), which is summable. QED

### 2.3 Width one

Write x_i = W_i. If two limit entries x_a,x_b vanish with a < b, the sum of D_j from a to b-1 gives x_b(0)^2 = x_a(0)^2. The finite union of these polynomial zero sets is null. Otherwise at most one limit entry vanishes. At the limit one can choose i with prod_{j != i} x_j non-zero. The critical equation (F - M) prod_{j != i} x_j = 0 gives F = M. This proves (a), including N = 2.

## 3. Volume near a vanishing Hessian

Put H = Hess L, h = ||H|| and j = tr H = Delta L. Since F is affine in each slot separately,

 j = |DF|_{HS}^2 = sum_i |A_i|^2 |B_i|^2 >= 0.                              (3.1)

Here the squared Hilbert Schmidt norm of a linear map is the sum of the squared lengths of its values on an orthonormal basis. In slot i the values on the matrix units are outer products of columns of A_i and rows of B_i. In particular J_x is non-decreasing.

### 3.1 Time spent in a small ball

**Lemma 3.1.** Fix an integer R >= 1, let K be the closed ball of radius R about zero, and fix alpha > 0. There are constants eta in (0,1) and C > 0, depending only on L, R and alpha, and a null set Z = Z(R,alpha) in weight space with the following property. For every x outside Z there is an integer m_0(x) >= 2 such that for every integer m >= m_0(x), with y = G_m x, the following holds. Suppose y in K, 1/m <= h(y) <= 1 and lambda_min(H(y)) <= -alpha h(y). Suppose also that |G_{m+t}x - y| <= eta h(y) for all real t in [0,T]. Then 

 h(y) T <= C(1 + log m + J_x(m)).                                            (3.2)

 Here J_x(m) >= 0 by (3.1).

*Proof.* Take a Lipschitz constant B >= 1 for H on the concentric ball of radius R+1. Put b = alpha/(2d). For a scale s = 2^{-k}, k >= 0, consider centres p in K with

 s <= h(p) < 2s,    lambda_min(H(p)) <= -alpha h(p).

Let A = -H(p). Among its eigenvalues there is one at least alpha s. In the interval [alpha s/2,alpha s] there is a gap of length at least b s with no eigenvalue in its interior. Indeed at most d-1 eigenvalues are interior and one can use the consecutive spacings including the endpoints. Write l,u for the ends of this gap. Let P project orthogonally onto the eigenspaces of A with eigenvalues >= u and Q = I-P. Then P has rank at least one, A on its range is >= u I, and A on the range of Q is <= l I.

Choose 0 < rho < 1 with 4B rho < b and 2B rho < alpha/4. Consider two solutions staying in the closed ball of radius rho s about p on [0,T]. Their difference z satisfies z' = Az + e with |e| <= B rho s |z|, by integration along the segment between them, since the whole segment lies in that ball and H is B-Lipschitz there. Put a_1 = |Pz| and a_2 = |Qz|. On the cone {a_2 <= a_1, z != 0} we have a_1 >= |z|/sqrt(2) > 0 and |e| <= sqrt(2) B rho s a_1 <= 2 B rho s a_1. Since A P z lies in the range of P and <Pz, A Pz> >= gap_u |Pz|^2, where gap_u denotes the upper end u of the gap, we get (a_1^2/2)' = <Pz, APz> + <Pz, e> >= (u - 2B rho s) a_1^2. Because u >= alpha s/2 and 2 B rho < alpha/4, this gives a_1' >= (alpha s/4) a_1 on the cone. Similarly (a_2^2/2)' <= (l + 2B rho s) a_1 a_2 on the cone, so at a point with a_2 = a_1 > 0 we get a_2' <= (l + 2B rho s) a_1. Since u - l >= b s > 4 B rho s, at such a point a_2' < a_1'. Put g = a_2 - a_1. Then g < 0 wherever a_2 = 0, and g' < 0 wherever g = 0. If g(t_0) <= 0 and g(t_1) > 0 for some t_1 > t_0, then t* = sup{t in [t_0,t_1] : g <= 0} has g(t*) = 0 and g' (t*) >= 0, a contradiction. So the cone is forward invariant. Distinct solutions never meet, so z != 0 throughout. If the initial Q projections coincide, the initial difference lies in the cone and a_1(T) >= a_1(0) exp(alpha s T/4). Since a_1(T) <= |z(T)| <= 2 rho s, the initial difference has length at most 2 rho s exp(-alpha s T/4). For each fixed initial Q projection the corresponding set of P projections has at most this diameter. Fubini's theorem bounds the volume of initial points staying in the ball through T by

 C_1 s^d exp(-alpha s T/4).                                                   (3.3)

Indeed the Q projections lie in a ball of radius rho s and dim im P >= 1. The set is closed by continuity of the flow.

At each scale choose at most C_2 s^{-d} such centres whose balls of radius rho s/2 cover the indicated points. A maximal separated set with separation rho s/2 suffices by packing disjoint balls of radius rho s/4 in the enlarged ball. Set eta = rho/4. If y satisfies the hypotheses and s <= h(y) < 2s, a stay as in the lemma is a stay in one of the larger balls. Only scales s > 1/(2m) need be considered.

For m >= 2, integers v >= 0 and k >= 0 with s = 2^{-k} > 1/(2m), put T_{m,v,s} = D(1 + log m + v)/s, where D is fixed with alpha D/4 >= 3. Let E(m,v,k) be the set of starts x with v <= J_x(m) < v+1 such that, for some centre p of scale s, the point G_m x lies in the closed set Sigma(p,s,T_{m,v,s}). That set consists of the points whose trajectories stay in the closed ball B(p, rho s) on [0, T_{m,v,s}]. By (2.1), a start set with J < v+1 that G_m maps into a measurable set of volume V has volume at most e^{v+1} V. By (3.3) and the bound C_2 s^{-d} on the number of centres,

vol E(m,v,k) <= C_1 C_2 e^{v+1} exp(-(alpha D/4)(1 + log m + v)) <= C_3 e^{-2v-2} m^{-3}.

For a given m there are at most 2 + log_2 m admissible k. Hence the sum of vol E(m,v,k) over m >= 2, v >= 0 and k is at most C_3 sum_m m^{-3}(2 + log_2 m) sum_v e^{-2v-2} < infinity. By the Borel-Cantelli lemma the set Z of starts lying in infinitely many E(m,v,k) is null. For x outside Z there is m_0(x) such that x lies in no E(m,v,k) with m >= m_0(x).

Now let x be outside Z, m >= m_0(x), and let y = G_m x satisfy the hypotheses and the stay of the lemma on [0,T]. Choose k with s = 2^{-k} <= h(y) < 2s; then s > 1/(2m) because h(y) >= 1/m. Put v = floor(J_x(m)). Suppose T >= T_{m,v,s}. Choose a centre p of scale s with |y - p| <= rho s/2. Then the trajectory stays within eta h(y) <= rho s/2 of y, hence in B(p, rho s), on [0, T_{m,v,s}]. So x lies in E(m,v,k), a contradiction. Therefore T < T_{m,v,s}, and since h(y) < 2s,

h(y) T < 2 s D (1 + log m + v)/s <= 2D (1 + log m + J_x(m)).

This is (3.2) with C = 2D. QED

### 3.2 Integrating the trace

**Proposition 3.2.** There is a null set Z_0 in weight space, depending only on L, such that the following holds for every start x outside Z_0. Write W(t) = G_t x. Suppose h(W(t)) -> 0 as t -> infinity and there are C_0 < infinity and T_0 with 

 j(W(t)) <= C_0 h(W(t))^2 for t >= T_0.                                       (3.4)

 Then J_x(infinity) < infinity.

*Proof.* Since H is symmetric, when h > 0 and j <= h/2, either -h is an eigenvalue or the eigenvalue h leaves sum at most -h/2 for the others. Thus lambda_min <= -h/(2d). Apply Lemma 3.1 with alpha = 1/(2d) for all integer radii R >= 1, discarding a countable union of null sets. Fix one remaining trajectory satisfying the assumptions. Choose K containing the trajectory and start at an integer m_0 large enough that (3.2) applies whenever h >= 1/m at an integer m >= m_0, and that (3.4), h <= 1 and j <= h/2 hold throughout the tail. Write h_m = h(W(m)), J(t) = J_{W(0)}(t), and let B >= 1 bound the Lipschitz constant of h on K.

Partition the tail successively starting at an integer m. If h_m < 1/m take just [m,m+1]. Otherwise take the first time t >= m at which the length traversed since m equals eta h_m. Such a time exists since otherwise (3.2) would hold for arbitrarily large T. End this interval at the least integer m' >= t. In the first case set m' = m+1. Continue from m'. These intervals cover the tail since the integers increase by at least one.

Write a for the length on [m,m']. In the second case m' - t < 1, so the interval [t,m'] has length less than one. In the first case the integral of h^2 on the interval is at most 2/m^2 + 2B^2 a^2. In the second case h <= (1+B eta)h_m up to t. By (3.2) the integral to t is at most

 (1+B eta)^2 C h_m (1 + log m + J(m)).

On [t,m'] the integral is at most (h_m + B a)^2. In this case h_m <= a/eta. Using the finite total length to bound a^2 by a constant times a, we obtain in both cases from (3.4)

 J(m') <= (1 + C_4 a) J(m) + C_4 (m^{-2} + a(1 + log m)).

The constants may depend on the trajectory. The sum of the additive terms is finite by Lemma 2.2, and the product of the multipliers is at most exp(C_4 sum a), finite by Lemma 2.1. Iteration bounds J at all endpoints and hence everywhere by monotonicity. QED

**Lemma 3.4.** The starts with finite J(infinity) converging to critical points form a null set.

*Proof.* Fix integers k,R >= 1 and restrict to starts with J(infinity) <= k whose trajectories stay in the closed ball K of radius R. The critical set in K is compact and null. Its open delta neighbourhood has volume tending to zero with delta. At integer time m the volume of the restricted starts mapping into that neighbourhood is at most exp(k) times its volume by (2.1). Every restricted start converging to a critical point belongs to these preimages for all sufficiently large m. Fatou's lemma for the indicators gives the same upper bound for the volume of such starts. Let delta decrease to zero and take the countable union over k,R. QED

## 4. Product zero

### 4.1 The Hessian at the limit

For i > j put

 C_ij = W_{i-1} ... W_{j+1},    G_ji = B_j M^T A_i.

Write Pre(a) = W_a ... W_1 and Suf(b) = W_N ... W_b, including Pre(0) = Suf(N+1) = I.

**Proposition 4.1.** At a critical point with F = 0 and H positive semidefinite, put p = min{a : Pre(a) = 0}. Then p <= N-2,

 A_i = 0 for i <= p,    B_i = 0 for i > p,    DF = 0,    H = 0.

Such points are precisely the tuples satisfying

 C_ij = 0 or G_ji = 0 for every i > j.                                       (4.1)

*Proof.* At F = 0 two differentiations give

 H[V,V] = |sum_i A_i V_i B_i|^2 - 2 sum_{i>j} tr(G_ji V_i C_ij V_j).

The last gradient equation and invertibility of M give B_N = Pre(N-1) = 0. Thus the quadratic form vanishes on slot N alone. Positive semidefiniteness makes every vector in that slot a kernel vector, by the spectral theorem. In a mixed term with j < N the square contributes zero. The expression tr(G V_N C V_j) vanishes for all variations only if G or C vanishes. Indeed matrix units give any specified entry of G times any specified entry of C.

For j <= p we have G_{jN} = Pre(j-1) M^T non-zero by minimality and invertibility. Thus C_{Nj} = 0. Since C_{N,N-1} = I we have p <= N-2, and A_j = W_N C_{Nj} = 0 for j <= p. For i > p the prefix B_i vanishes. Hence DF = 0. The remaining quadratic form has zero diagonal, so positive semidefiniteness gives H = 0. Testing each pair by matrix units gives (4.1).

Conversely (4.1) for i = N, j = N-1 gives Pre(N-2) M^T = 0. Thus F = 0 and p <= N-2 exists. The same argument for j <= p gives A_j = 0, and again B_i = 0 for i > p. This gives DF = 0, criticality and, by the formula and (4.1), H = 0. QED

### 4.2 A neighbourhood estimate

**Lemma 4.2.** Let W* have A_1(W*) = 0 and F(W*) - M invertible. This holds in particular at every point satisfying the conclusion of Proposition 4.1, where F = 0 and A_1 = 0. Then there are a neighbourhood U of W* and a constant C such that Delta L(W) <= C ||Hess L(W)||^2 for all W in U.

*Proof.* All estimates below are at the moving point. Shrink the neighbourhood so the least singular value of E is at least c > 0. For i > 1 differentiate g_1 = A_1^T E in slot i in direction V. The result is

 C_{i1}^T V^T A_i^T E + A_1^T A_i V B_i.                                    (4.2)

The operator norm of the first map on Frobenius spaces is ||C_{i1}|| ||A_i^T E||. In general the norm of V -> U V Z is ||U|| ||Z|| by testing a rank one matrix made from maximizing singular vectors, and transposition is an isometry. Thus the first norm is at least c ||C_{i1}|| ||A_i||. The second is at most

 ||A_1|| ||W_1|| ||C_{i1}|| ||A_i||,

since B_i = C_{i1} W_1. At the centre A_1 = 0. By shrinking again we make ||A_1|| ||W_1|| <= c/2. The whole map (4.2) is a block of H. The reverse triangle inequality gives

 ||C_{i1}|| ||A_i|| <= 2h/c,    i > 1.

Consequently ||A_i|| ||B_i|| <= 2||W_1|| h/c for i > 1. For i = 1 use the estimate with i = 2 and A_1 = A_2 W_2, C_{21} = I to get ||A_1|| <= 2||W_2|| h/c. All layer norms are locally bounded and |U| <= sqrt(n) ||U||. Equation (3.1) gives the result. QED

**Proof of Theorem 1(c).** Discard the null set of starts converging to strict saddles by Lemma 3.3 of [2]. For a remaining limit with F = 0, Proposition 4.1 gives h -> 0 and Lemma 4.2 gives (3.4) on a tail. Proposition 3.2 and Lemma 3.4 exclude these starts up to a null set. The exceptional set in Proposition 3.2 is independent of the limiting point and of the constant in (3.4). QED

## 5. A second proof for N <= 6

The same conserved matrices are used in [3] for the homogeneous cost <G, W_N ... W_1>, to exclude limits with two vanishing layers and, for square layers, limits with two vanishing products of neighbouring layers, up to one exceptional pattern.

### 5.1 Exceptional values of the conserved matrices

Write Sym for the Euclidean space of symmetric n x n matrices, with Lebesgue measure in the independent entries. Put D = (D_1,...,D_{N-1}).

**Lemma 5.1.** If Z is null in Sym^{N-1}, then D^{-1}(Z) is null. Almost every start has all D_j invertible.

*Proof.* Take W_i = c_i I with the c_i positive and distinct. Then D_j = (c_{j+1}^2 - c_j^2)I and

 dD_j[V] = c_{j+1}(V_{j+1} + V_{j+1}^T) - c_j(V_j + V_j^T).

Starting with V_1 = 0 we may prescribe the outputs successively by solving for symmetric V_{j+1}. Thus some maximal minor of dD is a non-zero polynomial. Its zero set is null. Elsewhere the inverse function theorem supplies coordinates consisting of D and complementary coordinates. Enlarge Z to a Borel null set. Its product with the complementary space is null by Fubini on bounded boxes and countable union. The inverse coordinate maps preserve nullity by local Lipschitz continuity and countable covers. This proves the first assertion. The product of the determinants of D_j is non-zero at the same example, proving the second. QED

Call j a zero product index if W_{j+1} W_j = 0.

**Lemma 5.2.** Outside a null set of starts the limit has no two zero product indices j < k with k >= j+2. If k = j+1 are two such indices then W_{j+1} = 0 at the limit.

*Proof.* For a symmetric matrix H write H^+,H^- for its positive and negative parts, both positive semidefinite, so H = H^+ - H^-. At a zero product index j the two Gram matrices W_{j+1}^T W_{j+1} and W_j W_j^T have product zero in both orders. Their ranges are orthogonal, so these are D_j^+ and D_j^- respectively. Always tr D_i = |W_{i+1}|^2 - |W_i|^2.

If k >= j+2 the two indices give

 tr D_j^+ + sum_{i=j+1}^{k-1} tr D_i - tr D_k^- = 0

by telescoping. Translation of D_{j+1} by sI changes the left side by ns. If k = j+1 and W_{j+1} is non-zero, we have instead

 tr D_j^+ = tr D_{j+1}^- > 0.

On translating D_j by sI its positive trace is sum_i max(lambda_i+s,0) for its original eigenvalues lambda_i. Each positive value occurs at most once. In both cases the stated set in Sym^{N-1} is Borel by continuity of eigenvalues and has at most one point on each line parallel to the specified translation. Fubini in linear coordinates gives nullity. Conservation, continuity at the limit, Lemma 5.1 and finite union prove the claim. QED

### 5.2 The possible indices

Exclude the null sets of Lemmas 5.1 and 5.2 and the starts converging to strict saddles. At a limit with F = 0 define p as in Proposition 4.1 and q = max{b : Suf(b) = 0}. We have

 p <= N-2,    q >= 3,    W_{N-1} ... W_{p+1} = 0,    W_{q-1} ... W_2 = 0.    (5.1)

Indeed the first product is C_{Np} from the proof of Proposition 4.1. Apply that proof also to the reversed tuple of transposes with target M^T, an isometry preserving the loss, to obtain the other assertions.

A zero layer has invertible neighbours wherever they exist, by invertibility of the corresponding D_j. If p = N-2 then W_{N-1} = 0, hence W_{N-2} is invertible and Pre(N-3) = 0, impossible. Reversal gives

 p <= N-3,    q >= 4.

This excludes N = 3. For N = 4 we have W_1 = W_4 = 0, forcing W_2,W_3 invertible although W_3 W_2 = 0. For N = 5 the indices 1 and 4 are zero product indices by Pre(2) = Suf(4) = 0.

For N = 6 there are nine pairs.

 (i) For (1,5),(1,6),(2,5),(2,6) the indices 1 and 5 follow from Pre(2) = Suf(5) = 0.

 (ii) For (3,4) the indices 2 and 4 follow from (5.1).

 (iii) For (3,5) we have W_5 W_4 = W_6 W_5 = 0. Lemma 5.2 forces W_5 = 0. Hence W_4 is invertible and W_4 W_3 W_2 = 0 gives the indices 2 and 4.

 (iv) For (3,6) we have W_6 = 0, so W_5 is invertible and W_5 W_4 = 0 forces W_4 = 0. Thus W_3 is invertible and Pre(3) = 0 contradicts minimality.

 (v) For (1,4) we have W_1 = 0, so W_2 is invertible and W_3 W_2 = 0 forces W_3 = 0. Thus W_4 is invertible and Suf(4) = 0 contradicts maximality.

 (vi) For (2,4) the indices 1 and 2 force W_2 = 0. Hence W_3 is invertible and W_5 W_4 W_3 = 0 gives the indices 1 and 4.

All separated pairs contradict Lemma 5.2. This proves (c) for these depths independently of Section 3. QED

## 6. Coordinates at a critical point

### 6.1 Singular spaces

At a critical point W* let P and Q be the orthogonal projectors onto the column space of A_1 and the row space of B_N respectively, evaluated there. The outer gradient equations give PE = EQ = 0. Since PF = FQ = F, we have

 F* = PM = MQ.

By invertibility both projectors have rank r = rank F*. The map M takes im Q isomorphically to im P and ker Q isomorphically to ker P. Taking orthonormal singular bases of the two restrictions gives

 M = diag(Lambda,T),    F* = diag(Lambda,0),

with Lambda = diag(s_1,...,s_r) and T = diag(t_1,...,t_m) positive diagonal, m = n-r. For r = n this already gives F* = M. Orthogonal changes of basis in the input, hidden and output spaces preserve the Euclidean metric on weights and the loss when M is expressed in the new outer bases.

### 6.2 An exact product

**Proposition 6.1.** Suppose 0 < r < n. There are analytic coordinates (u,z,X) near W*, with X_i of size m x m, such that

 u = (F_11 - Lambda,F_12,F_21),    dim z = (N-1)(r^2 + 2rm),
 Psi = X_N ... X_1,    w(u) = u_21 (Lambda + u_11)^{-1} u_12,
 F_22 = Psi + w(u),    L = |u|^2/2 + |Psi + w(u) - T|^2/2.                    (6.1)

Throughout the chart rank W_i = r + rank X_i. At W* we have u = 0 and Psi = 0.

*Proof.* Choose the first r basis vectors at each hidden vertex to span the image of the first r input coordinates under the corresponding prefix at W*. This image has dimension r since the whole product is injective there. At W* every layer and every prefix has invertible leading block and zero lower left block. Invertibility persists nearby.

For a matrix B with invertible leading block put

 R_B = B_11,    beta_B = R_B^{-1} B_12,    gamma_B = B_21 R_B^{-1},
 S_B = B_22 - B_21 R_B^{-1} B_12.

These blocks are coordinates since

 B = L_B D_B U_B,
 L_B = [[I,0],[gamma_B,I]],    D_B = diag(R_B,S_B),    U_B = [[I,beta_B],[0,I]].

Here D_B is only a factor of B. For two matrices B,C with leading blocks of B,C,BC invertible, multiplication gives

 R_{BC} = R_B (I + beta_B gamma_C) R_C,
 S_{BC} = S_B (I + gamma_C beta_B)^{-1} S_C.

Indeed the outer factors L_B,U_C leave the leading block and Schur complement unchanged by block row and column addition. For the middle product D_B U_B L_C D_C the Schur complement has between S_B and S_C the factor I - gamma_C (I + beta_B gamma_C)^{-1} beta_B, which gives I on multiplication by I + gamma_C beta_B.

Use subscripts i for the factors of W_i in this proof and put P_i = W_i ... W_1. Define

 X_1 = S_1,    X_i = S_i (I + gamma_{P_{i-1}} beta_i)^{-1} for i >= 2.

Then S_F = Psi and rank W_i = r + rank S_i = r + rank X_i. Keep as z the blocks R_1,...,R_{N-1}, beta_2,...,beta_N and gamma_1,...,gamma_{N-1}. From X,z recover S_i in order by right multiplication. Indeed the first r columns of P_j for j < N are W_j ... W_2 [I; gamma_1] R_1 with empty product at j = 1. The slope cancels R_1 and needs none of beta_1,R_N,gamma_N. All inverses exist near the centre since the slopes there vanish.

Let H_0 be the product obtained by taking U_N, then the factors W_{N-1} down to W_2, then L_1. It is now known. We have F = L_N D_N H_0 D_1 U_1 and F_11 = R_N (H_0)_{11} R_1, so (H_0)_{11} is invertible. With F_11 = Lambda + u_11 solve

 R_N = F_11 R_1^{-1} (H_0)_{11}^{-1},
 beta_1 = F_11^{-1}(u_12 - R_N (H_0)_{12} S_1),
 gamma_N = (u_21 - S_N (H_0)_{21} R_1) F_11^{-1}.

These formulas give the analytic inverse. The definition of S_F proves (6.1) and the centre values follow from F*. QED

### 6.3 Tied singular values

**Proposition 6.2.** Suppose 0 < r < n. If some t_k > s_i then W* is a strict saddle. There is an analytic chart (u,z,X) at W*, in which u lies in a linear subspace U_0 of the space of u in (6.1) with its induced Euclidean norm, z contains one rotation angle for each tied pair t_k = s_i, and the X_i are m x m, such that L = |u|^2/2 + |Psi + w(u) - T|^2/2 with Psi and w as in (6.1). Here U_0 is the common zero set of the functions u -> ((u_21)_{ki} + (u_12)_{ik})/2 over the tied pairs. Without ties U_0 is the whole space and no angles occur. The blocks in (6.1) describe the representative W~ obtained by undoing the outer rotation O. In the fixed input and output bases F(W) = O F(W~) O^T. Since O M O^T = M, the loss has the same value at W and W~. The layer ranks and product rank are unchanged. All nearby critical points are given by u = 0, arbitrary z and critical X for |Psi - T|^2/2. At these points Psi = 0 and the product rank is r. If t_k <= s_i for all i,k the Hessian in u is positive definite near the centre.

*Proof.* In (6.1) the partial gradient in u vanishes at u = 0 for every z,X since Dw(0) = 0. There are no mixed Hessian terms with u there. At Psi = 0 the Hessian in u on b equals

 |b|^2 - 2<T,b_21 Lambda^{-1} b_12>.

It is the sum of |b_11|^2 and the forms x^2 + y^2 - 2(t_k/s_i)xy with x = (b_21)_{ki}, y = (b_12)_{ik}. The eigenvalues of each pair are 1 +/- t_k/s_i. At critical points Hessians are congruent under coordinate changes, proving the strict saddle assertion.

For each tied pair t_k = s_i set kappa_{ki} = ((u_21)_{ki} + (u_12)_{ik})/2. These are independent linear functions of u. On their common zero set take a representative W~. Let B be skew symmetric with B_{r+k,i} = theta_{ki} = -B_{i,r+k} for each tied pair and remaining entries zero. Put O = exp B. Since B commutes with M, the map

 (theta,W~) -> (O W~_N,W~_{N-1},...,W~_2,W~_1 O^T)

preserves the loss at W~ and takes its product to O F(W~) O^T. At (0,W*) the product derivative in the angle directions is B F* - F* B, with both cross entries of a tied pair equal to s_i theta_{ki}. Thus the derivative of kappa on these directions is invertible and on the slice tangent it is zero. At zero angle the map on the slice is inclusion. The dimensions add up, so the analytic inverse function theorem applies.

Include the angles in z and use orthonormal coordinates in the restricted u space. Each tied pair now gives 4x^2 since y = -x. The restricted Hessian in u is invertible at the centre, positive definite under the stated inequalities and then positive definite nearby by continuity. The same statements hold without a slice if there are no ties. The implicit function theorem gives u = 0 as the unique nearby solution of the partial equation. The remaining equations are exactly those for X in the statement. Near the centre Psi - T is invertible. At u = 0 the first residual gradient equation is (X_N ... X_2)^T (Psi - T) = 0, giving Psi = 0. The representative has product diag(Lambda,0), and rotation preserves ranks. QED

## 7. A single discarded singular value

### 7.1 Two results on secants

We use the following statements.

**Section 3.1 and Theorem 3.6 of [1].** Let U be open in R^n, L on U real analytic, and S an analytic embedded submanifold of U consisting of critical points of L, such that H_q = Hess L(q) is positive semidefinite for q in S and has the same rank for all q in S. Put K_q = ker H_q and for v in K_q put C_v(a,b) = D^3 L(q)[v,a,b] on K_q, C_v(a) = C_v(a,a). Let Omega(S) be the set of starts x_0 in U whose solution of x' = -grad L(x) exists on [0, infinity), stays in U, is non-constant and converges to a point q of S. For x_0 in Omega(S) put rho(t) = |x(t) - q| and let sigma(t) be the length of the orbit after time t.

 (a) The secants (x(t) - q)/rho(t) converge to a unit vector v_infty and sigma(t)/rho(t) -> 1.

 (b) Assume dim K_q > dim S for q in S. Then there is a null set Z such that every x_0 in Omega(S) outside Z has v_infty in K_q and C_{v_infty} positive semidefinite on K_q (that is, C_{v_infty}(a) >= 0 for all a in K_q). If v_infty is tangent to S then C_{v_infty} = 0.

**Theorem 2.1 of [2]** (for a leading form with constant coefficients). Let L be smooth on an open Euclidean set and consider W' = -grad L(W). Let phi(W) = (v,b), b = (z,xi), be smooth coordinates near p, with phi(p) = (0,z_0,0). Let the dimensions of v,z,xi be a,d,k respectively, k >= 1. Either a or d may vanish. Put U = L o phi^{-1} - L(p). Suppose locally

 U_v(0,b) = 0,    U_vv(phi(p)) > 0,
 f(b) := U(0,b) = P(xi) + O(|xi|^{ell+1}),

where P is a homogeneous polynomial of degree ell >= 3 and the remainder is uniform in z. Let |e| = 1 and suppose Hess P(e) has a negative eigenvalue. There are eps_1, eps_2 > 0 such that the following set of starts is null. The solutions stay in B(p,eps_1) for all forward time, converge to a point of S = {v = 0, xi = 0}, and have xi eventually non-zero with xi/|xi| -> nu and |nu - e| < eps_2.

**Corollary 2.2 of [2].** In a fixed chart satisfying the assumptions of Theorem 2.1 along the base S, consider solutions converging to q in S with unit secant limit V in the original Euclidean space. The starts with Y = Dxi(q)V != 0 and Hess P(Y) having a negative eigenvalue are null.

### 7.2 Vanishing factors

For n = 1 part (a) suffices. Suppose n > 1, r = n-1 and T = [s]. Exclude strict saddle limits by Lemma 3.3 of [2]. By Proposition 6.2 we may assume s <= s_i for all i and use (6.1) with the slice when needed. The X_i are scalars. Shrink the chart so |Psi| < s. At u = 0 the remaining equations are

 (Psi - s) prod_{j != i} X_j = 0 for all i.

They hold exactly when at least two factors vanish. With exactly two zeros a,b the residual Hessian on a variation h is -2s c h_a h_b where c is the non-zero product of the other factors. This has both signs. With at least three zeros the residual Hessian vanishes, and the full Hessian in the chart is positive definite in u and zero on the other coordinates, with no mixed terms.

For each ell >= 3 let S_ell consist of the critical points of product rank n-1 with positive semidefinite Hessian and exactly ell layers of rank n-1. Near a point of S_ell let Z be its set of zero factors. These are precisely the rank deficient layers. Keep all other factors non-zero in the chart and choose b_0 in Z. Use the coordinates

 xi_{b_0} = X_{b_0} prod_{i outside Z} X_i,    xi_b = X_b for b in Z other than b_0.

Adjoin all X_i outside Z to z, writing the enlarged coordinate as z'. This is an analytic change with inverse given by division in slot b_0. Put Pi = prod_{b in Z} xi_b. In the new coordinates phi = (u,z',xi) the loss is

 Lt = |u|^2/2 + (Pi + w(u) - s)^2/2.                                         (7.1)

In particular it is independent of z'. The local part S of S_ell is exactly {u = 0, xi = 0}. Indeed no further layer can lose rank here and all ell designated layers must have rank n-1. Conversely every point of this base has the required ranks and Hessian. Thus S is analytic embedded, the Hessian rank on it is dim u and its kernel has dimension dim S + ell. Shrink the charts as needed and choose countably many covering S_ell by second countability.

### 7.3 Excluding the secants

Each S is an analytic embedded submanifold of the weight space, since the chart domain is open. It consists of critical points of L with positive semidefinite Hessian of rank dim u, whose kernel has dimension dim S + ell > dim S. Apply Section 3.1 and Theorem 3.6 of [1] to each such S with U the whole weight space. Discard stationary starts and the countably many exceptional null sets. For a solution converging to q in S put R = |W(t) - q|. Its physical unit secant limit V belongs to ker H(q) and the remaining length is at most 2R eventually. By Hessian congruence,

 Dphi(q)V = (0,Y_z,Y),    xi(W(t)) = R Y + o(R).

With v = u, (7.1) gives Lt_v(0,z',xi) = 0 identically and the positive definite v Hessian on S. At v = 0 subtracting s^2/2 leaves

 P(xi) + Pi^2/2,    P(xi) = -s Pi.

The remainder has order 2 ell uniformly in z'. If all coordinates of Y are non-zero, Hess P(Y) has zero diagonal and each off-diagonal entry is -s times the product of the remaining entries. It is non-zero with trace zero and thus has a negative eigenvalue. Corollary 2.2 of [2] excludes these starts up to a null set in each chart.

Otherwise let I be the support of Y. Give each b in I weight w_b = 1 and each b outside I in Z weight w_b = -|I|/(ell - |I|), using cardinalities. Their sum is zero. For g = grad Lt at the moving coordinates we have exactly

 xi_b g_b = Pi (Pi + w(u) - s),    sum_{b in Z} w_b xi_b g_b = 0.

This is polynomial differentiation in xi at fixed u,z' and requires no division by a factor. Dividing the sum by R and using the expansion gives <g_xi,Y> = o(|g|), also when I is empty. Since g_{z'} = 0 and the chart differential is smooth and invertible,

 <grad L(W),V> = <g,Dphi(W)V> = <g_xi,Y> + O(R)|g| = o(|grad L(W)|).

Integrating from t to infinity gives <W(t) - q,V> = o(R), since the supremum of the absolute pairing divided by the speed on the tail tends to zero and the tail length is at most 2R. The secant limit gives instead R(1 + o(1)). This contradiction finishes (b) by countable union over the charts and the finitely many ell. QED

**Proof of Corollary 1.** Theorem 1 excludes ranks zero and one outside a null set when n = 2. Section 6.1 gives F* = M at rank two. QED

## 8. The conserved matrices at width two and depth seven

The following result describes the scope of the second proof in Section 5. Take n = 2 and N = 7. Put a_1 = W_1 M^T, a_i = W_i for i > 1, so that

 Phi = <M,F> = tr(a_7 ... a_1).

Read slots cyclically in increasing order. The group of invertible changes of basis at the seven vertices acts by a_i -> R_i a_i R_{i-1}^{-1}, with R_0 = R_7. An orbit means an orbit for this action in the a coordinates. The map D is always evaluated on the corresponding weights W.

**Proposition 8.1.** Let n = 2 and N = 7. Then the D images of all points of Proposition 4.1, with the exception of two orbits, lie in a null subset of Sym^6. For each of these two orbits the D image contains a non-empty open set. In the first orbit the three consecutive groups of slots

 (7,1),    (2,3,4),    (5,6)

have zero products. The first and last matrices of each group have rank one and the interior matrix of the triple is invertible. Across each junction of groups the adjacent product is non-zero. The second orbit has groups (7,1),(2,3),(4,5,6) with the same conditions. On each orbit the radical of the cubic term of L is exactly the orbit tangent, of dimension 19.

### 8.1 The possible groups

*Proof.* By (4.1), deleting any two slots leaves at least one of the two intervening products zero. Indeed if j > 1 in (4.1) the complementary product through slot 1 is B_j M^T A_i. For j = 1 the complementary product is A_i, whose vanishing is equivalent to that of M^T A_i. The other product is C_ij. Conversely the deletion condition implies (4.1).

In any proper consecutive segment a zero product requires either a zero matrix or a pair of rank one matrices with only invertible matrices between them whose inclusive product vanishes. This follows by writing each rank one matrix as a non-zero column times a non-zero row. The total product, up to invertible end factors, is the outer product of the last column and the first row multiplied by the intervening scalar pairings. Call the singletons and inclusive intervals just described the minimal zero intervals. Deleting any two slots must leave at least one minimal zero interval untouched.

Exclude the null set of D values given by singular D_j and the relations of Lemma 5.2. These exclusions are in the target space itself. In particular two distinct zero layers are impossible, since they would give a zero sum of consecutive traces between them, another null hyperplane which we also exclude. A zero layer has invertible neighbours along the ordinary line of weights. A zero pair in consecutive slots j,j+1 with 1 <= j <= 6 is an ordinary zero product index, since right multiplication by M^T in slot 1 preserves vanishing.

Suppose first there is one zero layer. On deleting it, the remaining minimal zero intervals lie on a line and cannot all be met by one more slot. Thus two are disjoint, since pairwise intersecting intervals on a line have a common point by comparing the largest left endpoint with the smallest right endpoint. Neither can use a forced invertible neighbour at an end of the line, since its endpoints must have rank one. If the zero is interior in the ordinary order, only four slots remain available after removing both neighbours. Both intervals must have length two and at least one is an ordinary zero pair. This is impossible by Lemma 5.2 since that pair is disjoint from the zero and its neighbours. If the zero is at an outer end, at most five slots remain after removing the one forced neighbour. Neither interval can cross from 7 to 1, and at least one must have length two, again impossible.

Now all singular matrices have rank one. There is at most one ordinary zero pair by Lemma 5.2. There is at most one other zero pair, across slots 7 and 1. List the singular slots in cyclic order. Each minimal zero interval joins consecutive singular slots, and two such intervals can meet only at a common endpoint. There must be at least three singular slots, since deleting all singular slots if there are at most two leaves only invertible matrices.

If some consecutive singular slots do not form a minimal zero interval, the selected edges on this cyclic list form disjoint paths. On a path of k edges the minimum number of vertices meeting all edges is ceil(k/2), also the maximum number of disjoint edges, by taking alternate vertices and alternate edges respectively. A slot in the interior of an interval can always be replaced by an endpoint when meeting intervals. Hence at least three disjoint intervals are needed. If all edges are selected and there are l singular slots, the minimum number meeting them is ceil(l/2) by the degree bound and alternate vertices. Thus l >= 5. At most two intervals have length two, so at least l-2 invertible slots are required, exceeding 7-l. This rules out the cycle case.

Three disjoint intervals therefore fit in seven slots, with at most two of length two and all of length at least two. The lengths must be 2,2,3 and one pair must cross from 7 to 1. The other five slots split in just the two orders stated. No additional interval is possible, since every junction is an ordinary adjacent pair and a further zero pair is excluded. Conversely the three disjoint intervals imply the deletion condition.

### 8.2 Orbits and the cubic

At each junction choose the first basis vector on the image line of the incoming matrix and the second on the kernel line of the outgoing matrix. They are independent by the junction condition. In the interior of each group take as first vector the image of the first vector from its starting junction and as second vector a lift of the first vector at the ending junction under the last matrix, transporting through the invertible middle matrix if present. The zero product makes the first vector span the kernel of the last matrix after transport. Thus the group has matrices E_11,E_12 in order, with I inserted between them for a triple, where E_ij denotes a matrix unit. This proves transitivity in each case. The position of the invertible slot distinguishes the orbits.

The choices can be made smoothly locally on the indicated locus. For an image line take a column remaining non-zero, and for a kernel line take a perpendicular vector to a row remaining non-zero. A lift is obtained by dividing the required component by a non-zero entry in its row and setting the other input component to zero. The locus is a smooth manifold of codimension nine. Indeed the six rank one conditions each have codimension one by the determinant derivative. On these rank one manifolds each zero group imposes one further scalar equation, the intervening pairing. It has non-zero differential by varying the last row factor against the non-zero transported column. The three groups have disjoint variables and the other conditions are open. Thus the tangent has dimension 28 - 9 = 19, and the smooth basis choices also realize each tangent by differentiating a change of basis.

Write U_i for the first variation of the product of group i, in cyclic order, in the chosen bases. Its range is exactly

 U_i = [[x_i,y_i],[z_i,0]].

Indeed varying the last matrix gives an arbitrary first column and varying the first gives an arbitrary first row. The middle variation, if present, adds only to the top left entry. The three variations are independent. Their joint kernel has dimension 19 and contains the orbit tangent since all three group products remain zero. Hence the two spaces coincide.

At the point in question F = DF = 0, so |F|^2/2 contributes nothing to degree three. The cubic term is -tr(U_3 U_2 U_1), since all three products vanish at the centre. Apart from the sign this is

 x_1 x_2 x_3 + x_3 y_2 z_1 + x_1 y_3 z_2 + x_2 y_1 z_3.

Its radical, the set of directions with identically zero directional derivative, is zero in these nine coordinates. The coefficients of the products of two x variables first force all x components of the direction to vanish. The six remaining mixed monomials in the derivative are distinct and force all other components to vanish. Pulling back gives exactly the joint kernel above. In the original weights this computation uses the invertible linear change in slot 1, which carries the radical and tangent together.

### 8.3 Open images

It remains to show that both orbits really have open subsets in their D images. For the first take

 W_i = sqrt(b_i) u_i v_i^T for i != 3,    W_3 = R,

where b_i > 0, the vectors are unit vectors and R is invertible. Impose

 v_1^T M^T u_7 = 0,    v_4^T R u_2 = 0,    v_6^T u_5 = 0.

The first condition can always be arranged using only v_1,u_7, absent from D. Require the three junction pairings v_2^T u_1, v_5^T u_4, v_7^T u_6 to be non-zero. Independent orthogonal changes at the six hidden vertices conjugate the six D_j independently. At simple spectra this supplies one tangent direction for each matrix, spanning the kernel of its trace and determinant differential, as seen in an eigenbasis. It suffices to obtain independent variations of the twelve traces and determinants.

First D_5 has eigenvalues b_6,-b_5, freely variable. Next D_4 is the difference of two rank one Gram matrices with coefficients b_5,b_4, and D_6 has coefficients b_7,b_6. In general with coefficients a,b and angle theta between the unit vectors the trace and determinant are a-b and -ab sin^2 theta. Hence with one coefficient fixed the other coefficient and the angle give two independent variations at theta = pi/4. Use this angle at all three junctions. This gives the four invariants of D_4,D_6 using b_4,b_7 and their junction angles, leaving b_5,b_6 fixed.

For D_2,D_3 take R = diag(sqrt(A),sqrt(B)), A,B positive and distinct, u_2 = (cos t,sin t)^T and v_4 a unit perpendicular to R u_2. Set

 S = A+B,    p = AB,    q = A cos^2 t + B sin^2 t.

These are local coordinates in A,B,t at A = 1, B = 3, t = pi/4 since A != B and the t derivative of q is non-zero. The matrices are R^T R - b_2 u_2 u_2^T and b_4 v_4 v_4^T - R R^T. Their traces and determinants are respectively

 S - b_2,    p - b_2(S-q),    b_4 - S,    p - b_4(S-p/q).

Indeed for any unit vector v the determinant of diag(A,B) - b v v^T is p - b(B v_1^2 + A v_2^2). Changing the sign of the whole matrix preserves its determinant in dimension two. For u_2 the factor of b is S-q. For v_4 = (-sqrt(B) sin t,sqrt(A) cos t)^T/sqrt(q) it is

 (B^2 sin^2 t + A^2 cos^2 t)/q = (S q - p)/q.

With b_4 fixed the traces determine S,b_2. The determinant derivatives in p,q have rows (1,b_2) and (1+b_4/q,-b_4 p/q^2). Their determinant is strictly negative. For example take b_4 = b_2 = 2 and the other b_i equal to one. Both matrices have simple spectra since their off-diagonal entries are non-zero.

Finally D_1 has coefficients b_2,b_1 and its two invariants vary independently with b_1 and the remaining junction angle. All choices of angles here are independent because u_i and v_i belong to different vertices and can be prescribed separately. The successive groups of variables leave earlier invariants fixed. All spectra are simple at the chosen point and the differential onto Sym^6 is surjective. The submersion theorem gives an open subset. Reversing the weights and transposing them takes the target to M^T and D_j to -D_{7-j}. It exchanges the two patterns, since the outer condition becomes the transpose of W_1 M^T W_7 = 0. Applying the first construction to M^T gives the second for M. This proves Proposition 8.1. QED

## References

[1] Gradient flow of a three-layer linear network: almost every start converges to a global minimizer.

[2] Gradient flow of a four-layer linear network with arbitrary widths: almost every start converges to a global minimizer outside the regime (E).

[3] Y. Shmalo. Avoiding degenerate saddles of the homogeneous cost of deep linear networks (2026). doi:10.5281/zenodo.24272919.
