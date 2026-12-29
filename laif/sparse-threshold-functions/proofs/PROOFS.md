# Sparse linear threshold functions: number, VC dimension, discriminant dimension

The questions are stated in Section 10.2 of [1].

**Definitions (as in [1]).** T(n) = T(n,1) is the set of f: {0,1}^n -> {0,1} of the form f(x) = 1 iff w.x + b > 0.
A function is p-sparse if it has **exactly** p2^n true points (sparse vectors in [1] are those that contain pn ones).
Write N = 2^n, T_M = T_M(n) for the threshold functions with exactly M true points (so T_p = T_{pN}), and T_{<=M} for "at most M".
We identify f with its set of true points. {-1,1}^n gives the same classes. h is binary entropy, log is log2, |x| is Hamming weight, x' is the antipode of x.
f is always represented by an affine l with l > 0 on f and l < 0 off f (shift b a little). f -> complement maps T_M onto T_{N-M}.
Translations x -> x+s (mod 2) and coordinate permutations preserve T_M.

## 0. Answers

1. **Count (Theorem 1).** Uniformly in 1 <= M <= N/2:  log|T_M(n)| = n log M + o(n^2), and the same for T_{<=M}. Every M in 0..N is attained.
   So phi(c) = lim log|T_p|/n^2 at p = 2^{-cn} equals **1-c** for c in (0,1] for "exactly", and for c in [0,1] for "at most"; here M = floor(p2^n).
   For M = 2^{o(n)} this says only log|T_M| = o(n^2).
   For every fixed p in (0,1), log|T_p| = n^2(1+o(1)); for non-dyadic p read M = floor(p2^n).
   Equivalently log|T_p| = n^2 - n log(1/min(p,1-p)) + o(n^2): a fraction p^n, up to 2^{o(n^2)}, of the threshold functions is p-sparse (p <= 1/2).
2. **First conjectured formula** 2^{n^2} C(N,pN)/2^N. On the scale log ~ n^2 it is right iff |p-1/2| = o(n 2^{-n/2}).
   For every fixed p != 1/2 it tends to 0, while |T_p| = 2^{n^2(1+o(1))}. At p = 1/2 the exponent n^2 is right, but the factor C(N,N/2)/2^N ~ 0.8*2^{-n/2}
   is not the fraction |T_{1/2}|/|T(n)|, which is at most 1/(2^{n-1}+1).
3. **Second conjectured formula** C(D, pD), D = D(T(n)). D(T(n)) = 2^n, so the formula is the number of all p-sparse functions.
   Equality holds iff M = pN is in {0,1,N-1,N}. For 2 <= M <= N/2 even the logarithms differ, by a factor at least 2-o(1).
   With n^2 in place of D the exponent would be h(p)n^2, also different for each fixed p != 1/2.
4. **VC dimension (Theorem 3), exact for all M.** For 1 <= M <= N/2: VC(T_M) = VC(T_{<=M}) = min(n,M) if M <= 3, and min(n,M-1) if M >= 4.
   VC(T_M) = VC(T_{N-M}), and VC(T_{<=M}) = n+1 for M > N/2. So VC(T_p) = n for every fixed p in (0,1) and n large; it is never n+1.
5. **Discriminant dimension (Theorem 4).** D(T(n)) = D(T_{<=M}) = 2^n (M >= 1). D(T_{1/2}) = 2^{n-1}. For fixed p != 1/2 and n large, 2^n-4 <= D(T_p) <= 2^n-1,
   with exact values in most cases.
   The value 2^n given in [1] for all p-sparse functions holds for "at most"; for "exactly" it is 2^n-1 (0 < M < N), since two different M-sets differ in at least two points.
6. **Four vertices.** Besides the faces mentioned in [1], a vertex with three of its neighbours is separable too.
   The count is |T_4| = C(n,2)2^{n-2} + C(n,3)2^n (n >= 3); for n = 3 it is 6+8 = 14.

## 1. Elementary facts

**F1 (pairs).** If x,z in f have distance e >= 1, the subcube [x,z] splits into 2^{e-1} pairs {u,v} with u+v = x+z (real sum); l(u)+l(v) = l(x)+l(z) > 0,
so f contains at least one of each pair, and both of {x,z}. Hence |f| >= 2^{e-1}+1.

**F2 (connected).** f in T(n), nonempty, is connected in the cube graph. *Proof.* Let x* maximize l. From x in f change the coordinates in which x differs from x*, one by one;
l never decreases. QED

**F3 (self-dual).** f in T_{N/2} iff f in T(n) contains exactly one of x, x' for each x; |T_{N/2}(n)| = |T(n-1)|. *Proof.* Let c be the centre of the cube, l(x)+l(x') = 2l(c).
If l(c) > 0 each pair has at least one true point, so exactly one when |f| = N/2; l(c) < 0 is symmetric; l(c)=0 is clear. Then l-l(c) also represents f: x in f gives l(x) > 0 > l(x'), so l(x)-l(c) = (l(x)-l(x'))/2 > 0.
Such f is determined by its restriction to x_n = 1, and with +-1 coordinates each a.x+b (nonzero on the cube) is the restriction of the odd form a.x+b x_n. QED

**F4 (interpolation).** Let S be a set of cube points and A a subset. The set of numbers |f|, over f in T(n) with f∩S = A, is an interval of integers (or empty).
*Proof.* The l with l > 0 on A, < 0 on S\A form an open convex set in R^{n+1}. Join two of its points, which may be chosen off all hyperplanes H_x = {l: l(x)=0}, by a path that is generic, so that it crosses the H_x (pairwise distinct) one at a time.
Each crossing changes |f| by 1. QED With S empty: every M in 0..N is attained.

**F5 (small counts).** |T_1| = N, |T_2| = nN/2, |T_3| = C(n,2)N, |T_4| as in 0.6. *Proof for 4.* By F2, f is a connected 4-set: a star, a face, or a path x, x+a, x+a+b, x+a+b+c in three different directions
(a path with a repeated direction spans a face). The last violates F1 for its end points (it needs 5 points). A face is given by fixing n-2 coordinates. The star {0,e1,e2,e3} is x1+x2+x3+2(x4+...+xn) <= 1. QED

## 2. The number of p-sparse threshold functions

**Theorem 1.** (a) For all n >= 1 and 1 <= M <= N: |T_{<=M}(n)| - 1 <= 2 [2(n+1)^4 M]^n, so log|T_{<=M}| <= n log M + O(n log n).
(b) For each eps > 0 there is n0 with |T_M(n)| >= 2^{n log M - eps n^2} for all n >= n0 and 1 <= M <= N/2.

### 2.1 Upper bound

*Proof of (a).* Let f be nonempty, |f| <= M. After a translation (2^n choices) f = {w.x <= t} with all w_i >= 0. Then 0 in f, t >= 0; raise t slightly to get t > 0 and scale to t = 1.
Define w~_i = floor(n^2 w_i)/n^2 if w_i <= 1 and w~_i = 2 if w_i > 1. Let F = {x: w~.x <= 1}. There are at most (n^2+2)^n <= (n+1)^{2n} such F.
- f ⊂ F: a point of f has x_i = 0 wherever w_i > 1, and w~ <= w elsewhere.
- |F| <= (n+1)^2 |f|: let x in F\f. Its support has w_i <= 1 only, so 1 < w.x <= 1+1/n.
  Delete from x its r = ceil(2|x|/n) <= 2 heaviest elements (all of them if |x| < r). They carry a share >= r/|x| >= 2/n of w.x, so the rest x° has w.x° <= (1-2/n)(1+1/n) < 1 (n >= 2), so x° in f.
  Each x° arises from at most 1+n+C(n,2) <= (n+1)^2 points, also counting x in f with x° = x. (n = 1 is trivial.)

So f is a subset of F, |F| <= K = (n+1)^2 M, cut out of F by an affine half-space. By the classical count of separable subsets [3], K points in R^n have at most
2 sum_{i<=n} C(K-1,i) <= 2K^n such subsets. Multiply: 2^n (n+1)^{2n} * 2 ((n+1)^2 M)^n. QED

### 2.2 Lower bound

**Lemma 2 (biased version of the theorem of [4]).** Let 0 < rho <= 1/2 be fixed, k = floor(n - 8n/log n), and v_1..v_k in {0,1}^n independent with independent Bernoulli(rho) entries.
With probability 1-o(1) the v_a are linearly independent, distinct, and span(v_1..v_k) ∩ {0,1}^n = {0,v_1,...,v_k}.

*Proof.* Consider the events (i) some v_a = 0 or v_a = v_b, a != b; (ii) for some J, |J| = j >= 2, the n×j matrix V_J has rank j and V_J c in {0,1}^n for some c in R^J with no zero entry.
If neither happens, the conclusion holds. Independence: a minimal dependent set has size 1 (zero vector), size 2 (proportional nonzero 0/1 vectors, so equal), or writes some v_b with nonzero coefficients in j >= 2 independent others, which is (ii).
Span: a nonzero u in span ∩ {0,1}^n has a unique expansion; support size 1 gives u = v_a, larger support is (ii).
P(i) <= k(1-rho)^n + k^2 (rho^2+(1-rho)^2)^n -> 0.
For (ii): some set I of j rows has V_I invertible, and c = V_I^{-1}u_I with u_I in {0,1}^I. Given I, u_I and V_I, the other n-j rows are independent of c, and each must satisfy c.row in {0,1}. Hence
P(ii) <= sum_{j=2}^k C(k,j) C(n,j) 2^j q_j^{n-j}, where q_j is the maximum of P(c.xi in {0,1}) over c with j nonzero entries, xi Bernoulli(rho)^j. Two bounds on q_j:
- q_j <= 1-rho^2 (j >= 2). Fix all but xi_1,xi_2. The values s, s+c1, s+c2, s+c1+c2 are not all in {0,1}: otherwise c1,c2 are in {1,-1}; if equal, s and s+c1+c2 differ by 2; if opposite, s+c1 and s+c2 do. Each of the four has probability >= rho^2.
- q_j <= C_rho/sqrt(j). Write xi_i = eta_i zeta_i, eta_i Bernoulli(2rho), zeta_i Bernoulli(1/2). Given J = sum eta_i, the Erdős-Littlewood-Offord theorem (Erdős 1945) bounds the probability of each value by C(J,J/2)2^{-J} <= 1/sqrt(J) (J >= 1), and P(J < rho j) <= e^{-rho j/4} by Chernoff.

Fix alpha <= 1/2 with 2h(alpha)+alpha+(1-alpha)log(1-rho^2) < 0. The terms with j <= alpha n sum to at most n 2^{n[2h(alpha)+alpha+(1-alpha)log(1-rho^2)]} -> 0.
For j > alpha n, n-j >= 8n/log n, so the terms sum to at most 2^{3n} (C/sqrt n)^{8n/log n} = 2^{3n-4n+O(n/log n)} -> 0, C = C(rho,alpha). QED

**Lemma 3.** Let 0 < rho < 1/2, R = ceil(rho n + sqrt(n log n)), B = {x in {0,1}^n: |x| <= R}. Then B\{0} has at least 2^{h(rho)n^2 - o(n^2)} subsets of the form {x: a.x > 0}, with a.x != 0 for all x in B\{0}.

*Proof.* These subsets correspond to the regions of the central arrangement {x^⊥ : x in B\{0}}. By [5] the number of regions is sum |mu(0,X)| over the flats X, and each |mu(0,X)| >= 1 [6], so it is at least the number of flats.
Flats correspond to the subspaces spanned by subsets of B\{0}. Let W be the set of k-tuples as in the conclusion of Lemma 2 with ||v_a|-rho n| <= sqrt(n log n) for all a. By Hoeffding and Lemma 2, P(W) -> 1.
A single tuple of W has probability at most 2^{-k(h(rho)n - b sqrt(n log n))}, b = log((1-rho)/rho). So |W| >= (1/2) 2^{k(h(rho)n - b sqrt(n log n))}.
For a tuple in W the span meets B\{0} exactly in {v_1..v_k}, so at most k! tuples give the same flat. The number of flats is at least |W|/k! = 2^{h(rho)n^2 - o(n^2)}. QED

**Lemma 4 (lifting to every M).** Let R <= n0, 2^s >= R+1, n = n0+s, B = {x in {0,1}^{n0}: |x| <= R}. If 2^s|B| <= M <= 2^{n-1}, then |T_M(n)| is at least the number of subsets of B\{0} in Lemma 3 (for n0).

*Proof.* Let lam(x,y) = |x| + sum_{i<s} 2^i y_i on {0,1}^{n0} × {0,1}^s. For x in B let y(x) be the binary expansion of R-|x|, and P = {(x,y(x)): x in B\{0}}. So lam = R on P. Let a give the subset A of B\{0}.
For small eps > 0 both l1 = R-lam+eps a.x and l2 = lam-R+eps a.x cut out of P exactly the lift of A. The true points of l1 have lam <= R, so |x| <= R, and there are at most 2^s|B| <= M of them.
The true points of l2 include all points with lam > R, at least 2^n - 2^s|B| >= 2^n - M >= M. By F4 some f in T_M(n) has the same trace on P. Different A give different f. QED

*Proof of Theorem 1(b).* Let mu = (log M)/n. If mu <= eps, the bound is at most 1 and T_M is nonempty (F4). Otherwise let rho_i in (0,1/2) with h(rho_i) = i eps/4 (finitely many i, i eps/4 < 1), and take the largest i with i eps/4 <= mu - eps/4; so h(rho_i) >= mu - eps/2.
Take s = ceil(log(n+1)), n0 = n-s, R as in Lemma 3 for n0. For n large R <= n0/2 and 2^s|B| <= 2(n+1) 2^{h(R/n0) n0} = 2^{h(rho_i)n + o(n)} <= M.
Lemmas 3 and 4 give |T_M(n)| >= 2^{h(rho_i) n0^2 - o(n^2)} >= 2^{(mu-eps)n^2} for n large; the o-terms are uniform since only finitely many rho_i occur. QED

**Corollary.** With M = p2^n: for p = 2^{-cn} and M = floor(p2^n), log|T_p|/n^2 -> 1-c for each c in (0,1] for "exactly", and for each c in [0,1] for "at most". For fixed p in (0,1), log|T_p| = n^2(1+o(1)); for p > 1/2 use complements ("exactly") or T_{<=M} ⊃ T_{N/2} ("at most"), with |T(n)| <= 2^{n^2} as the upper bound.
The fraction of the p-sparse Boolean functions that are threshold functions is 2^{n log M + o(n^2)}/C(2^n,M), M <= N/2.

### 2.3 The two conjectured formulas

**Formula 1.** By Hoeffding C(N,pN)/2^N <= exp(-2N(p-1/2)^2), and log(C(N,pN)/2^N) = -O(N(p-1/2)^2) - O(n) for |p-1/2| <= 1/4. So the exponent of the formula is n^2(1+o(1)) iff N(p-1/2)^2 = o(n^2).
In that range Theorem 1 gives log|T_p| = n^2(1+o(1)), so the formula has the right exponent. If N(p-1/2)^2 >= c n^2 along a subsequence with p bounded away from 0 and 1, the true exponent is still n^2(1+o(1)) and the formula's is at most (1-2c log e)n^2.
If p is not bounded away from 0 and 1, the formula tends to 0 while |T_p| >= 1.
At p = 1/2: |T_{1/2}(n)| = |T(n-1)| (F3), and |T(n)| >= (2^{n-1}+1)|T(n-1)|: take a representation of f0 in T(n-1) with all 2^{n-1} values distinct and nonzero; varying the weight of x_n gives 2^{n-1}+1 different functions on x_n = 1.

**Formula 2.** D(T(n)) = 2^n: the constant 0 and the indicator of {x} differ only at x, so every x must be in the discriminating set. Hence C(D,pD) = C(N,M), the number of all M-sets.
If 2 <= M <= N-2, some M-set contains 00z, 11z and not 01z, 10z, so it is not a threshold function by F1; for M in {0,1,N-1,N} all M-sets are. So equality holds iff M in {0,1,N-1,N}.
Logarithms, 2 <= M <= N/2: log C(N,M) >= M(n - log M). By F2, T_M consists of connected M-sets, at most 2^n (e n)^{M-1} (standard count of connected subgraphs with a given vertex, maximum degree n).
For M <= n^2 the ratio log|T_M|/log C(N,M) is at most (n + M log(en))/(M(n-2log n)) <= 1/2+o(1). For M > n^2 it is at most (1+o(1))n^2/(n^2(n-2 log n)) -> 0, since M(n-log M) is increasing in M up to N/e and is at least N/2 on [N/e, N/2].

## 3. VC dimension

**Theorem 3.** Let n >= 1. For 1 <= M <= N/2, VC(T_M) = VC(T_{<=M}) = g(n,M), where g = min(n,M) for M <= 3 and g = min(n,M-1) for M >= 4. For N/2 < M < N, VC(T_M) = g(n,N-M). For M > N/2, VC(T_{<=M}) = n+1.

*Proof.* **Upper bound n.** Let M <= N/2 and suppose T_{<=M} shatters S, |S| = n+1. By Radon's theorem S is affinely independent, so the centre is c = sum lam_s s with sum lam_s = 1. Let A = {s: lam_s > 0}, nonempty.
If l represents f with f∩S = A, then l(c) = sum lam_s l(s) > 0. So f contains at least one of x,x' for all x, and |f| >= N/2. If |f| = N/2, then by F3 f is represented by some l with l(c) = 0, a contradiction. So |f| > N/2 >= M, a contradiction. Larger S contain such an S.

**Upper bound M, and M-1 for M >= 4.** The pattern S needs |S| <= |f| <= M. Let |S| = M >= 4. Then f = S is itself a threshold function, connected (F2) and affinely independent (Radon).
No cycle: a cycle of length 2r uses at most r directions, so its 2r points have affine dimension <= r < 2r-1. So S is a tree with M-1 edges, and affine dimension M-1 forces distinct directions.
If the tree has a path x, x+a, x+a+b, x+a+b+c, then x+b and x+a+c are not in S (each would complete a face, which is affinely dependent), but both x and x+a+b+c are, against F1's pairs. So S is a star: centre v and leaves v+e_i, i = 1..M-1.
A function g with all leaves true and v false: translate v to 0, l(0) < 0 < l(e_i), so all nonempty sums of e_1..e_{M-1} are true: 2^{M-1}-1 > M points. So S is not shattered.

**Lower bound for T_{<=M}, M <= N/2.** For M >= 4 let k = min(n,M-1), S = {e_1..e_k}. For A ⊂ S the function sum_{e_i in A} x_i + 2 sum_{other i} x_i <= 1 has true set {0} ∪ A, size <= M.
For M = 1: S = {0}. For M = 2 (n >= 2): S = {0,e1}. For M = 3 (n >= 3): S = {e1,0,e2}; the patterns are single points, edges, the path e1,0,e2, and {e1,e2} realized by {e1,e1+e2,e2}.

**From "at most" to "exactly".** Let S be shattered by T_{<=M}, M <= N/2, and A ⊂ S. Some f with trace A has |f| <= M. Some g with trace S\A has |g| <= M, and its complement has trace A and N-|g| >= N-M >= M points. By F4 some function with trace A has exactly M points. So T_M shatters S.
M > N/2 follows by complements.

**T_{<=M}, M > N/2.** In +-1 coordinates let S = {v,-v,u_2..u_n} with v,u_2..u_n linearly independent. Prescribe signs on S. If the signs of v,-v differ, some odd linear form has the prescribed signs and no zero on the cube: N/2 true points.
If they are equal, take a linear form with a zero at v, the prescribed signs at the u_i, and no zeros on the cube besides +-v (possible: no other cube point is a multiple of v), and add a tiny positive or negative constant: N/2+1 or N/2-1 true points. n+1 is the maximum for T(n). QED

## 4. Discriminant dimension

D(C) = N - u(C), where u(C) is the largest size of a set U such that no two different members of C agree off U. Constant 0 and {x} are in T_{<=M} for M >= 1, so D(T_{<=M}) = 2^n.
In T_M two members that agree off U differ by R∪A versus R∪A', with A,A' ⊂ U disjoint, |A| = |A'|. Call it a **swap** at {x,y} if A = {x}, A' = {y}. By symmetry, whether a swap at {x,y} exists depends only on M and d = dist(x,y).

**Lemma 5.** (a) d = 1: a swap exists iff M is odd (1 <= M <= N-1).
(b) 2 <= d <= n, 2^{d-1} <= M <= N-2^{d-1}: a swap exists if M != N/2 or d = n. (c) M = N/2: a swap exists iff d = n. (d) If M >= 2 and a swap exists, then M >= 2^{d-2}+1.

*Proof.* (d) f = R∪{x}, g = R∪{y}, |R| >= 1. By F2, y has a neighbour z in R; e = dist(x,z) >= d-1 and e >= 1. F1 for x,z in f gives |f| >= 2^{e-1}+1 (for d = 1 the claim is trivial).
(c), "only if": f and g are self-dual (F3), so x in f\g forces x' in g\f, y = x'.
(a), "only if": let y = x+e_1. f says that l increases from the side of y to the side of x in direction 1, g says the opposite. So for each pair {u,u+e_1} other than {x,y}, R contains both or none; |R| = M-1 is even.

Existence. Let x = 0, y = (1^d,0), points (u,q) in {0,1}^d × {0,1}^r, r = n-d. It suffices to find a linear h(u,q) = w.u + v.q with sum w_i = 0 whose only zeros on the cube are x and y, and with exactly M-1 positive points: then h plus or minus a tiny affine form that is positive at x and negative at y gives the swap.
Let G(t) = #{u: w.u+t > 0}. The fibre over q contributes G(v.q); G(-t) = 2^d - G(t) if w.u+t has no zero (use u -> 1-u).

(a) d = 1, w = 0: fibres contribute 0 or 2. Move v generically from all-negative to all-positive; the hyperplanes v.q = 0 (q != 0) are distinct and crossed one at a time, so the number of positive fibres takes each value 0..2^r-1. Thus M-1 takes all even values in 0..N-2.
(b) Take w generic with sum 0, so that w.u != 0 for u != 0,1^d, and w.u != w.u' for u != u' unless {u,u'} = {0,1^d}. The fibre q = 0 contributes 2^{d-1}-1. So we need sum_{q != 0} G(v.q) = M-2^{d-1} in [0, (2^r-1)2^d]. For r = 0 this is M = N/2, d = n, done. Let r >= 1 and write the target as k2^d + m, 0 <= m <= 2^d.
*m != 2^{d-1}.* Take w tiny. On the generic path of v as in (a), the number of positive fibres passes from k to k+1 at some crossing, where one fibre value t = v.q runs through 0 and the others stay large. G(t) then runs from 0 to 2^d, one by one except for the jump from 2^{d-1}-1 to 2^{d-1}+1 at t = 0. So the value m is reached (m = 0, 2^d are the ends).
*m = 2^{d-1}.* Then M = (k+1)2^d with 0 <= k <= 2^r-2, and M = N/2 iff k = 2^{r-1}-1. For r = 1 only k = 0 occurs, which is M = N/2. Let r >= 2. Take w close to (1,-1,0,...,0) and generic; then G(-1/2) = 2^{d-2} and G(t) = 0 for t <= -1.1.
Let K_r be the set of k for which some v gives sum_{q != 0} G(v.q) = k2^d+2^{d-1} (with this w after scaling, and no zeros). Claim: K_r contains all k in 0..2^r-2 except 2^{r-1}-1.
 - *Symmetry:* v -> -v gives k in K_r => 2^r-2-k in K_r.
 - *r = 2:* v = (-0.6,-0.6) with w close enough to (1,-1,0..0) that G(-0.6) = 2^{d-2}: contributions 2^{d-2}, 2^{d-2}, 0. So 0 in K_2, and 2 by symmetry.
 - *k = 2^s-1 in K_{s+2}, s >= 1:* let b_1..b_s > 0 with sum 1, v0 = (-1,b_1..b_s,-1). If exactly one end coordinate of q is 1, v0.q <= 0 with equality only for q1 = (1^{s+1},0), q2 = (0,1^{s+1}). If both are 1, v0.q < 0. If both are 0, v0.q > 0 except for q = 0. So there are 2^s-1 positive values and two zeros besides q = 0.
   Take v = Lv0+v1, L large, v1.q1 = v1.q2 = -1/2 (q1,q2 are linearly independent). The sum is (2^s-1)2^d + 2*2^{d-2}.
 - *Step r -> r+1, r >= 2:* a new coordinate with a very negative weight adds only empty fibres, so K_r ⊂ K_{r+1}. Hence K_{r+1} contains 0..2^r-2 except 2^{r-1}-1, and this one by the previous item with s = r-1. Symmetry gives 2^r..2^{r+1}-2. QED

**Theorem 4.** Let n >= 3; by complements assume 1 <= M <= N/2.
(a) M = N/2: D(T_M) = 2^{n-1}.
(b) N/4 <= M < N/2: D(T_M) = 2^n-2 if M is even, and D(T_M) in {2^n-2, 2^n-1} if M is odd.
(c) 3 <= M < N/4 and 3(floor(log M)+2) > 2n (true for fixed p and n large): D(T_M) = 2^n-2 if M is odd; D(T_M) = 2^n-4 if M is even and M <= N/8; D(T_M) in [2^n-4, 2^n-2] if M is even and M > N/8.

*Proof.* (a) U contains no antipodal pair by Lemma 5(b) with d = n. If U has one point of each antipodal pair, a self-dual f is determined off U.
(b) By Lemma 5(b), swaps exist for all 2 <= d <= n-1, so all distances in U are 1 or n. Three points: at most one pair is antipodal to a given point and the cube has no triangles, so distances 1,1,n would occur, impossible for n >= 3. So |U| <= 2. For M even a pair at distance 1 has no swap, and U of size 2 only allows swaps, so u = 2. For M odd distance 1 is excluded; u is 1 or 2.
(c) Swaps exist for 2 <= d <= floor(log M)+1, so each distance in U is 1 (only if M is even) or at least floor(log M)+2. Three points have total pairwise distance <= 2n, so no three are pairwise far. For M odd |U| <= 2, and U = {x,x'} works by Lemma 5(d), as M <= 2^{n-2}.
For M even, the graph "distance 1" on U has no triangle and no independent set of size 3, so |U| <= 5 (Ramsey R(3,3) = 6), and |U| = 5 would be a 5-cycle, impossible in a bipartite graph. So |U| <= 4; and U = {x,x+e} shows u >= 2.
Let M <= N/8 and U = {x,y,x',y'}, y = x+e. Distances are 1, n-1, n; no swap exists by parity and Lemma 5(d) (M <= 2^{n-3}). Let f = R∪A, g = R∪A' with |A| = 2, U = A∪A'. If A or A' contains two points at distance >= n-1, F1 gives M >= 2^{n-2}+1, a contradiction. So {A,A'} = {{x,y},{x',y'}}.
R is nonempty (M >= 3) and g is connected, so some z in R is adjacent to x' or y', and dist(z,x) >= n-1 or dist(z,y) >= n-1. F1 for f again gives M >= 2^{n-2}+1, a contradiction. So u = 4. QED

## 5. Relation to known theorems

- For p = 1 ("at most") Theorem 1 is the known log|T(n)| = n^2(1+o(1)) [2]. The lower bound here follows the same route, with biased vectors in place of uniform ones.
- Classical theorems used: the number of separable subsets [3], the Erdős-Littlewood-Offord theorem, the number of regions of an arrangement [5], the sign of the Möbius function of a geometric lattice [6], the theorems of Radon, Hoeffding and Chernoff, and the method of [4].

## 6. Not covered

- D(T_M) for odd M in (N/4,N/2): the choice between 2^n-1 and 2^n-2. D(T_M) for even M in (N/8,N/4), and for small M outside the range of Theorem 4(c).
- Second-order terms of log|T_M|. The upper bound has error O(n log n), the lower bound o(n^2).
- Polynomial threshold functions of degree d > 1.

## References

1. P. Baldi, R. Vershynin. A theory of capacity and sparse neural encoding. Neural Networks, 2021. arXiv:2102.10148
2. Yu. A. Zuev. Asymptotics of the logarithm of the number of threshold functions of the algebra of logic. 1989
3. T. M. Cover. Geometrical and statistical properties of systems of linear inequalities with applications in pattern recognition. 1965
4. A. M. Odlyzko. On subspaces spanned by random selections of ±1 vectors. 1988
5. T. Zaslavsky. Facing up to arrangements: face-count formulas for partitions of space by hyperplanes. 1975
6. G.-C. Rota. On the foundations of combinatorial theory I. Theory of Möbius functions. 1964
