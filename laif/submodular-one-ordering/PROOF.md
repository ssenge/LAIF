# One ordering for all cardinalities: lower bound (Theorems 1, 2), upper bound (Theorems 3, 4), few cardinalities (Theorems 5, 6)

Definitions. U is a finite set, f : 2^U -> R is monotone and submodular with f(empty) = 0, OPT(k) = max{f(S) : |S| = k}.
An ordering e_1, ..., e_n of U is rho-competitive if OPT(k) <= rho * f({e_1, ..., e_k}) for every k.

## Theorem 1 (PROVED). There is a coverage function on 14 sets for which no ordering is better than 9/7-competitive. 9/7 = 1.2857...

Previous best lower bound: 5/4 [1, Theorem 1.2].

Instance. The 180 points are the triples (i, j, l) with i in {1..4} (row), j in {1..9} (column), l in {1..5} (level).
- one set A = {l = 1}, with 36 points;
- four sets B_i = {row i, l <= 3}, with 27 points each;
- nine sets C_j = {column j}, with 20 points each.
f(S) = number of points covered by the sets in S.

Values. If S contains x in {0,1} copies of A, y sets B_i and z sets C_j, then f(S) = F(x,y,z) with
  F(x,y,z) = 20 z + (9 - z) * (3 y + (4 - y) x).
Reason: a chosen column is covered completely (20 points). In each of the other 9 - z columns a chosen row has its
3 lowest levels covered, and these contain the point of A; each of the 4 - y other rows contributes one point if A is chosen.

Optimal values: OPT(1) >= F(1,0,0) = 36, OPT(4) >= F(0,4,0) = 108, OPT(9) >= F(0,0,9) = 180.
These are the exact optima (for k = 4 the other counts give at most 92, and for k = 9 all points are covered); the proof uses only >=.

Proof. Suppose an ordering is rho-competitive with rho < 9/7, and let S_k be its first k sets. Then f(S_k) > (7/9) OPT(k), so
  f(S_1) > 28,   f(S_4) > 84,   f(S_9) > 140.

Step 1, k = 1. F(0,1,0) = 27 and F(0,0,1) = 20, both at most 28. Hence S_1 = {A}, and x = 1 from now on.

Step 2, k = 4. S_4 has counts (1,y,z) with y + z = 3:
  F(1,0,3) = 60 + 6*4 = 84;   F(1,1,2) = 40 + 7*6 = 82;   F(1,2,1) = 20 + 8*8 = 84;   F(1,3,0) = 9*10 = 90.
Only the last one exceeds 84. Hence S_4 consists of A and three sets B_i.

Step 3, k = 9. S_9 contains S_4 and five more sets; only one B_i is left, so its counts are (1,3,5) or (1,4,4):
  F(1,3,5) = 100 + 4*10 = 140;   F(1,4,4) = 80 + 5*12 = 140.
Neither exceeds 140, a contradiction. []

## Theorem 2 (PROVED). Weighted version: let r be the root near 0.7752 (the largest root) of 36 r^3 - 20 r^2 - 10 r + 3 = 0.
On the following 14 sets no ordering is better than 1/r-competitive, and 1/r = 1.28996...

Same sets, but the levels are weighted: A covers a fraction a of each cell (i, j), each B_i covers a fraction b > a of its cells, containing the
part of A; the 36 cells have equal mass, total mass 1. Then F(x,y,z) = z/9 + (1 - z/9) * ( (y/4) b + (1 - y/4) x a ). Choose
  a = 1/(12 r^2 - 2),   b = 4 r a.
The polynomial is negative at r = 0.7752 (about -0.0003) and positive at r = 0.7753 (about 0.0021), so 0.7752 < r < 0.7753. Hence
0.19182 < a < 0.19190, 0.59488 < b < 0.59503, and 0.46121 < 1/3 + 2a/3 < 0.46127.
Equalities:
  b/4 = r a (definition of b);   1/3 + 2a/3 = 4 r^2 a = r b (definition of a);
  5/9 + (3b + a)/9 = r, because 5 + (12 r + 1) a = 9 r is the same as (9r - 5)(12 r^2 - 2) = 12 r + 1, that is the cubic equation.
OPT(1) >= a, OPT(4) >= b, OPT(9) >= 1. The three steps of Theorem 1:
  k = 1: F(0,1,0) = b/4 = r a;   F(0,0,1) = 1/9 < 0.1486 < r a.
  k = 4: F(1,0,3) = 1/3 + 2a/3 = r b;   F(1,1,2) < 0.4499 and F(1,2,1) < 0.4609, both below r b > 0.4612.
  k = 9: F(1,3,5) = 5/9 + (3b + a)/9 = r;   F(1,4,4) = 4/9 + 5b/9 < 0.77502 < r.
So an ordering better than 1/r-competitive has S_1 = {A} and S_4 = {A and three B_i}, and it fails at k = 9. []

NUMERICAL (sim/chain.cpp). A hill-climbing search over chains of q groups (F_i = F_{i-1} + (x_i/s_i)(v_i - F_{i-1}), orderings that visit the groups in turn) with
q <= 7 and group sizes up to 200: 14 of 16 runs with q >= 3 ended at this value (1.28997 rounded) with sizes that contain 1, 4 and 9 (this instance, sometimes padded with
further groups); the other two stopped at 1.2703 and 1.2853. No better chain was found. For two groups the best value was 5/4.

# Upper bound: the tangent rule

## The rule
Fix rho in (1,2). S*_k is a best k-set, K_0 = k_0 = 0, OPT(0) = 0. Phase j+1 starts with planned length K_j so far and value at least V = OPT(k_j).
If OPT(n) <= rho V, append the rest in any order and stop. Otherwise
  s = max over integers t with K_j < t <= n of (OPT(t)/rho - V)/(t - K_j)    (slope of the tangent from (K_j, V) to the curve OPT/rho),
  k_{j+1} = the largest k in {1, ..., n} with OPT(k) >= V + s k.
Here s > 0, because the rule has not stopped: OPT(n) > rho V, and t = n is admitted (n > K_j, see Lemma 1). Phase 1 (V = K = 0) always exists: the maximiser t0 has
OPT(t0) = rho s t0 >= s t0. Then
add the elements of S*_{k_{j+1}}, always one of largest gain, and put K_{j+1} = K_j + k_{j+1}.

Lemma 1 (PROVED). If the set defining k_{j+1} is never empty, the ordering is rho-competitive.
Proof. By submodularity, i greedy steps towards S*_k raise the value from V to at least V + (i/k)(OPT(k) - V) [1, Lemma 3.4],
which is >= V + i s >= OPT(K_j + i)/rho by the choice of s. Let G be the piecewise linear planned value; G is nondecreasing and
G(m) >= OPT(m)/rho. If phases are shorter than planned (elements already present), the set reached after m real elements belongs to a planned
position >= m, so its value is >= G(m). If K_j >= n, then OPT(n) <= rho G(n) <= rho V, so the rule stops and
the maximum defining s is always over a nonempty range. After the last phase the value is >= OPT(n)/rho. Each phase has k_{j+1} > k_j, since OPT(k_{j+1}) > V. []

## Scaled state
For j >= 1 put c = K_j/k_j (overhead) and q = s_j k_j/OPT(k_j), where s_j is the slope used in phase j. Then q <= 1, and for k > k_j
  OPT(k) < OPT(k_{j-1}) + s_j k <= OPT(k_j) + s_j (k - k_j),   i.e. scaled (k_j = 1, OPT(k_j) = 1): OPT(k) <= 1 + q (k - 1).   (1)
After phase 1: c = 1, q <= 1.

Lemma 2 (PROVED). If c <= (1 - 1/rho)(1 + sqrt q)^2/q, the next phase exists, and k_{j+1} >= t0, where t0 is the point where the maximum s is attained.
Proof. Scaled: u := OPT(t0) = rho(1 + s(t0 - c)) and u <= 1 + q(t0 - 1). It suffices that u >= 1 + s t0. If not, then 1 - 1/rho < s c/(1 + s t0).
The right side increases in s, and s <= sbar := (ubar/rho - 1)/(t0 - c) with ubar = 1 + q(t0-1); inserting sbar and simplifying gives
c > (1 - 1/rho) ubar t0/(ubar - 1). With x = t0 - 1 this is (1 - 1/rho)(1 + q + 1/x + q x)/q >= (1 - 1/rho)(1 + sqrt q)^2/q, a contradiction. []

## One step
Scaled by phase j, let phase j+1 have slope s, tangent point t0 = c + T, length k >= t0, and let p = OPT(k), u = OPT(t0) = rho(1 + sT).
Then c' = 1 + c/k and q' = s k/p with p >= max(1 + s k, u). By (1), u <= 1 + q(t0 - 1), that is
  s <= (qT - B)/(rho T),   B := rho - 1 - q(c - 1).                                                                   (2)
Lemma 3 (PROVED). Let B > 0 and w in (0,1). If q' >= w then k >= k*(w), where with U = 1/(1-w)
  k*(w) = (w/(1-w)) rho (U - rho + B) / (q (U - rho))     if U >= rho + sqrt(rho B),
  k*(w) = w rho (sqrt rho + sqrt B)^2 / q                 otherwise.
Proof. q' >= w gives s k >= w/(1-w) and s k >= w u = w rho (1 + sT). With (2), and T > B/q because s > 0,
  k >= G1(T) = (w/(1-w)) rho T/(qT - B)   and   k >= G2(T) = w rho^2 T/(qT - B) + w rho T.
G1 decreases in T. With T = B/q + z, G2 = w rho (B rho/(q^2 z) + B/q + rho/q + z) is convex with minimum w rho (sqrt rho + sqrt B)^2/q
at T2 = (B + sqrt(rho B))/q. G1 = G2 at T* = (U - rho + B)/q, G1 > G2 for smaller T (T > B/q), G1 < G2 for larger T. So the minimum over T
of max(G1, G2) is G1(T*) if T* >= T2, and the minimum of G2 otherwise. []

Write h(w) = 1 + m(w)/w for the wanted bound c <= h(q), and P(q) = q h(q) = q + m(q), B(q) = rho - 1 - m(q),
  g(B,w) = 1/(sqrt rho + sqrt B)^2 if U <= rho + sqrt(rho B),   g(B,w) = (1-w)(U - rho)/(U - rho + B) otherwise.
(g is nonincreasing in B and in w.) Then 1 + c/k*(w) = 1 + P(q) g(B(q),w)/(rho w).

## Theorem 3 (PROVED as a reduction). If there is a nonincreasing m : (0,1] -> [0, rho - 1) with
  (E)  m(q) + q <= (1 - 1/rho)(1 + sqrt q)^2             for all q in (0,1],
  (T)  (m(q) + q) g(rho - 1 - m(q), w)/rho <= m(w)       for all q in (0,1] and w in (0,1),
then every monotone submodular f with f(empty) = 0 has a rho-competitive ordering.
Proof. Induction on the phases: c <= h(q). Phase 1: c = 1. Step: a larger c only helps the adversary in (2) and in c' = 1 + c/k, so put c = h(q).
With w = q', Lemma 3 gives c' <= 1 + c/k*(q') = 1 + P(q) g/(rho q') <= h(q') by (T) (q' < 1 always, because p >= 1 + s k).
(E) is the hypothesis of Lemma 2, so every phase exists, and Lemma 1 applies. []

## Theorem 4 (PROVED, computer-assisted: finite check in exact rational arithmetic).
Every monotone submodular f with f(empty) = 0 has an ordering that is 1.359-competitive. Published bound: 1.3729 [1].

Proof. By Theorem 3 with rho = 1359/1000 it suffices to give m. Take the step function m = m_j on [j/N, (j+1)/N) (last cell closed), N = 3000,
with the nonincreasing rational values m_0 >= m_1 >= ... >= m_{N-1} >= 0 in sim/cert_1359_1000_3000.json. The program sim/cert.py builds such a table and checks
  (E')  m_j + (j+1)/N <= (1 - 1/rho)(1 + sqrt(j/N))^2 for all j,        smallest slack 0.0009;
  (T')  (m_i + (i+1)/N) g(rho - 1 - m_i, j/N)/rho <= m_j for all i, j,   smallest slack 1.3e-6, and m_i < rho - 1,
with fractions; square roots are replaced by rational bounds on the safe side. A second program, sim/table.py, reads the stored table and checks the same conditions in integers, without square roots. These imply (E) and (T) on the whole cells because
the left side of (E) is at most m_j + (j+1)/N and its right side increases in q, and because g is nonincreasing in both arguments:
- in B: g = rho w/(q k*), and k* = min over T > B/q of max(G1, G2); both G1 and G2 increase with B for fixed T, and the range of T shrinks, so k* does not decrease;
- in w: for small w it is constant. Otherwise, with d = 1 - w and b = rho - B > 0, g = d(1 - rho d)/(1 - b d), and the derivative in d has the sign of
  1 - 2 rho d + rho b d^2, whose smaller root is d = 1/(rho + sqrt(rho B)), exactly the end of this range. So g increases with d, and the two
  formulas agree at the border. []

A smaller certificate for rho = 34/25 = 1.36 with N = 1000 is in sim/cert_34_25_1000.json (slacks 0.0015 and 1.5e-6).
NUMERICAL: refining N gives 1.3628, 1.3605, 1.3593, 1.3587, 1.3584 for N = 200 ... 3200, so this analysis of the rule ends near 1.358.

Remark (PROVED). Theorem 4 also holds for nonnegative f with f(empty) = f0 > 0, the setting of [1]: apply it to f - f0; from
OPT(k) - f0 <= rho (f(S_k) - f0) and rho >= 1 one gets OPT(k) <= rho f(S_k).

# Few cardinalities: how many critical sizes does a lower bound need?
Let R(m) be the smallest rho such that for every f as above and every m cardinalities k_1 < ... < k_m there is an ordering with
OPT(k) <= rho f(first k) at these m cardinalities. The answer to the full problem is the supremum of R(m) over m.
Basic fact (F): from a set of value >= V, i <= k greedy steps towards S*_k give a value >= V + (i/k)(OPT(k) - V) if V <= OPT(k) (Lemma 1).
Also t(1 - rho t) <= 1/(4 rho) for all real t.                                                                                (Q)

## Theorem 5 (PROVED). R(2) = 5/4.
Proof. Cardinalities a < b, OPT(b) = 1, beta = OPT(a), lambda = a/b, rho = 5/4. Order I heads for S*_b: value >= lambda at a and 1 at b.
Order II takes S*_a and then heads for S*_b: value beta at a and >= beta + (1 - lambda)(1 - beta) = 1 - lambda(1 - beta) at b.
If both fail, then beta > rho lambda and lambda(1 - beta) > 1 - 1/rho = 1/5. But lambda(1 - beta) < lambda(1 - rho lambda) <= 1/(4 rho) = 1/5.
Lower side, k = 2 and k = 5 (the instance of [1]): the points are a 5 x 4 grid, the sets are its 5 rows (4 points each) and 2 of its columns (5 points each).
OPT(2) = 10, and every pair other than the two columns covers at most 8, so a ratio below 5/4 needs both columns first. Then f(S_5) <= 10 + 3*2 = 16, while OPT(5) = 20: ratio 5/4. []

## Theorem 6 (PROVED). 1.28996 < R(3) <= 13/10.
Consequence: every instance that proves a lower bound above 1.3 must use at least four cardinalities.
The lower bound is Theorem 2, which uses only k = 1, 4, 9 (1/r > 1/0.7753 = 1.2898.., and 1/r = 1.28996...).
Upper bound. Cardinalities a < b < c; scale OPT(c) = 1; alpha = OPT(a) <= beta = OPT(b) <= 1; x = a/c, y = b/c, z = a/b = x/y;
rho = 13/10, r = 10/13, e = 1 - r = 3/13. By (Q), t(1 - rho t) <= 5/26 < e. By (F) these orders have at least the following values.
  O1 (S*_a, then S*_b until time b, then S*_c):  alpha at a;   v = (1-z) beta + z alpha at b;       1 - y(1 - v) at c.
  O2 (S*_a, then S*_c):                          alpha at a;   alpha + (y - x)(1 - alpha) at b;     1 - x(1 - alpha) at c.
  O3 (S*_b, then S*_c):                          z beta at a;  beta at b;                           1 - y(1 - beta) at c.
  O4 (S*_c):                                     x at a;       y at b;                              1 at c.
Suppose all four fail, i.e. each is below r OPT somewhere.

Step 1: O3 fails at a, so z beta < r alpha. Otherwise it fails at c: y(1 - beta) > e. If y < r beta, then y(1 - beta) < y(1 - rho y) < e, impossible.
So y >= r beta, O4 is good at b and fails at a: x < r alpha. Then x(1 - alpha) < x(1 - rho x) < e, so O2 is good at c and fails at b:
  W := alpha + (y - x)(1 - alpha) < r beta < r(1 - e/y).
W increases with alpha > rho x, so W >= rho x + (y - x)(1 - rho x) = y - rho(y - e)x + rho x^2 (using rho - 1 = rho e), hence
W >= y if y <= e, and W >= y - (rho/4)(y - e)^2 in every case. So y + r e/y < r + (13/40)(y - e)^2 =: H(y).
For y <= 0.7 the left side is >= 2 sqrt(r e) > 0.8426 and H <= 0.7693 + 0.0716 = 0.8409, a contradiction. For 0.7 <= y <= 1 the difference
left minus right has derivative 1 - r e/y^2 - (13/20)(y - e) >= 1 - 0.3623 - 0.5 > 0, so it stays positive, a contradiction.

Step 2: O1 fails at c, so y(1 - v) > e. If it failed at b, then z(1 - alpha/beta) > e, but alpha/beta > rho z by Step 1, and z(1 - rho z) < e.

Step 3: O2 fails at b. If it failed at c, then x(1 - alpha) > e, so x >= r alpha (else x(1 - rho x) > e). Then O4 is good at a and fails at b: y < r beta.
So z = x/y > alpha/beta, against z beta < r alpha.

Step 4: contradiction. Put k = 1 - z + rho z^2. By Step 1, alpha > rho z beta, so v > k beta, and Step 2 gives y(1 - k beta) > e.
Step 3 reads (1 - alpha)(1 - y(1-z)) > 1 - r beta, hence (1 - rho z beta)(1 - y(1-z)) > 1 - r beta, that is
  y(1 - z) < beta(r^2 - z)/(r - z beta),   where r - z beta > r(1 - alpha) >= 0. In particular z < r^2. Together:
  e(1 - z)(r - z beta) < beta(1 - k beta)(r^2 - z).                                                                           (A)
(i) z <= 1/2. (A) says that k(r^2 - z) beta^2 - [(r^2 - z) + e z(1-z)] beta + e(1-z) r is negative. Its discriminant times 13^4 is
  (100 - 130 z - 39 z^2)^2 - 12(100 - 169 z)(1 - z)(10 - 10 z + 13 z^2) = -E(z),
  E(z) = 2000 - 18280 z + 59060 z^2 - 72384 z^3 + 24843 z^4.
E'' = 118120 - 434304 z + 298116 z^2 is positive for z < z0 and negative for z0 < z <= 1/2, z0 = 0.3618.... On [0, z0] E lies above its tangent at 0.28:
E(0.28) > 75, E'(0.28) = -49.7..., so E >= 75 - 50 * 0.09 > 0. On [z0, 1/2] E is concave, E(z0) > 114 and E(1/2) > 129, so E > 0.
The discriminant is negative and the leading coefficient positive, so (A) is false.
(ii) 1/2 <= z < r^2. Here k >= 0.825, so the right side of (A) is <= (r^2 - z)/(4k) <= (r^2 - z)/3.3, and the left side is >= e(1-z)(r - z).
At z = 1/2 these are 0.0277.. and 0.0310..; for z >= 1/2 the second has derivative >= -0.178, the first has derivative -0.303. So (A) is false. []

## References
[1] Incremental Submodular Maximization: Better Than Greedy. ESA 2026, LIPIcs 388, article 134. arXiv 2606.28558.
