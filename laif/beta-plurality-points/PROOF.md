# Beta-plurality points in Euclidean space: proofs

Marks: PROVED = complete proof in this file. CONJECTURED and NUMERICAL are marked as such.

## 0. Notation and results
- |.| is the Euclidean norm, <.,.> the inner product, B(o, r) = {z : |z - o| <= r} the closed ball, angle(u, v) in [0, pi] the angle between two nonzero vectors.
- V = (v_1, ..., v_n) is a finite multiset of voters in R^d: n >= 1 indices, positions may coincide. We count indices.
- Let 0 < beta <= 1. p is a **beta-plurality point** of V if for every q in R^d at least n/2 of the indices i satisfy beta |p - v_i| <= |q - v_i|.
  Equivalently: for no q more than n/2 indices satisfy |q - v_i| < beta |p - v_i|. A beta-plurality point is a beta'-plurality point for every beta' < beta.
  (In [1] the numbers of i with beta |p - v_i| < |q - v_i| and with > are compared instead. The supremum of the possible beta is the same: if p is a beta-plurality point as above, beta' < beta and q is not p, then
  beta' |p - v_i| >= |q - v_i| implies beta |p - v_i| > |q - v_i|, which holds for at most n/2 indices; so at least n/2 indices satisfy beta' |p - v_i| < |q - v_i|.)
- beta*(d) is the largest beta such that every finite multiset V in R^d has a beta-plurality point.

| statement | content | mark |
|---|---|---|
| Theorem 1 | beta*(d) >= sqrt((d+1)/(2d)) for every d >= 1 | PROVED |
| Theorem 2 | beta*(d) >= sqrt(2/3) = 0.81649... for every d >= 1 | PROVED |
| Theorem 3 | beta*(3) = sqrt3/2 = 0.86602... | PROVED |
| Theorem 4 | beta*(d) is exactly the value of a finite problem about spherical caps | PROVED |
| Theorem 5 | bounds for other majorities tau than 1/2 | PROVED |
| Theorem 6 | beta*(4) = sqrt3/2 (Section 8) | PROVED |

Theorem 1 is sharp for d = 1 and d = 2; for d >= 4 Theorem 2 is stronger. The upper bound sqrt3/2 for d >= 2 is known; a short proof is in Section 5.

## 1. Majority balls
Let k = floor(n/2) + 1, the smallest integer above n/2. For o in R^d let R(o) be the k-th smallest of the n numbers |o - v_i|. Then
 (i) the closed ball B(o, R(o)) contains more than n/2 of the voters; (ii) an open ball with centre o and radius r contains at most n/2 voters if and only if r <= R(o);
 (iii) |R(o) - R(o')| <= |o - o'|, in particular R is continuous.
(ii): for r <= R(o) the open ball has at most k - 1 <= n/2 voters; for r > R(o) it contains B(o, R(o)). (iii): every single distance changes by at most |o - o'|.

**Lemma 1 (PROVED; the ball description of the voters lost by p is known, see [2], Claim 2 and Corollary 3).** Let 0 < beta < 1. Then p is a beta-plurality point if and only if
 beta |o - p| <= R(o) for every o in R^d.
*Proof.* For q = p no index has |q - v_i| < beta |p - v_i|. Let q be different from p and o = p + (q - p)/(1 - beta^2). With a = q - p and w = v - p:
 |q - v| < beta |p - v| <=> (1 - beta^2)|w|^2 - 2<w, a> + |a|^2 < 0 <=> |w - a/(1 - beta^2)|^2 < |a|^2/(1 - beta^2)^2 - |a|^2/(1 - beta^2) = beta^2 |a|^2/(1 - beta^2)^2,
that is |v - o| < beta |o - p|. When q runs through all points other than p, so does o. So p is a beta-plurality point if and only if for every o other than p the open ball with centre o
and radius beta |o - p| contains at most n/2 voters. Now use (ii). For o = p the condition holds anyway. QED

**Lemma 2 (PROVED).** Either V has a 1-plurality point, or there are a point p, a number s > 1, an integer m with 2 <= m <= d + 1, unit vectors e_1, ..., e_m and numbers b_1, ..., b_m > 0 such that,
with theta in (0, pi/2) defined by sin(theta) = 1/s and c = cos(theta) > 0:
 (1) p is a (1/s)-plurality point of V;
 (2) sum b_i = 1 and sum b_i e_i = 0;
 (3) there is a probability measure y on the unit sphere such that every cap C_i = {u : |u| = 1, <u, e_i> >= c} has mass y(C_i) > 1/2;
 (4) <e_i, e_j> >= cos(2 theta) = 2c^2 - 1 for all i, j.

*Proof.* If R(o) = 0 for some o, more than n/2 voters sit at the point o, and p = o is a 1-plurality point: for these voters |p - v_i| = 0 <= |q - v_i| for every q.
Now let R(o) > 0 for all o. Let D = max |v_i|. Then |o| - D <= R(o) <= |o| + D, so h(o, p) = |o - p|/R(o) tends to 1 for |o| -> infinity, uniformly for p in a bounded set.
As R is continuous and positive, g(p) = sup_o h(o, p) is finite. It is a supremum of continuous functions of p, so it is lower semicontinuous, and g(p) >= |p|/R(0) tends to infinity with |p|.
Hence g has a minimum; let it be s, attained at p. If s <= 1, then beta |o - p| <= R(o) for all o and all beta < 1, so p is a beta-plurality point for all beta < 1 by Lemma 1, and then also for beta = 1
(if for some q more than n/2 indices had |q - v_i| < |p - v_i|, the same would hold with beta |p - v_i| for some beta < 1).
Let s > 1. Then (1/s)|o - p| <= R(o) for all o, and Lemma 1 gives (1).

*Touching balls.* Let A = {o : |o - p| = s R(o)}. Since h(., p) is continuous with limit 1 < s at infinity, A is compact and not empty; p is not in A. Let E = {(o - p)/|o - p| : o in A}, a compact set of unit vectors.
Claim: 0 is in the convex hull of E. Otherwise (the convex hull of a compact set in R^d is compact) there are a unit vector w and delta > 0 with <w, o - p> >= 2 delta for all o in A.
Let U = {o : <w, o - p> > delta}, an open set containing A, and p_t = p + t w for 0 < t < min(1, delta). We show g(p_t) < s for small t, against the choice of s.
Take L > 0 such that h(o, p_t) <= (1 + s)/2 < s whenever |o - p| > L and 0 <= t <= 1. Let |o - p| <= L.
If o is in U, then |o - p_t|^2 = |o - p|^2 - 2t <w, o - p> + t^2 <= |o - p|^2 - t delta <= |o - p|^2 (1 - t delta/L^2), so h(o, p_t) <= s sqrt(1 - t delta/L^2) < s.
The set of o outside U with |o - p| <= L is compact and disjoint from A, so h(., p) <= s' there for some s' < s, and h(o, p_t) <= s' + t/R_0, where R_0 > 0 is the minimum of R on B(p, L); this is below (s + s')/2 for small t.
So g(p_t) < s, a contradiction. By Caratheodory's theorem there are o_1, ..., o_m in A with m <= d + 1 such that e_i = (o_i - p)/|o_i - p| satisfy (2) with b_i > 0; m = 1 is impossible as e_1 is not 0.

*Caps.* Write R_i = R(o_i), so |o_i - p| = s R_i. Let z be in B(o_i, R_i). Then z is not p, because |o_i - p| > R_i. With a = |z - p| > 0 and u = (z - p)/a:
 R_i^2 >= |z - o_i|^2 = a^2 - 2 a s R_i <u, e_i> + s^2 R_i^2, so 2 s R_i <u, e_i> >= a + (s^2 - 1) R_i^2/a >= 2 R_i sqrt(s^2 - 1), hence <u, e_i> >= sqrt(1 - 1/s^2) = c.
Let y be the image of the uniform measure on the n indices under i -> (v_i - p)/|v_i - p|, where voters at p itself are sent to an arbitrary fixed unit vector.
All voters in B(o_i, R_i), more than n/2, are sent into C_i. This is (3). Two sets of mass above 1/2 meet, so C_i and C_j have a common point u and
angle(e_i, e_j) <= angle(e_i, u) + angle(u, e_j) <= 2 theta < pi. The cosine is decreasing on [0, pi]; this is (4). QED

## 2. From caps to the bounds
In the rest J(u) = {i : u in C_i} for a unit vector u, and b(J) = sum_{i in J} b_i. By Lemma 2 it is enough to bound c from above, since 1/s = sin(theta) = sqrt(1 - c^2):
if c <= c_0 for every system (2), (3), (4), then every V has a sqrt(1 - c_0^2)-plurality point.
## 3. The bounds for all dimensions
**Theorem 1 (PROVED).** beta*(d) >= sqrt((d+1)/(2d)) for every d >= 1.
*Proof.* Let V be given. If it has a 1-plurality point there is nothing to show. Otherwise take Lemma 2 and let k = 1 - 2c^2, so <e_i, e_j> >= -k. By (2) and (4)
 0 = |sum b_i e_i|^2 = sum_i b_i^2 + sum_{i != j} b_i b_j <e_i, e_j> >= Q - k (1 - Q), Q = sum_i b_i^2 >= 1/m.
So k > 0 and k/(1 + k) >= Q >= 1/m >= 1/(d + 1). With b^2 = sin^2(theta) = 1 - c^2 we have k = 2 b^2 - 1 and k/(1 + k) = 1 - 1/(2 b^2). Hence 1/(2 b^2) <= d/(d + 1), b^2 >= (d + 1)/(2d).
So V has a b-plurality point p with b = 1/s >= sqrt((d+1)/(2d)), and p is then also a beta-plurality point for every smaller beta. QED

**Theorem 2 (PROVED).** beta*(d) >= sqrt(2/3) for every d >= 1.
*Proof.* Again take Lemma 2. The y-average of b(J(u)) is sum_i b_i y(C_i) > 1/2, so there is a unit vector u with B := b(J(u)) > 1/2. Let J = J(u) and w = sum_{i in J} b_i e_i = - sum_{j in J^c} b_j e_j.
By the definition of the caps <w, u> >= c B > 0. So w is not 0, J^c is not empty and B < 1. Moreover |w| >= c B, and by (4)
 - |w|^2 = sum_{i in J} sum_{j in J^c} b_i b_j <e_i, e_j> >= - (1 - 2c^2) B (1 - B).
Together c^2 B^2 <= (1 - 2c^2) B (1 - B). The left side is positive, so 1 - 2c^2 > 0, and 1 - B < B gives c^2 < 1 - 2c^2, that is c^2 < 1/3.
So 1/s^2 = 1 - c^2 > 2/3 and p is a sqrt(2/3)-plurality point. QED

## 4. Three dimensions: the exact value
**Theorem 3 (PROVED).** beta*(3) = sqrt3/2.
*Proof of >=.* Take Lemma 2 with d = 3, so m is 2, 3 or 4. We show theta >= pi/3, i.e. c <= 1/2; then 1/s = sin(theta) >= sqrt3/2.
m = 2: (2) gives e_1 = -e_2, angle pi, against (4) with 2 theta < pi. So m = 2 does not occur.
m = 3: the three vectors lie in a plane and 0 is a positive combination of them. Then the three angles between them add up to 2 pi, so one is at least 2 pi/3, and (4) gives theta >= pi/3.
(Also from the computation in Theorem 1: 1/3 <= 1 - 1/(2 sin^2 theta).)
m = 4: the four caps have total mass above 2, so some unit vector u lies in at least three of them. It does not lie in all four, since then 0 = <sum b_i e_i, u> >= c > 0. Say u is in C_1, C_2, C_3 and not in C_4.
Let B = b_1 + b_2 + b_3 and w = b_1 e_1 + b_2 e_2 + b_3 e_3 = - b_4 e_4. Then
 b_4 = |w| >= <w, u> >= c B, and b_4 = - <w, e_4> = - sum_{i <= 3} b_i <e_i, e_4> <= (1 - 2c^2) B by (4).
So c <= 1 - 2c^2, (2c - 1)(c + 1) <= 0, c <= 1/2. QED (lower bound; the upper bound is in Section 5)

## 5. The upper bound sqrt3/2 for d >= 2 (known, short proof for completeness)
Let v_1, v_2, v_3 be the vertices of an equilateral triangle of side 1 with centre 0 in a plane of R^d, let beta > sqrt3/2 and let p be any point of R^d. With the unit vectors u_i = v_i/|v_i|, sum u_i = 0:
 sum_i |p - v_i| >= sum_i <v_i - p, u_i> = sum_i |v_i| = sqrt3.
The two largest of the three distances, say to v_1 and v_2, have sum at least 2/sqrt3. Both are positive, since at most one distance is 0. As beta (|p - v_1| + |p - v_2|) > 1 = |v_1 - v_2|,
there is a point q on the segment from v_1 to v_2 with |q - v_1| < beta |p - v_1| and |q - v_2| < beta |p - v_2|. So 2 of 3 voters are lost and p is not a beta-plurality point.

## 6. An exact reformulation for every dimension
A **cap system** in R^d is a finite list of unit vectors e_1, ..., e_m with 0 in their convex hull, a number c in (0, 1) and a probability measure y on the unit sphere such that
y({u : <u, e_i> >= c}) > 1/2 for every i. Let sigma(d) be the supremum of c over all cap systems in R^d (d >= 2).

**Theorem 4 (PROVED).** For every d >= 2, beta*(d) = sqrt(1 - sigma(d)^2). So beta*(d) = sqrt3/2 holds if and only if no cap system in R^d has c > 1/2.
*Proof.* ">=" is Lemma 2: if V has no 1-plurality point, then e_1, ..., e_m, c, y form a cap system, so c <= sigma(d) and p is a sqrt(1 - c^2)-plurality point, sqrt(1 - c^2) >= sqrt(1 - sigma(d)^2).
"<=": let a cap system be given. The m caps cut the sphere into at most 2^m classes of points with the same J(u); moving the mass of each class to one of its points and then changing the finitely many masses
slightly to rational numbers with common denominator n, we may assume that y has mass n_k/n at u_k, k = 1, ..., K, with whole numbers n_k. Let V consist of n_k voters at the point c u_k for every k. As
 |c u_k - e_i|^2 = c^2 - 2c <u_k, e_i> + 1 <= 1 - c^2 if and only if <u_k, e_i> >= c,
the ball B(e_i, r) with r = sqrt(1 - c^2) contains more than n/2 voters, so R(e_i) <= r for every i. Let p be any point. Since 0 is in the convex hull of the e_i, some i has <e_i, p> <= 0,
so |e_i - p|^2 >= 1 + |p|^2 >= 1. For r < beta < 1 we get beta |e_i - p| > r >= R(e_i), and by Lemma 1 p is not a beta-plurality point. So beta*(d) <= sqrt(1 - c^2) for every cap system. QED

Examples with c = 1/2 exist in every dimension d >= 2 (so sigma(d) >= 1/2): let e_1, ..., e_{m-1} be unit vectors at angle pi/3 to a unit vector u, whose mean is u/2, and e_m = -u. Give y mass 1/2 - t at u and
mass (1/2 + t)/(m - 1) at the point halfway between e_i and e_m on the sphere, for each i <= m - 1; the angle between e_i and e_m is 2 pi/3, so each halfway point has angle pi/3 to both. The masses of the caps are 1/2 + t for e_m
and 1/2 - t + (1/2 + t)/(m - 1) for i <= m - 1, all above 1/2 for small t > 0. For m = 3 this is the equilateral triangle.
In these terms: Theorem 2 says c < 1/sqrt3 in every cap system, Theorem 3 says sigma(3) = 1/2 (a cap system with many vectors is first cut down by Caratheodory's theorem to m <= d + 1 of them with weights b_i > 0,
keeping c and y; then (2), (3) and, as in the proof of Lemma 2, (4) hold), and the open part of the conjecture says sigma(d) = 1/2 for d >= 5 (d = 4: Section 8).

## 7. Other majorities than one half
Let 1/2 <= tau < 1. Call p a (beta, tau)-point of V if for no q more than tau n indices satisfy |q - v_i| < beta |p - v_i|. For tau = 1/2 this is a beta-plurality point.

**Theorem 5 (PROVED).** Every finite multiset V in R^d has a (beta, tau)-point with
 (a) beta = 1/sqrt(2 - tau), for every d >= 1; (b) beta = sqrt3/2, if d >= 2 and tau >= (d - 1)/(d + 1); (c) beta = 1, if tau >= d/(d + 1).
So for d >= 4 the value sqrt3/2 is reached as soon as the winning majority is min(2/3, (d - 1)/(d + 1)) instead of 1/2, for example 3/5 for d = 4. (Part (c) is the classical bound d/(d+1) for majority cores.)
*Proof.* Replace k by floor(tau n) + 1 and "more than n/2" by "more than tau n" in Section 1. Lemma 1 and Lemma 2 and their proofs stay valid word for word, now with y(C_i) > tau in (3);
(4) still holds as tau >= 1/2, and so does the case R(o) = 0, where at most (1 - tau) n <= tau n indices can be lost. If V has a (1, tau)-point we are done. Otherwise take the cap system of Lemma 2 and argue as before.
(c) The m <= d + 1 caps have total mass above m tau >= m - m/(d + 1) >= m - 1, so some u lies in all of them, and 0 = <sum b_i e_i, u> >= c > 0, a contradiction. So this case does not occur.
(b) If m <= 2, or m = 3, the proof of Theorem 3 gives c <= 1/2. Let m >= 4. The total mass is above m tau >= m - 2m/(d + 1) >= m - 2, so some u lies in at least m - 1 caps, and not in all.
Say u is not in C_m. With B = 1 - b_m and w = sum_{i < m} b_i e_i = - b_m e_m we get b_m = |w| >= <w, u> >= c B and b_m = - <w, e_m> <= (1 - 2c^2) B as in Theorem 3, so c <= 1/2.
(a) As in Theorem 2 there is u with B = b(J(u)) > tau, and c^2 B <= (1 - 2c^2)(1 - B). So c^2/(1 - 2c^2) <= (1 - B)/B < (1 - tau)/tau, which gives c^2 (2 - tau) < 1 - tau and 1 - c^2 > 1/(2 - tau). QED

## 8. Dimension four
Take a cap system as in Lemma 2 and put k = 1 - c^2 > 0. A set J of indices is **small-cap** if one unit vector lies in all C_i, i in J. Subsets of small-cap sets are small-cap; by (3) every pair is small-cap.
For mu, nu in R^m let Q(mu, nu) = <sum mu_i e_i, sum nu_i e_i> - c^2 (sum mu_i)(sum nu_i). Let d_i be the i-th unit vector of R^m and b_S the vector with entries b_i for i in S and 0 otherwise. Then
 (Q1) Q(d_i, d_i) = k. (Q2) Q(b, b) = -c^2, by (2). (Q3) Q(mu, mu) >= 0 if mu >= 0 has small-cap support, since |sum mu_i e_i| >= <sum mu_i e_i, u> >= c sum mu_i.
 (Q4) Q(d_i, d_j) >= -k for all i, j; this is (4).
 (Q5) Let S be small-cap and N_S = sqrt(Q(b_S, b_S)/k). If S with j is small-cap, then Q(b_S, d_j) >= -k N_S:
   0 <= Q(b_S + t d_j, b_S + t d_j) = k N_S^2 + 2t Q(b_S, d_j) + k t^2 for all t >= 0; if Q(b_S, d_j) < 0 take t = -Q(b_S, d_j)/k.

**Lemma 3 (cyclic partition, PROVED).** Let the index set be the disjoint union of nonempty small-cap sets A, B, C such that A with j is small-cap for every j in B, B with j for every j in C, C with j for every j in A. Then c <= 1/2.
*Proof.* Let x, y, z be the b-masses of A, B, C, x + y + z = 1, and n_A = min(N_A, x), n_B = min(N_B, y), n_C = min(N_C, z). By (Q4) and (Q5), Q(b_A, d_j) >= -k n_A for j in B, so Q(b_A, b_B) >= -k n_A y;
likewise Q(b_B, b_C) >= -k n_B z and Q(b_C, b_A) >= -k n_C x. Hence -c^2/k = Q(b, b)/k >= (n_A^2 - 2 n_A y) + (n_B^2 - 2 n_B z) + (n_C^2 - 2 n_C x).
As 0 <= n_A <= x, n_A^2 - 2 n_A y = (y - n_A)^2 - y^2 >= (D_1^+)^2 - y^2 with D_1 = y - x and D^+ = max(0, D), D^- = max(0, -D); likewise with D_2 = z - y, D_3 = x - z. Now
x^2 + y^2 + z^2 = 1/3 + (1/3) sum D_i^2. Since sum D_i = 0, at most two D_i are positive, so sum (D_i^-)^2 <= (sum D_i^-)^2 = (sum D_i^+)^2 <= 2 sum (D_i^+)^2 and sum D_i^2 <= 3 sum (D_i^+)^2.
So -c^2/k >= sum (D_i^+)^2 - 1/3 - (1/3) sum D_i^2 >= -1/3, that is 3c^2 <= 1 - c^2. QED

**Theorem 6 (PROVED).** beta*(4) = sqrt3/2.
*Proof.* The upper bound is Section 5. For the lower bound we show c <= 1/2 for m <= 5. For m <= 4 this is the proof of Theorem 3. Let m = 5.
If a small-cap set has 4 or 5 elements: 5 is impossible (0 = <sum b_i e_i, u> >= c), and for 4 the single-complement step of Theorem 3 gives c <= 1 - 2c^2, c <= 1/2. So let all small-cap sets have at most 3 elements.
(i) For every v there is a small-cap triple not containing v: the four other caps have total mass above 2, so some u lies in at least 3 of them.
(ii) For every v there is a small-cap triple containing v: 2 y(C_v) + sum_{i != v} y(C_i) > 3, so for some u twice [v in J(u)] plus |J(u) without v| is at least 4; as |J(u)| <= 3, v is in J(u) and |J(u)| = 3.
Let H be the graph on the 5 indices whose edges are the complements of small-cap triples. By (i) every vertex lies on an edge, by (ii) no vertex lies on all edges. If any two edges met, H would be a star or a triangle (plus isolated
vertices); a star has a vertex on all edges, a triangle leaves two vertices without edge. So there are disjoint edges f and g. The fifth vertex lies on an edge, whose other end is in f or g. After renaming, {2,3}, {1,4}, {1,5} are edges,
so {1,4,5}, {2,3,5}, {2,3,4} are small-cap. Lemma 3 with A = {1}, B = {2,3}, C = {4,5} applies: {1,2}, {1,3} are pairs, {2,3,4} and {2,3,5} are small-cap, and {4,5,1} is small-cap. QED

## References
[1] On beta-plurality points in spatial voting games. SoCG 2020; ACM Transactions on Algorithms 17, 2021. arXiv 2003.07513.
[2] Plurality in spatial voting games with constant beta. AAAI 2021; Discrete & Computational Geometry, 2024. arXiv 2005.04799.
