# The path rule of [1] with the triangle constraint

This file has the part that FULL_RULE.md builds on: the model, the published existence proof in the form needed here, and few candidates for the rule of [1].
PROVED = complete proof below. NUMERICAL = floating point.

## 1. Model

- C is a finite set of m >= 2 candidates. A profile is a finite list of n >= 1 strict rankings of C (one per voter).
- For a != b, w_ab is the fraction of voters that rank a above b. So w_ab + w_ba = 1.
- A weighted tournament w is *realizable* if it comes from a profile. Every realizable w satisfies, for distinct a, b, c,
  (T) w_ac >= w_ab + w_bc - 1,
  because a voter who ranks a above b and b above c ranks a above c. This condition is known: the proof of [2, Theorem 4.10] states it as w_ab + w_bc + w_ca <= 2, and [1, Section 6] proposes to use restrictions of this kind in the existence proof.
- A pseudometric d on voters and candidates is *consistent* with the profile if d(v,a) <= d(v,b) whenever v ranks a above b. SC(a) is the sum of d(v,a) over all voters.
- A deterministic C2 rule maps w (and nothing else) to one candidate. Its distortion on m candidates is the least D such that, for every profile with m candidates and every consistent d,
  the selected candidate j has SC(j) <= D * SC(i) for every candidate i.

For lambda >= 1 and distinct j, k let G(j,k) be the directed graph on C with an arc a -> b (a != b) if and only if w_bj <= lambda * w_ak, where w_jj := 0 and w_kk := 0 are never used
(only arcs with b != j and a != k matter for paths from j to k).
A candidate k != j is *admissible* for a pair (i,j), i != j, if k = i or w_ij <= lambda * w_ki.
The pair (i,j) is *bad* if no candidate that is admissible for (i,j) is reachable from j in G(j,k).
A candidate j is *lambda-path-unblanketed* if (i,j) is not bad for every i != j.

Known facts used:
- (K1) [1, Lemma 2]. If (i,j) is not bad, then SC(j) <= (1 + 2 lambda) SC(i) for every consistent d.
- (K2) [1, Lemmas 3 to 7], restated in Section 3 in the form needed here.

## 2. Statement

**Theorem 1 (PROVED, given K1 and K2).** Let m >= 5 and lambda_m = sqrt(2 - 2 (1 + sqrt 2)^(1-m)).
Every realizable weighted tournament on m candidates has a lambda_m-path-unblanketed candidate.
Hence the rule that selects the first such candidate in a fixed order is a deterministic C2 rule with distortion at most 1 + 2 lambda_m < 1 + 2 sqrt 2 on m candidates.

For m = 5, 6, 7 and 8 Theorem 3 below is stronger, and for m = 9 and 10 FULL_RULE.md, Theorem F7. So Theorem 1 gives the best bound of these files only for m >= 11, and there the gain over 1 + 2 sqrt 2 is at most 0.0003.
The gain is exponentially small in m. The theorem shows that the constant 1 + 2 sqrt 2 is not attained by this rule family at any fixed m once realizability is used.

## 3. What is used from the published proof

Fix lambda with 1 < lambda <= sqrt 2 and suppose that no candidate is lambda-path-unblanketed.

(a) [1, Lemma 3] There is a cycle c_0 -> c_1 -> ... -> c_{q-1} -> c_0 of distinct candidates such that every (c_i, c_{i+1}) is bad, and every bad pair (i,j) has w_ij > lambda w_ji, that is
    w_ij > lambda/(1+lambda) and w_ji < 1/(1+lambda).
(b) [1, Lemma 4 and its proof] For k = c_s let F(k) = c_u be the head of the last edge, in the order (c_s,c_{s+1}), ..., (c_{s+q-1}, c_{s+q} = k), for which k is admissible. Then
    s+1 <= u <= s+q-2, k is not reachable from F(k) in G(F(k),k), and lambda/(1+lambda) < w_{k,F(k)} < 1/lambda.
    F has a cycle; label its vertices by Z_r so that F(t) = t+1. Write y_t = w_{t,t+1}.
(c) [1, Lemmas 5 and 6] With R_t the set of cycle vertices reachable from t+1 in G(t+1,t): t+1 in R_t, t not in R_t, and w_{b,t+1} > lambda w_{a,t} for a in R_t and b in Z_r \ R_t.
(d) [1, Lemma 7] One of three configurations occurs, where E_t = R_t \ R_{t-1}:
    (1) distinct s, t with s in R_t and t in R_s;  (2) E_t and E_{t+1} both nonempty;  (3) E_t nonempty, b not in R_t, t+1 not in R_{b-1}.

## 4. A sharper upper bound on y_t

**Lemma A.** Let w be realizable and kappa = (1+lambda)^(1-m). For every k on the bad cycle, w_{k,F(k)} < (1 - kappa)/lambda.

Proof. Let k = c_s and F(k) = c_u, and put z_i = w_{k,c_i} for u <= i <= s+q-1. These c_i are distinct from k, because u >= s+1 and i <= s+q-1.
Let u <= i <= s+q-2. The edge (c_i, c_{i+1}) comes after the last edge for which k is admissible, so k is not admissible for it. Its head c_{i+1} differs from k because i+1 <= s+q-1.
So nonadmissibility means w_{c_i,c_{i+1}} > lambda z_i. By (T), z_{i+1} >= z_i + w_{c_i,c_{i+1}} - 1 > (1+lambda) z_i - 1.
Put e_i = 1/lambda - z_i. Since (1+lambda)/lambda - 1 = 1/lambda, the last inequality is the same as e_{i+1} < (1+lambda) e_i.
The final edge (c_{s+q-1}, k) is bad, so z_{s+q-1} = w_{k,c_{s+q-1}} < 1/(1+lambda) by (a), and e_{s+q-1} > 1/lambda - 1/(1+lambda) = 1/(lambda(1+lambda)) > 0.
Going back from i = s+q-1 to i = u takes s+q-1-u <= q-2 <= m-2 steps, and each step divides by 1+lambda > 1. Therefore
e_u > (1/lambda) (1+lambda)^(-1-(m-2)) = kappa/lambda, that is z_u < (1-kappa)/lambda. QED

## 5. Proof of Theorem 1

Let Y = (1-kappa)/lambda, so y_t < Y for all t by Lemma A. Take lambda = lambda_m and kappa = (1+lambda_m)^(1-m). As lambda_m < sqrt 2, kappa > (1+sqrt 2)^(1-m), hence

  (5.1) lambda^2 = 2 - 2(1+sqrt 2)^(1-m) > 2 - 2 kappa.

For m >= 5: (1+sqrt 2)^(1-m) <= (1+sqrt 2)^(-4) = 17 - 12 sqrt 2 < 0.0295, so lambda^2 > 1.941 and lambda > 1.393.

Suppose that no candidate is lambda-path-unblanketed. By (d) one of the three configurations occurs.

Configuration (1). By (c) at index t with a = s, b = t: y_t > lambda w_st. By (c) at index s with a = t, b = s: y_s > lambda w_ts. The sum gives lambda < y_s + y_t < 2Y = 2(1-kappa)/lambda,
so lambda^2 < 2 - 2 kappa, which contradicts (5.1).

Configuration (2). Let p_t be the maximum of w_{a,t} over a in R_t. As t+1 is in R_t, p_t >= 1 - y_t > 1 - 1/lambda. As t is not in R_t, (c) with b = t gives y_t > lambda p_t, so p_t < 1/lambda^2.
If E_t is nonempty, choose a in R_t \ R_{t-1} and u in R_{t-1} with w_{u,t-1} = p_{t-1}. By (c) at index t-1, p_t >= w_{a,t} > lambda p_{t-1}. So E_t and E_{t+1} nonempty give
1/lambda^2 > p_{t+1} > lambda^2 p_{t-1} > lambda^2 - lambda, that is lambda^4 - lambda^3 < 1. But lambda^3 (lambda - 1) is increasing in lambda and at 1.393 it is larger than 2.70 * 0.393 > 1.06. Contradiction.

Configuration (3). Choose a in E_t. Since t in R_{t-1} and a not in R_{t-1}, (c) at index t-1 gives w_{a,t} > lambda w_{t,t-1} = lambda (1 - y_{t-1}) > lambda (1-Y). Since a in R_t and b not in R_t,
(c) at index t gives w_{b,t+1} > lambda w_{a,t} > lambda^2 (1-Y). Since b in R_{b-1} and t+1 not in R_{b-1}, we have b != t+1, and (c) at index b-1 gives
w_{t+1,b} > lambda w_{b,b-1} = lambda (1-y_{b-1}) > lambda (1-Y). The two left sides sum to 1, so
1 > (lambda^2 + lambda)(1-Y) = (lambda+1)(lambda - 1 + kappa) = lambda^2 - 1 + (1+lambda) kappa, that is lambda^2 < 2 - (1+lambda) kappa < 2 - 2 kappa. This contradicts (5.1).

So a lambda_m-path-unblanketed candidate exists. The rule reads only w, and by (K1) its choice j satisfies SC(j) <= (1 + 2 lambda_m) SC(i) for every i. QED

## 6. What an improvement for all m has to use (PROVED)

**Proposition 2.** Let 1 <= lambda < sqrt 2. The following two conditions on a cycle Z_r of F, together with (T) for all triples of cycle vertices, have a solution: t is not reachable from t+1 in G(t+1,t), and lambda/(1+lambda) < w_{t,t+1} < 1/lambda, for every t.
So these conditions alone cannot exclude any lambda < sqrt 2. (The solution is not a tournament without unblanketed candidates: it does not come from a cycle of bad pairs.)

Machine check: `sim/check_upper.py` (exact fractions) passes at lambda = 1.39, 1.40, 1.41, 1.414, 1.4142135; it computes the reachable sets from the definition. It also checks the arithmetic of Theorem 1.

Proof. It is enough to treat 1.39 <= lambda < sqrt 2: for a smaller value every arc of G is an arc for the larger one, and the two bounds on w_{t,t+1} become weaker, so the example for 1.39 still works. Let 1.39 <= lambda < sqrt 2, r = 8, indices mod 8, and choose y with lambda/2 < y < 1/lambda (possible because lambda^2 < 2). Define for t in Z_8
- w_{t,t+1} = y;  w_{c,c'} = 1/2 for c, c' both even;
- w_{a,a+2} = 0.72 and w_{a,a+4} = 1/2 for a odd;
- w_{a,c} = 0.49 for a odd, c even, c not in {a-1, a+1};
- the reverse entries by w_ba = 1 - w_ab.
Let R_t = {t+1,...,t+6} for t even and R_t = {t+1,t+2} for t odd.
Cuts for t even: the largest w_{a,t} with a in R_t is 1/2 (values 1-y, 0.49, 1/2). The vertices outside R_t are t and t-1, with w_{t,t+1} = y > lambda/2 and w_{t-1,t+1} = 0.72 > lambda/2.
Cuts for t odd: w_{t+1,t} = 1-y and w_{t+2,t} = 0.28, and 1-y < 1 - lambda/2 <= 0.305, so lambda * max <= 0.432. Every b outside R_t has w_{b,t+1} in {y, 1/2, 0.49}. Both cuts hold.
Also lambda/(1+lambda) < lambda/2 < y < 1/lambda.
(T) says that w_ab + w_bc + w_ca <= 2 for every ordered triple of distinct vertices. Every entry is at most 0.72, and entries above 0.51 occur only on steps t -> t+1 (value y < 0.72) and a -> a+2 with a odd (0.72).
A cyclic triple with at most one such entry has sum at most 0.72 + 2 * 0.51 < 2. Three such entries are impossible, because the steps would add up to at most 6 < 8. Two such entries in a row, followed by the closing entry:
t odd: y + y + w_{t+2,t} = 2y + 0.28; t even: 2y + 1/2 < 1.94; a -> a+2 -> a+4: 1.44 + 1/2; a -> a+2 -> a+3: 0.72 + y + 0.51 < 1.95; a-1 -> a -> a+2: y + 0.72 + 0.49 < 1.93. All are below 2. QED

Consequence: every proof of a constant below 1 + 2 sqrt 2 for all m along this route that uses only (T) has to use the original cycle of bad pairs beyond (b). Lemma A does this, but only with an exponentially small gain.

## 7. Few candidates (computer-assisted): reduction to finitely many linear systems

**Lemma D (PROVED).** Let lambda >= 1 and let w be a weighted tournament without a lambda-path-unblanketed candidate. Then there are q >= 3 and distinct candidates c_0, ..., c_{q-1} such that, with Q = {c_0,...,c_{q-1}} and indices mod q,
for every j and every k in Q \ {c_j}: k is not admissible for (c_{j-1}, c_j), or no path from c_j to k in G(c_j, k) stays inside Q. If this holds for lambda, it holds for every smaller value that is at least 1.

Proof. Every candidate c has some i for which (i,c) is bad; following these partners gives a cycle of bad pairs (c_{j-1}, c_j). The proxy k = i shows that w_ij > lambda w_ji for a bad pair (i,j). Badness says that no admissible k is reachable from c_j in G(c_j,k), in particular not inside Q. A cycle has q >= 2, and q = 2 would give
w_01 > lambda w_10 > lambda^2 w_01, which is false. For lambda' < lambda every arc of G and every admissible proxy for lambda' is one for lambda, so the condition passes to lambda'. QED

For fixed q identify Q with {0,...,q-1}. The unknowns are w_ab for a < b in [0,1]. The case tree rests on the following lemma.

**Lemma E (PROVED).** Let j != k be in Q. No path from j to k in G(j,k) stays inside Q if and only if there is a number p in [0,1] with w_jk <= p, w_kj > lambda p and, for every other v in Q, w_vk <= p or w_vj > lambda p.
Proof. If k is not reachable, let R be the set of vertices reachable from j inside Q, and p = max of w_ak over a in R. No arc leads from R to Q \ R, so w_bj > lambda w_ak for all a in R and b in Q \ R, hence w_bj > lambda p for these b, in particular for b = k. For a in R, w_ak <= p.
Conversely, let U consist of k and all v other than j with w_vk > p. Then w_bj > lambda p >= lambda w_ak for b in U and a in Q \ U, so no arc leads from Q \ U, which contains j, to U, which contains k. QED
So for every ordered pair (j,k) one of two cases holds: (N) k != j-1 and w_{j-1,j} > lambda w_{k,j-1}; (C) k is admissible and p as in Lemma E exists. In case (C) the tree splits further, for a named v, into w_vk <= p, or w_vk > p and w_vj > lambda p. The numbers p are extra unknowns in [0,1].
By a rotation of the cycle one may assume that w_{q-1,0} is the largest of the numbers w_{j-1,j}. Every leaf has an integer combination of its inequalities and of (T) that is impossible for unknowns in [0,1].

`sim/verify_path.py` checks this with integers only: it rebuilds every inequality from its definition, checks that the leaves cover all cases, and checks the combination at every leaf. It shares no code with the search `sim/search_path.py`, which uses floating point only to find the tree.

## 8. Statement for few candidates

**Theorem 3 (PROVED, computer-assisted).** Every realizable weighted tournament with m candidates has a lambda-path-unblanketed candidate for
  m = 5: lambda = 89/80;  m = 6: lambda = 91/80;  m = 7: lambda = 1171/1000;  m = 8: lambda = 1197/1000.
Hence deterministic C2 rules reach distortion 3.225 for m = 5, 3.275 for m = 6, 3.342 for m = 7 and 3.394 for m = 8.
The published values are 3.3346 for m = 5 and 6 [1, Theorem 2], and 1 + 2 sqrt 2 = 3.8284 for m = 7 and 8 [1, Theorem 1].

Proof. Suppose that a realizable w on m candidates has no such candidate. It satisfies (T), so Lemma D gives a cycle length q with 3 <= q <= m and a solution of the system of Section 7 for q at the stated lambda, and also at every smaller value that is at least 1.
The case trees below are complete, and every leaf passed the exact check. The values of lambda do not decrease with q, so there is no solution for any q <= m. Then use (K1), or FULL_RULE.md, Theorem F2, which is proved there: a pair that is not bad is not fully bad. QED

| q | lambda | leaves | file |
|---|---|---|---|
| 3 | 1001/1000 | 2 | sim/certs/path_q3_1001_1000.gz |
| 4 | 1001/1000 | 5 | sim/certs/path_q4_1001_1000.gz |
| 5 | 89/80 | 56 | sim/certs/path_q5_89_80.gz |
| 6 | 91/80 | 544 | sim/certs/path_q6_91_80.gz |
| 7 | 1171/1000 | 3,227 | sim/certs/path_q7_1171_1000.gz |
| 8 | 1197/1000 | 300,933 | sim/trees/path_q8_1197_1000.xz |

Check: `python3 -I verify_path.py q P Q file.gz` with lambda = P/Q as in the table. The file for q = 8 is the complete case tree without the integer multipliers; first run `python3 refill.py path 8 1197 1000 trees/path_q8_1197_1000.xz path_q8.gz`, then check path_q8.gz in the same way.

**How sharp this is.** There are matrices with (T) and without a lambda-path-unblanketed candidate at lambda = 1.111 (m = 5), 1.136 (m = 6), 1.170 (m = 7) and 1.195 (m = 8); `sim/sharp.py` checks them with fractions.
So for proofs that use only (T) these values are nearly the best for this rule. For m >= 6, (T) does not describe all realizable tournaments, but all four matrices lie in the convex hull of the ranking tournaments (floating point).

## References
[1] Improved Metric Distortion Bounds for Deterministic Weighted-Tournament Voting Rules. arXiv 2608.15247v2, 2026.
[2] Metric Distortion for Tournament Voting and Beyond. EC 2025, arXiv 2505.13630v1.
