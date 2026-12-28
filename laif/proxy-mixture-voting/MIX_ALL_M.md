# Steps towards one constant for every number of candidates

The goal would be a constant lambda < sqrt 2 such that for every number of candidates some j is mixture-unblanketed. This is NOT proved. Below: what is proved on the way, two explicit choices that fail, and the exact obstacle.
PROVED = full proof in this file; SKETCHED; NUMERICAL = floating point, no certificate. References as in FULL_RULE.md.

## 0. Notation

D(a,b) = w_ba, D(a,b)+D(b,a) = 1, D(a,a) = 0, (T): D(a,c) <= D(a,b)+D(b,c). For a pair (i,j) and a cut U (i in U, j not in U), R = complement of U:
mu(U) = min_{u in U} D(j,u);  r_k(U) = max_{y in R} max(D(k,y), D(i,y)) for k in U;  r_k(U) = D(i,k) for k in R.
(i,j) is good at lambda if a distribution omega on k != j has mu(U) <= lambda sum_k omega_k r_k(U) for all cuts U. j is unblanketed if (i,j) is good for all i != j.
B_l(x) = {y : D(x,y) >= l}. u l-covers s if D(s,u) >= l and B_l(u) is a subset of B_l(s). J_l = set of candidates that nobody l-covers.
By Theorem F4 of FULL_RULE.md an unblanketed j has distortion at most 1 + 2 lambda. Admitting k = j as a proxy changes nothing, since D(i,j) <= r_i(U).

**Facts (PROVED).** (a) J_l is not empty, for 0 < l. If u l-covers s then B_l(u) is a proper subset of B_l(s), because u is in B_l(s) and not in B_l(u). A candidate with an inclusion-minimal B_l is therefore in J_l.
(b) Good pairs stay good when candidates are added: for V = U minus the new ones, mu(U) <= mu(V) and r_k(U) >= r_k(V).

## 1. Level lemma (PROVED)

**Lemma 1.** Let s be in J_l and U a cut of a pair (i,s) with mu(U) >= l. Then r_k(U) >= l for every k in U.
Proof. All of U lies in B_l(s). k is in B_l(s) and does not l-cover s, so some y has D(k,y) >= l and D(s,y) < l. Hence y is not in U (y = s is possible), y is in R, and r_k(U) >= D(k,y) >= l. QED
With l = 1/lambda and one proxy this gives the golden ratio (known type of argument).

## 2. Mixture over levels (PROVED)

**Theorem 2.** Let 1.39 <= lambda <= 1.46. (Used below: ln((2-lambda)/(lambda-1)^2) <= lambda, true at 1.39 because 1.3889 < 1.39 and then for all larger lambda, false at 1.3895; and (lambda-1)(lambda^2+1) <= lambda, true at 1.46, false at 1.47.) Let e = lambda-1, s in J_e, i != s, v = D(s,i).
Suppose that (*) for every t in [lambda e, v] there is z_t with D(s,z_t) <= t <= D(i,z_t). Then (i,s) is good at lambda.

Proof. Case v < e: use k = i. r_i(U) >= D(i,s) = 1-v > v/lambda >= mu(U)/lambda.
Case e <= v <= lambda e: i does not e-cover s, so some y has D(i,y) >= e > D(s,y). If y = s, use k = i: r_i(U) >= D(i,s) >= e >= v/lambda. Otherwise use k = y: if y is in R, r_y = D(i,y) >= e >= v/lambda; if y is in U, r_y >= D(y,s) > 1-e >= e.
Case v > lambda e. The z_t can be chosen piecewise constant in t. Note z_t != s because D(i,s) = 1-v < 1/2 <= lambda e <= t. Put mass a on z_{lambda e} and density 1/(lambda(t-e)) dt on z_t for t from m1 = lambda e (1 + a(lambda-1)) to v (no density if m1 >= v).
Mass: g(a) = a + (1/lambda) ln((v-e)/((lambda-1) e (1+a lambda))) as long as m1 <= v, since m1 - e = (lambda-1)e(1+a lambda). If v <= lambda^2 e take a = 1 and no density. Otherwise m1 < v for all a in [0,1], g(0) <= 1 by v <= 1 and the condition on lambda, g(1) > 1, so some a in [0,1] has g(a) = 1.
Cuts with m = mu(U) >= e: for t < m, z_t is in R (D(s,z_t) <= t < m), so its r is D(i,z_t) >= t. For t >= m, r >= e: by Lemma 1 if z_t is in U, and because D(i,z_t) >= t if it is in R.
So the mixture is >= e >= m/lambda for m <= lambda e; >= e + a(lambda-1)e = m1/lambda >= m/lambda for lambda e < m <= m1; and >= m1/lambda + (m-m1)/lambda = m/lambda for m > m1.
Cuts with m < e: if z_t is in U, r >= D(z_t,s) >= 1-t; if it is in R, r >= t >= 1/2 >= 1-t. So the mixture is >= 1 - E[t]. If g(a) = 1, then E[t-e] = a(lambda-1)e + (v-m1)/lambda = v/lambda - e, so E[t] = v/lambda and 1 - v/lambda >= 1 - 1/lambda = e/lambda >= m/lambda.
If a = 1 without density, E[t] = lambda e and 1 - lambda e >= e/lambda by the second condition. QED

**Consequence (PROVED).** In a tournament without an unblanketed candidate at 1.39, every s in J_{0.39} has an i and a level t in [0.542, D(s,i)] such that D(i,z) >= t implies D(s,z) > t. So i covers s strictly at a HIGH level t, although nobody covers s at the low level 0.39.
Remark (SKETCHED). A level gap (a,b) without a z_t costs the extra mass (x-1-ln x)/lambda with x = (b-e)/(a-e). At lambda = sqrt 2 one gap with x up to about 1.7 is still harmless; for several gaps the sum of x - 1 - ln x must stay below 0.186.

## 3. Removing nearly unanimous pairs (PROVED)

**Proposition 3.** Let 0 < delta <= 1/4 and c = 2 delta (1+1/lambda). Suppose every finite tournament with (T) and delta <= D(a,b) <= 1-delta for all a != b has a j such that every i != j has an omega with sum_k omega_k r_k(V) >= mu(V)/lambda + c for all cuts V. Then EVERY finite tournament with (T) has an unblanketed candidate at lambda.

Proof. Let x -> y if D(y,x) < delta. By the known theorem that every digraph has a quasi-kernel there is a set Q without arrows inside such that every x outside Q reaches Q in at most two steps. So delta <= D <= 1-delta inside Q, and by (T) every x has y in Q with D(y,x) < 2 delta (y = x if x is in Q).
Let j be the candidate that the hypothesis gives for Q, i != j any candidate, y in Q as above.
If y = j then mu(U) <= D(j,i) < 2 delta, and k = i has r_i(U) >= D(i,j) > 1 - 2 delta >= 2 delta/lambda.
If y != j take omega for the pair (y,j) in Q. For a cut U of (i,j) put V = (U cap Q) with y added; j is not in V. D(j,y) >= D(j,i) - D(y,i) gives mu(V) >= mu(U) - 2 delta. For every k in Q, k != j: r_k(U) for (i,j) is at least r_k(V) for (y,j) minus 2 delta. Indeed
 k in U: R contains Q minus V and D(i,z) >= D(y,z) - D(y,i); k not in U, k != y: D(i,k) >= D(y,k) - 2 delta; k = y not in U: D(i,y) > 1 - 2 delta.
So the mixture for U is >= mu(V)/lambda + c - 2 delta >= mu(U)/lambda - 2 delta/lambda - 2 delta + c = mu(U)/lambda. QED
This removes the arbitrarily long chains of nearly unanimous steps that stopped the bad-cycle argument, at the price of the additive slack c (about 3.4 delta). It does not bound the number of candidates that remain.

## 4. Shape of a minimal counterexample (PROVED)

**Proposition 4.** Let C be inclusion-minimal without an unblanketed candidate at lambda. Then every j has exactly one bad partner, and the bad pairs form one cycle through all of C.
Proof. For x in C let j_x be unblanketed in C minus x. By fact (b) the pairs (i,j_x), i != x, are good in C, so (x,j_x) is bad and x is the only bad partner of j_x. So x -> j_x is injective, hence a permutation. The vertices of one of its cycles form a set C' in which each j still has a bad partner (fact (b)), so C' = C. QED

## 5. Potential rules fail (PROVED)

**Proposition 5.** Let phi be nondecreasing with phi(1/3)+phi(2/3) > 2 phi(1/2) and phi(x) > phi(1/2) for x > 1/2, and let j minimise sum_{y != j} phi(D(j,y)). For every lambda < 2 there is a matrix with (T) in which the only minimiser j has a mixture-bad partner at lambda.
Proof. Candidates i, j and three groups of n clones, D = 1/2 inside a group and 2/3 (cyclically) between groups, D(j,y) = 1/2, D(i,y) = 1/2+eps for y in the groups, D(j,i) = 1-eps. (T) is checked directly.
Up to terms that do not depend on n, the sums are 3n phi(1/2) for j, 3n phi(1/2+eps) for i, and n(phi(1/3)+phi(1/2)+phi(2/3)) for a clone. So for large n only j is minimal. For U = {i}: mu(U) = 1-eps, and every r_k(U) is D(i,k) or max_y D(i,y), so it is at most 1/2+eps. Hence lambda >= (1-eps)/(1/2+eps). QED
Exact check with fractions (`sim/clones.py`, whole matrix and unique minimiser): phi = max(0,x-1/2): m = 11 gives 1.5, m = 14 gives 1.727, m = 53 gives 1.941; phi = max(0,x-1/2)^2: m = 20 gives 1.5; phi = x^2: m = 41 gives 1.727; phi = x^4: m = 32 gives 1.727; phi = x^8: m = 44 gives 1.5.
In a search with m <= 8 the potential max(0,x-1/2)^2 never needed more than 1.16. A low value for few candidates is NO evidence for a rule that counts candidates.
Whether these matrices come from rankings was not checked.

## 6. The support of the maximal lottery fails, whatever omega is (PROVED)

**Proposition 6.** For every lambda < 2 there is a matrix with (T) in which EVERY candidate in the support of EVERY maximal lottery is mixture-bad at lambda.
Proof. Candidates a_1..a_n, b_1..b_n and c slightly above 1/(2n). D(a_s,a_t) = D(b_s,b_t) = 1/2, D(b_s,a_t) = 1/2+c for s != t, D(b_s,a_s) = c, D(a_s,b_s) = 1-c. (T) is checked directly.
Let p be uniform on the a's. Each b_s loses strictly against p, since (1/n)((n-1)(1/2+c)+c) = 1/2 + c - 1/(2n) > 1/2. So p is maximal, and by complementary slackness no maximal lottery gives weight to a b.
A maximal lottery q on the a's must have (1-q_s)(1/2+c) + q_s c >= 1/2, so q_s <= 2c < 1/(n-1) for every s, hence all q_s > 0. So the support is always {a_1,...,a_n}.
The cut {b_s} of the pair (b_s,a_s) has mu = 1-c, and r_k = D(b_s,k) or max_y D(b_s,y), so r_k <= 1/2+c for every k. Hence lambda >= (1-c)/(1/2+c) -> 2. QED
Exact check with fractions: `sim/support.py` (m = 10: 1.499, m = 32: 1.823).
Consequence: the choice "j from the support of the maximal lottery" cannot give a constant below 2, not even with the best j in the support and the best omega. The good candidates here are the b's, which the lottery never uses.
As a proxy distribution omega the lottery is still useful (Lemma F10 of FULL_RULE.md), only the choice of j must come from elsewhere.

## 7. The threshold mixture rule: an explicit rule for every m (definition and bound PROVED, values NUMERICAL)

For a pair (i,j) and a level m in (0, D(j,i)] let S_m = {x : D(j,x) >= m} and
 rho_k(m) = D(i,k) if k is not in S_m;  rho_k(m) = min(D(i,k), max_{y not in S_m} max(D(k,y), D(i,y))) if k is in S_m, k != i;  rho_i(m) = max_{y not in S_m} D(i,y).   (y = j is allowed)
(i,j) is *threshold-good* at lambda if weights omega on k != j have sum_k omega_k rho_k(m) >= m/lambda for every value m <= D(j,i) of the row of j.
**Proposition 7 (PROVED).** Threshold-good implies mixture-good. So a candidate j that is threshold-good against every i has distortion at most 1+2 lambda.
Proof. A cut U with mu(U) = m lies in S_m, so R contains the complement of S_m. If k is in R, r_k(U) = D(i,k) >= rho_k(m). If k is in U, then k is in S_m and r_k(U) is the maximum over R, hence at least the maximum over the complement of S_m. For k = i only the second case occurs. QED
The test of one pair is a linear program with at most |C| rows and columns, so the rule is computable in polynomial time. 
*Copies (PROVED).* Let the value of j be the least lambda at which j is threshold-good against every i, and the value of the matrix the least value of a candidate. Adding a copy c' of c (same rows and columns, D(c,c') = x) does not change max(1, value).
For j other than c, c' the row of c' gives nothing that c, or i if i = c, does not give. For j = c a possible new level x has the same rho_k as the next higher level, and rho_c' <= rho_i. The new pair (c',c) has D(c,c') = x and rho_c'(m) >= 1 - x, so it is good at 1 if x <= 1/2; if x > 1/2 this holds for the pair (c,c').
So the better of the two copies keeps max(1, value). Below 1 the value can change, which does not matter for the bound.
 Lemma 1 and Theorem 2 are special cases (they only use bounds of this kind).

Values, floating point, without a program in this folder (the inequality "threshold value >= mixture value" was checked on 46,778 random pairs, m = 4 to 7):
known bad examples: m = 5: 1.0606, 6: 1.0808, 7: 1.0924, 12: 1.1331 (the same values as for the mixture rule), 16: 1.0757, an example from rankings with 20 candidates (path rule 1.326): 1.000.
Adversarial search (alternating linear programs, 40 seconds each): m = 6: 1.1298, m = 9: 1.1298, m = 12: 1.103 (search not converged; by cloning the largest value for m = 12 is at least that for m = 6).
**The exits D(k,y) are needed.** If the exits of k are used only for y = j ("row-only rule": only the rows of i and j count), the search gives 1.2232 for m = 5 and 1.41421 for m = 6, 7, 9, that is sqrt 2 up to 1e-5, and never more.
The extremal matrix for m = 6 has only the entries 3-2 sqrt 2, sqrt 2-1, 2-sqrt 2, 2 sqrt 2-2. In it one bad level per candidate is enough (2-sqrt 2 or 2 sqrt 2-2, alternating along the cycle of bad pairs). With the exits all these pairs become good.

## 8. Chains of cuts, and a global argument that works for one cut (PROVED)

**Definition.** (i,j) is *chain-mixture-bad* at lambda if there are nested cuts U_1 < U_2 < ... < U_h (i in all, j in none) and a probability nu on them with E mu(U) > lambda E r_k(U) for every k != j.
**Theorem 8.** If (i,j) is not chain-mixture-bad at lambda, then SC(j) <= (1+2 lambda) SC(i) for every consistent d.
Proof. In the proof of F4 the cuts are I_t = {c : d(i,c) <= t}, 0 <= t < d(i,j). For a fixed d they are nested. That proof gives (1/n) sum A_v <= int mu(I_t) dt and (1/n) sum B_v >= int r_k(I_t) dt for every k != j. By assumption some k (which may depend on d) has int mu(I_t) dt <= lambda int r_k(I_t) dt. QED
So the adversary has to use one nested family; the mixture rule has to survive all distributions on cuts. Chain-mixture-bad implies mixture-bad. This combines Theorem F3 (chains, one proxy) with F4.

**Theorem 9 (one cut, lambda = 1, every m).** There is a j such that for every i and every cut U of (i,j) some k != j has mu(U) <= r_k(U).
Proof. For a set U (not empty, not C) let X(U) = max {D(u,y) : u in U, y not in U}. For a cut U of (i,j) the maximum of r_k(U) over k != j is X(U): r_u(U) >= D(u,y) for u in U, and all other terms are of this kind.
Suppose every j has a set U_j that does not contain j with D(j,u) > X(U_j) for all u in U_j. Put W_0 = C and construct W_0 > W_1 > ... with the property: j in W_n implies that U_j is a subset of W_n.
Given W_n (not empty), let b in W_n have the least X(U_b) among all j in W_n, and W_(n+1) = U_b. It lies in W_n and does not contain b, so it is strictly smaller. Let j be in W_(n+1) and u in U_j. If u were not in W_(n+1), then D(j,u) <= X(W_(n+1)) = X(U_b) <= X(U_j) < D(j,u), a contradiction. So the property holds again. The sets are never empty, but C is finite. Contradiction. QED
The proof uses neither (T) nor D(a,b)+D(b,a) = 1. It is a global choice of j (descent to a set with the least exit) and not a bad-cycle argument.
So a counterexample above lambda = 1 needs at least two cuts for some pair, and all loss above 1 comes from the fact that ONE mixture omega has to serve several cuts.

## 9. One level per pair: the constant 1.3247 for every m (PROVED)

Let lambda_1 = 1.32472 be the root of lambda^3 = lambda + 1, and alpha = lambda/(1+lambda). For lambda >= lambda_1: 1/lambda^2 <= alpha.
**Definition.** Let m > 0. (i,j) is *bad at the single level m* if there is a probability nu on cuts U of (i,j), all with mu(U) >= m, such that E r_k(U) < m/lambda for every k != j.
**Theorem 10.** Let lambda >= lambda_1. In every finite tournament (only D(a,b)+D(b,a) = 1 is used) there is a j such that no pair (i,j) is bad at a single level m > alpha. In other words, for every i and every m in (alpha, D(j,i)] some omega, which may depend on m, has sum_k omega_k r_k(U) >= m/lambda for ALL cuts U with mu(U) >= m.

Proof. The last sentence is the minimax theorem. Suppose every j has a partner i(j), a level m(j) > alpha and nu_j. Let F(j) be the union of the sets U in the support of nu_j. Then i(j) is in F(j), j is not in F(j), and D(j,u) >= m(j) for u in F(j).
 (P1) If D(i(j),y) >= m(j)/lambda, then y is in F(j). Otherwise y is in R for all U, and r_k(U) >= m(j)/lambda always, for k = i(j).
 (P2) If k != j, D(i(j),k) >= m(j)/lambda and D(k,y) >= m(j)/lambda, then y is in F(j). Otherwise r_k(U) >= D(k,y) if k is in U, and r_k(U) = D(i(j),k) if k is in R, so again E r_k >= m(j)/lambda.
Start anywhere and put c_(n+1) = i(c_n), m_n = m(c_n), F_n = F(c_n). Then c_(n+1) is in F_n and not in F_(n+1).
Call n+1 a *drop* if m_(n+1) < m_n/lambda. If n+1 is not a drop, then F_(n+1) is a subset of F_n by (P1), because D(c_(n+1),y) >= m_(n+1) >= m_n/lambda for y in F_(n+1); it is a proper subset because of c_(n+1).
If there are finitely many drops, the sets F_n decrease strictly for ever, which is impossible. So there are infinitely many. Let b < b' be two consecutive drops. We show that F_b' is a proper subset of F_b; this is again impossible for ever, and proves the theorem.
 m_b < m_(b-1)/lambda <= 1/lambda, so m_b/lambda < 1/lambda^2 <= alpha < m_n for every n. In particular b+1 is not a drop, so b' >= b+2.
 There is no drop at b+1, ..., b'-1, so F_b contains F_(b+1), which contains F_(b'-1), which contains c_b'. Hence D(c_(b+1),c_b') >= m_(b+1) > m_b/lambda, and c_b' != c_b because c_b is not in F_b.
 For y in F_b': D(c_b',y) >= m_b' > m_b/lambda. (P2) for j = c_b and k = c_b' gives y in F_b. So F_b' is a subset of F_b, and c_b' is in F_b but not in F_b'. QED

**Remarks.** (a) If all cuts in the support are nested and have the same mu = m, then m > alpha holds automatically: a point u of the smallest cut with D(j,u) = m lies in all cuts, so r_u >= D(u,j) = 1-m always, and 1-m < m/lambda. So by Theorem 8, for the candidate j of Theorem 10, the metrics with SC(j) > (1+2 lambda) SC(i) are among those whose cuts have at least two different values mu.
(b) The extremal matrices found so far for the threshold rule of Section 7 (1.1298) and for the row-only rule (sqrt 2) use one level per pair. By Theorem 10 no example of that kind can exceed 1.3247 for the mixture rule if the levels are above alpha = lambda/(1+lambda) (0.57), or if the cuts of each pair are nested (Remark (a)). For low levels and cuts that are not nested this is open: single pairs that are bad at the level 0.5 up to lambda = 2 exist: candidates i, j, a, b with D(j,i) = 0.95, D(j,a) = D(j,b) = D(a,b) = 1/2, D(i,a) = D(i,b) = 0 and the cuts {i,a}, {i,b} with weight 1/2 each.
(c) What is missing for the goal is the step from omega depending on the level m to one omega for all levels.

## 10. Two-step version of Theorem 2, for cuts with mu >= lambda-1 (PROVED)

**Theorem 11.** Let lambda and e = lambda-1 be as in Theorem 2 and s in J_e. Suppose some probability nu on cuts U of (i,s), ALL with mu(U) >= e, has E mu(U) > lambda E r_k(U) for every k != s. Then there is a level t in [lambda e, D(s,i)] such that
 B_t(i) is a subset of B_t(s), and B_t(k) is a subset of B_t(s) for every k in B_t(i).
Proof. Let v = D(s,i). If v <= lambda e, then Lemma 1 gives r_i(U) >= e >= v/lambda >= mu(U)/lambda for all these cuts, a contradiction. Let v > lambda e and suppose that no t in [lambda e, v] has the property. Then for every t there are k_t and y_t with D(s,y_t) < t <= D(k_t,y_t), and k_t = i or D(i,k_t) >= t. (k_t != s, since D(i,s) = 1-v < t.)
Use the weights of Theorem 2 on k_t instead of z_t. For a cut with mu(U) = m >= t the point y_t is in R. So r_(k_t)(U) >= D(k_t,y_t) >= t if k_t is in U, and r_(k_t)(U) = D(i,k_t) >= t if it is in R. For t > m >= e: r >= e by Lemma 1 if k_t is in U, and r >= t > e if it is in R.
These are the two facts used in Theorem 2 for the cuts with mu(U) >= e, so the mixture is >= mu(U)/lambda for all cuts in the support of nu, a contradiction. QED
The restriction mu(U) >= e is needed for this proof: if mu(U) < e, both k_t and y_t may lie in U, and only r >= 1-D(s,k_t) is left, which can be near 0. (For the one-step statement B_t(i) in B_t(s) Theorem 2 needs no restriction.)
Compare (P1) and (P2) in Theorem 10: a bad s in J_e behaves like a candidate that is bad at the single level t.

## 11. Levels in a band, and high levels (PROVED)

**Theorem 12.** Let lambda > 1, kappa >= 1 and kappa^2 (1+lambda) <= lambda^3 (lambda = 1.3248: kappa = 1; lambda = 1.40: kappa = 1.069; lambda -> sqrt 2: kappa -> 1.0824). In every finite tournament with D(a,b)+D(b,a) = 1 there is a j such that no pair (i,j) is chain-mixture-bad at lambda through nested cuts whose values mu(U) all lie in one interval [m, kappa m] (m may depend on the pair).
So for this j, SC(j) <= (1+2 lambda) SC(i) for every i and every consistent d for which mu(I_t), 0 <= t < d(i,j), varies at most by the factor kappa.
Proof. As for Theorem 10, with m_n = the least mu in the support of nu for c_n, V_n = E mu <= kappa m_n and E_n = V_n/lambda. (P1) and (P2) hold with the threshold E_n in place of m(j)/lambda (then E r_k >= E_n, a contradiction). Drop: m_(n+1) < E_n. Without a drop F_(n+1) is a proper subset of F_n.
A point u of the smallest cut with D(c_n,u) = mu <= kappa m_n lies in all cuts, so r_u >= 1 - kappa m_n for all cuts, hence 1 - kappa m_n < E_n <= kappa m_n/lambda, that is m_n > alpha/kappa with alpha = lambda/(1+lambda).
For a drop b: m_b < V_(b-1)/lambda <= 1/lambda, so E_b <= kappa m_b/lambda < kappa/lambda^2 <= alpha/kappa < m_n for every n. This is all that the comparison of two consecutive drops in the proof of Theorem 10 needs. The last sentence is Theorem 8. QED

**Theorem 13.** Let lambda > 1. In every finite tournament there is a j such that no pair (i,j) is mixture-bad at lambda through cuts that all have mu(U) >= 1/lambda.
Proof. Otherwise E_n = V_n/lambda <= 1/lambda <= D(c_(n+1),y) for all y in F_(n+1), so (P1) gives F_(n+1) in F_n in every step, properly. There is no infinite strictly decreasing sequence of finite sets. QED

**What a counterexample must look like now (PROVED consequence).** In a tournament without a chain-unblanketed candidate at lambda just below sqrt 2, some j is bad only through nested cuts whose mu-values differ by more than 8 percent, and some j (perhaps another one) is bad only through families that contain a cut with mu < 1/lambda = 0.7071. (For other candidates nothing is claimed.)

**The obstacle, in one inequality (PROVED).** Let i = i(j), write the nested cuts as U_j(t), t in [0,1] (quantiles of nu_j), and V_j = int mu_j. If V_i >= V_j/lambda, then there is a t with U_i(t) a proper subset of U_j(t). Proof: otherwise some y in U_i(t) is outside U_j(t) for every t, so r_i(U_j(t)) >= D(i,y) >= mu_i(t), and E r_i >= V_i >= V_j/lambda. QED
In Theorems 10 to 13 one t (the last cut) works in every step of the descent. In general the t may change from step to step, and then the sets need not form a decreasing sequence. This change of t is the exact point where the proof stops.

## 12. Open
- One omega for all levels. Theorem 10 gives an omega for each level m, so it is NOT a distortion bound of 1 + 2 * 1.3247.
- Theorem F9 of FULL_RULE.md does not give the additive slack c that Proposition 3 needs, so the two together do not solve the case of all m.
- Whether the matrices of Propositions 5 and 6 come from rankings was not checked.
- Theorems 2 and 11 and Proposition 3 were tested numerically on small random tournaments, without a violation. For Theorems 10, 12 and 13 the values found by such searches stay far below the bounds, so there only the proof counts.
