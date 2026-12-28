# Mixtures of proxies: distortion, computation, few candidates

PROVED: a rule (mixtures of proxies, Theorem F4) with distortion at most 1 + 2 lambda if every pair (i,j) for the chosen j passes at lambda; it is computable in polynomial time (Proposition F11); with it
3.122, 3.18, 3.30, 3.394, 3.60, 3.80 for m = 5, 6, 7, 8, 9, 10 (Theorem F7, computer-assisted, integer certificates; m = 8 by the path rule, PROOF.md, Section 8); and a constant below 1 + 2 sqrt 2 for all m if no pair is nearly unanimous (Theorem F9).
OPEN: a constant lambda < sqrt 2 for all m.

PROVED = complete proof here; NUMERICAL = floating point. [1], [2]: see the end. Notation of PROOF.md. "Path rule" is the rule of PROOF.md with the published parameter or a smaller one.
D(a,b) = w_ba = share of voters that prefer b to a; D(a,b) + D(b,a) = 1; (T): D(a,c) <= D(a,b) + D(b,c).

## 1. Definition and distortion (PROVED)

**Source statement** ([1, Lemma 1] = [2, Corollary 4.3]). SC(j) <= (1+2 lambda) SC(i) if there is a candidate k with k = i or w_ij <= lambda w_ki such that for all partitions C = I + J with i, k in I and j in J:
min_{a in I} w_aj <= lambda max_{b in J} max{w_bi, w_bk}.

**Definition.** Let lambda >= 1. For distinct i, j and k != j let G*(i,j,k) be the directed graph on C with an arc a -> b if w_bj <= lambda max{w_ak, w_ai}. A pair (i,j) is *fully bad* if for every admissible k (k = i, or k != j and w_ij <= lambda w_ki)
neither i nor k is reachable from j in G*(i,j,k). (Put w_aa := 0. This only concerns arcs out of i or k and arcs into j, which play no role for reachability of i or k from j.) A candidate j is *fully unblanketed* if (i,j) is not fully bad for every i != j. The *full rule* chooses the first fully unblanketed candidate in a fixed order.

**Lemma F1.** Let k be admissible for (i,j). A partition I + J = C with i, k in I, j in J and min_{a in I} w_aj > lambda max_{b in J} max{w_bi, w_bk} exists if and only if neither i nor k is reachable from j in G*(i,j,k).
Proof. If neither is reachable, let J be the set of candidates reachable from j. No arc leaves J, so w_aj > lambda max{w_bk, w_bi} for all a in I, b in J. Conversely, a path from j to i or k has a first arc a -> b with a in J, b in I, and w_bj <= lambda max{w_ak, w_ai}. QED

**Theorem F2.** If (i,j) is not fully bad, then SC(j) <= (1+2 lambda) SC(i) for every consistent d. So if every weighted tournament of a class has a fully unblanketed candidate, the full rule has distortion at most 1 + 2 lambda on this class.
This follows from the source statement and Lemma F1. Proof without the source, for completeness; it also gives Theorem F3.
Let d be consistent, x_c = d(i,c) for candidates c (d extended by shortest paths), n voters. For a voter v let A_v be the minimum of x_b over b = j and all b that v ranks below j, and let B_v be the maximum of 0 and all x_a - x_b with v ranking a above b.
 (1) d(v,j) - d(v,i) <= A_v, because d(v,j) <= d(v,b) <= d(v,i) + x_b for these b.
 (2) 2 d(v,i) >= B_v, because x_a <= d(v,i) + d(v,a) <= d(v,i) + d(v,b) <= 2 d(v,i) + x_b if v ranks a above b.
So it is enough to show sum A_v <= lambda sum B_v. If x_j = 0, all A_v are 0. Let x_j > 0 and for 0 <= t < x_j put I_t = {c : x_c <= t}, J_t = {c : x_c > t}. Then i in I_t and j in J_t.
Left side: A_v <= x_j, and A_v > t implies that v ranks every a in I_t above j. So (1/n) sum A_v <= integral over [0,x_j) of min_{a in I_t} w_aj dt.
Right side: let k be admissible and y = min(x_k, x_j). Let g_v(t) = 1 for t in [0,y) if v ranks k above i, and for t in [y,x_j) if v ranks some b in J_t above i or above k; otherwise g_v(t) = 0. The integral of g_v is at most B_v:
 if v ranks k above i (or k = i), then "b above k" implies "b above i", so g_v(t) = 1 implies t < x_b for some b that v ranks above i (b = k for t < y), and x_b = x_b - x_i <= B_v;
 if v ranks i above k, then g_v is 0 on [0,y), and for t >= y >= x_k (y = x_k, as otherwise the interval is empty) g_v(t) = 1 implies t < x_b for some b that v ranks above k, so the measure is at most x_b - x_k <= B_v for the largest such x_b.
So (1/n) sum B_v >= integral over [0,y) of w_ki dt + integral over [y,x_j) of max_{b in J_t} max{w_bi, w_bk} dt. For t < y (only if k != i) use min_{a in I_t} w_aj <= w_ij <= lambda w_ki. For t >= y we have k in I_t, and the partition (I_t,J_t) is not a violated one by Lemma F1. QED

**Theorem F3 (chain rule, a weaker requirement).** In the proof k may depend on d, that is on x. Call (i,j) *chain-bad* if there are sets J_1 < J_2 < ... < J_h (increasing), all with j inside and i outside, such that for every admissible k some J_s does not contain k and satisfies
min_{a not in J_s} w_aj > lambda max_{b in J_s} max{w_bi, w_bk}. If (i,j) is not chain-bad, then SC(j) <= (1 + 2 lambda) SC(i).
Proof. Fix d. The different sets J_t (0 <= t < x_j) form a chain. By assumption some admissible k is such that no J_t without k is violated for k. Use this k in the proof of Theorem F2: for t >= y the set J_t does not contain k. QED
Every chain-bad pair is fully bad, and every fully bad pair is bad for the path rule. So each rule needs at most the lambda of the previous one.

In terms of D and a cut value p: (i,j) is fully bad if and only if for every admissible k there is p with
 C*(k,i,j;p): a set U with i, k in U and j not in U, D(j,u) > lambda p for u in U, and D(k,x) <= p, D(i,x) <= p for x not in U.
The path rule asks only for D(k,x) <= p. For k = i the two conditions are the same.

## 2. Check of Theorem F2 on small profiles (NUMERICAL linear programs)
`sim/check_full_step1.py`: 60 random profiles with 3 to 5 candidates and 2 to 5 voters, 710 ordered pairs (i,j). For each pair the least lambda >= 1 for which (i,j) is not fully bad (exact fractions) and the exact worst consistent metric (linear program): the bound 1 + 2 lambda was never exceeded and was attained for 271 pairs. A second run (`strict`, 5 and 6 candidates) checked 163 pairs for which the full condition is strictly better than the path condition: never exceeded, attained 14 times.

## 3. Values of the full rule with (T) only (NUMERICAL)
A search over matrices with (T) found matrices without a fully unblanketed candidate at the following values of lambda. They are found by floating point search; no certificate is given here.
| m | full rule needs at least |
|---|---|
| 5, 6, 7, 8 | 1.1115, 1.1365, 1.1708, 1.1953 (the same as for the path rule) |
| 9, 10, 11, 12 | 1.2152, 1.2479, 1.2578, 1.3028 |
| 15, 18 | 1.3267, 1.3333 |
| 28, 32, 40 | 1.3399, 1.3445, 1.3453 |

So one proxy, even with both terms, is not enough for a constant near 1.1. This is the reason for the next section.

## 4. A stronger rule: mixtures of proxies (distortion bound PROVED, values NUMERICAL)

For a pair (i,j), a cut is a set U with i in U and j not in U; R is its complement. For a cut and a candidate k != j put
 mu(U) = min_{u in U} D(j,u),  r_k(U) = max_{y in R} max{D(k,y), D(i,y)} if k in U,  r_k(U) = D(i,k) if k in R.
**Definition.** (i,j) is *mixture-good* at lambda if there are weights omega_k >= 0 (k != j) with sum 1 and mu(U) <= lambda sum_k omega_k r_k(U) for every cut U. A candidate j is mixture-unblanketed if (i,j) is mixture-good for every i != j. Let lambda(i,j) in [0,infinity] be the least such lambda (it exists because the weights form a compact set).
The *mixture rule* chooses the candidate j with the least value of max_{i != j} lambda(i,j), the first one in a fixed order if there are several. It needs neither lambda nor m, and if some candidate is mixture-unblanketed at lambda, the chosen one is too.
It can be computed in polynomial time (Proposition F11).

**Theorem F4 (PROVED).** If (i,j) is mixture-good at lambda >= 0, then SC(j) <= (1 + 2 lambda) SC(i) for every consistent d.
Proof. Use the notation of the proof of Theorem F2. For *every* k != j (admissible or not) that proof shows (1/n) sum B_v >= integral over [0,x_j) of rho_k(t) dt with rho_k(t) = w_ki if x_k > t and rho_k(t) = max_{b in J_t} max{w_bi, w_bk} if x_k <= t.
With U = I_t and R = J_t this is rho_k(t) = r_k(I_t). Taking the average with weights omega_k gives (1/n) sum B_v >= integral of sum_k omega_k r_k(I_t) dt. Also (1/n) sum A_v <= integral of min_{a in I_t} w_aj dt = integral of mu(I_t) dt.
Every I_t with 0 <= t < x_j is a cut. So sum A_v <= lambda sum B_v, and the bound follows from (1) and (2). QED
**What is known and what is new here.** For each single proxy k the inequality for sum B_v is displayed in [2], in the proof of Lemma 4.2, and that display does not need admissibility. [2, Remark 1] discusses several proxies used one after the other and why this fails; [1, Section 6] names several proxies together as an open direction.
The new step is the average over the proxies with fixed weights. It is short, but it changes the condition from "one proxy survives all cuts" to a linear program.

**Lemma F5 (PROVED).** If (i,j) is not fully bad at lambda, it is mixture-good at lambda (take omega_k = 1 for the proxy k). So the mixture rule needs at most the lambda of the full rule.
Proof. Let k be admissible with a path from j to i or k in G*(i,j,k). For a cut with k in U, Lemma F1 gives mu(U) <= lambda r_k(U). For a cut with k in R, mu(U) <= D(j,i) = w_ij <= lambda w_ki = lambda r_k(U). QED

By the minimax theorem (finite number of cuts), (i,j) is mixture-bad at lambda if and only if there is a probability distribution on cuts U with E mu(U) > lambda E r_k(U) for every k != j. The condition is a linear program for each pair.
**Lemma F6 (PROVED).** If (i,j) is mixture-bad for w, it is mixture-bad for the restriction of w to every set of candidates that contains i and j. If no candidate is mixture-unblanketed, there is a cycle of distinct candidates in which every consecutive pair is mixture-bad.
Proof. Restrict the cuts: the minimum over a smaller U does not decrease, the maximum over a smaller R does not increase. The cycle is obtained as in [1, Lemma 3]. A cycle of length 2 or more exists because every j has some bad (i,j). QED

**Proposition F11 (PROVED).** lambda(i,j) is the value of a linear program whose size is polynomial in |C|. So the mixture rule is computable in polynomial time from the weighted tournament.
Proof. Put z_k = lambda omega_k. Then lambda(i,j) is the least sum_k z_k over z >= 0 (k != j) with sum_k z_k r_k(U) >= mu(U) for all cuts U, and infinity if no such z exists.
(1) Cuts with mu(U) = 0 give no condition. For v > 0 let S_v = {x : D(j,x) >= v}; j is not in S_v. The conditions together say: for every value v of the row of j with 0 < v <= D(j,i), every U with i in U and U a subset of S_v has sum_k z_k r_k(U) >= v.
 Indeed mu(U) >= v for these U, and a cut with mu(U) = v is one of them.
(2) Fix v and z. The minimum of sum_k z_k r_k(U) over these U is a minimum cut. Network: source s = i, one node for every other x in S_v, all points outside S_v are the sink t. For k != i, j: an arc s -> k of capacity z_k D(i,k).
 For k in S_v let c_k(y) = max{D(k,y), D(i,y)}, y != k, with positive values t_1 < t_2 < ... and t_0 = 0. For every l: a new node a_(k,l), an arc k -> a_(k,l) of capacity z_k (t_l - t_(l-1)), and arcs a_(k,l) -> y of infinite capacity for all y with c_k(y) >= t_l.
 Let U be the source side without the new nodes. If k is in R, the arc s -> k is cut and costs z_k D(i,k) = z_k r_k(U); the arcs k -> a_(k,l) cost nothing. If k is in U, a_(k,l) can be on the source side only if all y with c_k(y) >= t_l are in U.
 So the cheapest choice costs z_k (t_l - t_(l-1)) exactly for those l for which some y in R has c_k(y) >= t_l. The sum over l is z_k max_{y in R} c_k(y) = z_k r_k(U).
(3) By max-flow min-cut the condition for v says that this network has a flow of value v. The capacities are linear in z. So z and the flows for the at most |C| - 1 values v are the variables of one linear program, with O(|C|^4) variables for each pair (i,j). QED
Check of (2) with integers (`sim/mincut.py`): 451,677 networks with 3 to 8 candidates, maximum flow = minimum over all cuts in every case.

**Values (NUMERICAL, alternating linear programs).** On bad examples of the full rule the mixture rule needs much less: with 16 candidates (from rankings) 1.0054 in place of 1.3028, with 15 candidates 1.0000 in place of 1.3267.
Largest values found by a search over matrices with (T) and a bad cycle through all candidates (short runs, so lower estimates; m = 5, 6, 7, 12 confirmed with integers in Section 5):
| m | mixture rule | distortion bound | full rule |
|---|---|---|---|
| 5 | 1.0606 | 3.1212 | 3.2230 |
| 6 | 1.0808 | 3.1615 | 3.2730 |
| 7 | 1.0924 | 3.1848 | 3.3416 |
| 8 | 1.1037 | 3.2074 | 3.3906 |
| 9 | 1.1140 | 3.2280 | 3.4304 |
| 12 | 1.1331 | 3.2662 | 3.6056 |
Runs with 14, 15 and 16 candidates (2, 3 and 4 periods) gave 1.1166, 1.1298 and 1.1259, not more than m = 12.
Check of Theorem F4 (`sim/check_full_step1.py 5 25 mixture`): 28 pairs of random small profiles for which the mixture is strictly better than the full condition; the exact worst metric (linear program) never exceeded 1 + 2 lambda and reached it (up to 0.001) for 24 pairs.
For comparison: every deterministic C2 rule has distortion at least 3.1128 already for 5 candidates [2, Theorem 4.10] and at least 3.1828 for m >= 17 [1, Theorem 3].

## 5. Exact results for few candidates (PROVED, computer-assisted, integers)
**Reduction.** Let lambda >= 1 and let w have no mixture-unblanketed candidate. By Lemma F6 there are q >= 3 distinct candidates 0, ..., q-1 with all pairs (j-1,j), indices mod q, mixture-bad inside this set (q = 2 is impossible: both D(1,0) > lambda D(0,1) and D(0,1) > lambda D(1,0) would hold).
Bad at lambda' implies bad at every smaller lambda. So for m candidates it is enough to exclude q = 3, ..., m, each at some lambda_q <= lambda.
**Case tree** (`sim/lazytree.py`). Unknowns: the numbers D(a,b), a < b. Root: (T) for all triples and D(j-1,j) >= D(q-1,0) for all j (rotation). A question M names a pair (j-1,j) and weights omega (integers over 840).
As the pair is bad, some cut U has mu - lambda sum omega_k r_k > 0. Children: all choices of sides for the k with omega_k > 0. A question A names an earlier cut and a further candidate; children: it is in U, or in R.
Every branch gives linear inequalities: mu <= D(j,u) for u known in U; r_k >= D(k,y), D(j-1,y) for k in U and y known in R; r_k = D(j-1,k) for k in R. Every leaf has an integer combination of its inequalities that is impossible for unknowns in [0,1].
**Checker** (`sim/lazyverify.py`, no code shared with the search, integers only): rebuilds each inequality from the path, checks each combination, checks that at every node all answers are present. It rejects a tree with a removed leaf, with a changed multiplier, or with a smaller lambda (tested).

**Theorem F7 (PROVED, computer-assisted).** For realizable weighted tournaments on m candidates the mixture rule has distortion at most 1 + 2 lambda_m with
| m | lambda_m | distortion | leaves | before [1] |
|---|---|---|---|---|
| 5 | 1.061 | 3.122 | 583 | 3.3346 |
| 6 | 1.09 | 3.18 | 39351 | 3.3346 |
| 7 | 1.15 | 3.30 | 70230 | 3.8284 |
| 8 | 1.20 | 3.40 | 64874 | 3.8284 |
| 9 | 1.30 | 3.60 | 16292 | 3.8284 |
| 10 | 1.40 | 3.80 | 13706 | 3.8284 |
(q = 3 and 4 are excluded at 1.001 with 3 and 42 leaves.) For m = 8 the path rule gives the better value 1.197, that is 3.394 (PROOF.md, Theorem 3); by Lemma F5 and the remark after Theorem F3 the mixture rule never needs a larger lambda than the path rule, so 3.394 holds for the mixture rule too.
Certificates: `sim/certs/m*.gz` for q = 3, 4, 5, and `sim/trees/m*.xz` for all q. The files in sim/trees are the complete case trees without the integer multipliers; `python3 refill.py mix q P Q trees/NAME.xz NAME.gz` finds multipliers for one file. Check: `python3 -I lazyverify.py q P Q files`, with all files of one q together and lambda = P/Q written as in the search, because the multipliers depend on it: 1001/1000, 1001/1000, 1061/1000, 109/100, 23/20, 6/5, 13/10, 14/10 for q = 3, ..., 10 (115/100 instead of 23/20 is rejected).
**Proposition F8 (PROVED, integers, `sim/mixbarrier.py`, `sim/certs/barrier_m*.json`).** There are matrices with (T) for which every candidate is mixture-bad at lambda = 1.06 (m = 5), 1.08 (m = 6), 1.09 (m = 7), 1.13 (m = 12). Command: `python3 mixbarrier.py certs/barrier_m5.json 106 100`, and with 108, 109, 113 for m = 6, 7, 12.
So the least lambda for m = 5 with (T) lies in [1.06, 1.061]: the bound 1 + 2 lambda that this rule can give is between 3.12 and 3.122, and every deterministic C2 rule has distortion at least 3.1128. So the remaining gap for m = 5 is below 0.01.
With (T) alone the guarantee of the mixture rule for m >= 12 cannot be below 3.26: for m = 12 this is the matrix above, and larger m follow from
**Copy lemma (PROVED).** If every candidate is mixture-bad at lambda for w, the same holds after adding a copy c' of a candidate c (D(c,c') = 0, D(c',c) = 1, otherwise the rows and columns of c); (T) and realizability are kept (c' directly below c in every ranking).
Proof. Let j be a candidate with bad partner i and a distribution on cuts as after Lemma F5. If j != c, put c' on the side of c in every cut. Then mu and all r_k are unchanged and r_c' = r_c. If j = c, put c' into R. Again mu and the old r_k are unchanged, and r_c' = D(i,c) <= r_i because c is in R. For j = c' use the partner i of c and the same cuts with c and c' exchanged. QED
All four matrices are also mixtures of rankings (column generation in floating point, distance 0), so these limits hold on real profiles up to rounding, not only for (T).

## 6. All m: two partial results (PROVED) and what is open
**Theorem F9 (no nearly unanimous pair).** Let 0 < delta <= 1/2 and lambda = max(1.3804, sqrt(2 - 2 delta)). Every weighted tournament ((T) is not needed) with delta <= w_ab <= 1 - delta for all a != b, for any number of candidates, has a lambda-path-unblanketed candidate (hence a fully and a mixture-unblanketed one).
So on this class the three rules have distortion at most 1 + 2 lambda < 1 + 2 sqrt 2, with a bound that does not depend on m; for delta >= 0.0473 it is 3.761.
Proof. Take a counterexample and the notation of PROOF.md, Sections 3 to 5. The edge after F(k) = c_u is not admissible for k, so lambda w_{k,F(k)} < w_{c_u,c_{u+1}} <= 1 - delta. So y_t < (1 - delta)/lambda, that is the conclusion of Lemma A with kappa = delta, without its hypothesis (T).
Section 5 of PROOF.md with this kappa: configuration (1) gives lambda^2 < 2 - 2 delta, configuration (2) gives lambda^4 - lambda^3 < 1, that is lambda < 1.3803, and configuration (3) gives lambda^2 < 2 - (1+lambda) delta < 2 - 2 delta. All three contradict the choice of lambda. QED
Consequence: near sqrt 2 every bad example contains nearly unanimous pairs, more precisely a step of the bad cycle directly after a last target F(k) with loss tending to 0.

**Lemma F10 (the maximal lottery as a proxy).** Let D satisfy (T), and put r_j(U) := D(i,j) for every cut U of a pair (i,j). Let p be an optimal strategy of the symmetric game with D(a,b) (D(a,a) := 1/2): sum_k p_k D(k,y) <= 1/2 for all y, with equality on the support. Let (i,j) be a pair, U a cut and R its complement, and let R contain a point of the support. Then sum_k p_k r_k(U) >= (1 - u + u^2)/2 >= 3/8 with u = p(U).
(If j is in the support, this holds for all cuts.) The weights of a proxy distribution live on k != j. So if p_j > 0, take omega_i = p_i + p_j, omega_j = 0 and omega_k = p_k otherwise; this only increases the sum, since j is in R and so r_j(U) := D(i,j) <= r_i(U). With this omega every cut with mu(U) <= 3 lambda/8 for which R contains a point of the support satisfies the mixture condition.
Proof. Let r = 1 - u > 0. For k in U: r_k(U) >= average of D(k,y) over y ~ p restricted to R. For y in the support sum_k p_k D(k,y) = 1/2; averaging over R and subtracting the part k in R (which is r/2 by antisymmetry) gives sum_{k in U} p_k r_k(U) >= u/2.
For k in R: r_k(U) = D(i,k), so this part is r a with a = average of D(i,.) over R. Let b be the average over U (if u > 0). Then r a + u b = sum_k p_k D(i,k) >= 1/2, and b <= a + 1/2 by (T) in the form D(i,k) <= D(i,y) + D(y,k) and the average 1/2 of D(y,k) over R x U.
So a + u/2 >= 1/2, a >= r/2 (also for u = 0), and the sum is at least u/2 + r^2/2 = (1 - u + u^2)/2. QED

**OPEN:** a constant lambda < sqrt 2 for all m, for the full rule and for the mixture rule. The full rule needs more than 1.345 with (T) (Section 3, floating point). For the mixture rule no example above 1.14 is known, but only m <= 16 was searched, in short runs, and by Theorem F9 examples near sqrt 2 would need long chains of nearly unanimous steps, so small m says little.

## References
[1] Improved Metric Distortion Bounds for Deterministic Weighted-Tournament Voting Rules. arXiv 2608.15247v2, 2026.
[2] Metric Distortion for Tournament Voting and Beyond. EC 2025, arXiv 2505.13630v1.
