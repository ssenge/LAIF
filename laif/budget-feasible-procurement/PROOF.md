# Deterministic truthful procurement with a budget, additive values: a ratio below 3, a lower bound above 1 + sqrt 2, and the exact values for three and four sellers

## 0. Model and results
n sellers, seller i has a public value v_i > 0 and a private cost c_i >= 0; the budget is 1. A deterministic mechanism maps the cost vector c to a set W(c) of winners and
payments. It is truthful, individually rational (no truthful seller has negative utility), and the payments sum to at most 1.
v(X), c(X) are sums over X. OPT(c) = max v(X) over the sets X with c(X) <= 1 (integral knapsack). Ratio = supremum of OPT(c)/v(W(c)) over all c with OPT(c) > 0.
A seller with cost above 1 can never be bought, because a winner is paid at least the cost.
Fact F. If W is monotone (a winner who lowers the own cost still wins) and for every c the thresholds t_i(c_-i) = sup{ x : i in W(x, c_-i) } of the winners sum to at
most 1, then W with threshold payments (losers get nothing) is truthful, individually rational and within the budget. Conversely in every truthful, individually rational
mechanism W is monotone (if i wins at cost c with payment p and loses at c' < c with payment h, then p - c >= h >= p - c', which is impossible), the payment of i when winning does not depend on c_i, so it is at least t_i, and payments are never negative; so the thresholds of the winners sum to at most 1.
(This covers both conventions for losers: if a loser may get a payment, the payment of a winner is its threshold plus the payment when losing, so it is at least the threshold as well.)

Theorem 1 [PROVED]. For every number of sellers and all values there is a deterministic truthful mechanism with ratio at most 2.98.
  (Known before: 3, which is exact when OPT is replaced by the fractional knapsack optimum; the lower bound for OPT is 1 + sqrt 2.)
Theorem 2 [PROVED]. For three sellers the best possible ratio over all values is exactly 1 + sqrt 2.
  For values a >= b >= g there is a mechanism with ratio min{ max(1 + (b+g)/a, 1 + g/b), 1 + a/b }; for values (a,1,1), a >= 1, this is the exact value.
Theorem 3 [PROVED]. For n >= 4 sellers no deterministic truthful mechanism has a ratio below 1 + t = 2.52137..., where t^3 = t + 2 (values t, t^2 - 1, 1, 1; Section 7).
Theorem 4 [PROVED]. For four sellers the best possible ratio over all values is exactly 1 + t = 2.52137... (Section 8).
For two sellers with values a >= b the exact value is 1 + b/a (known argument, Remark in Section 6).

## 1. Inflated costs and pruning
Constants: th = 9/100, eta = 1/50.
Inflated cost f(x) = x for x <= 1/2 and f(x) = max(x, x/2 + 1/4 + th) for x > 1/2. So f jumps by th at 1/2, f is strictly increasing, x <= f(x) <= x + th, and
f(x) = x unless 1/2 < x < 1/2 + 2 th.
Remove all sellers with cost above 1 (a seller above 1 loses, and whether i is removed depends only on c_i). Put d_i = v_i/f(c_i) (infinite for cost 0). Order the sellers by decreasing d_i, ties by index; S_k = the first k sellers, d_{n+1} = 0.
For a set X let tau(X) = v(X) - max value in X. Let K be the largest k with tau(S_k) <= d_k (k = 1 qualifies). Put S = S_K and r = max(tau(S), d_{K+1}).

Lemma 1. (i) d_i >= r for i in S and d_i <= r for i not in S. (ii) tau(S) <= r < v(S).
(iii) If i in S lowers its cost and nothing else changes, S and r do not change.
(iv) i in S implies c_i <= cap_i := sup{ x : f(x) <= v_i/r }, and cap_i <= v_i/r.
     If v_i/r <= 1/2 + th then cap_i <= 1/2; if v_i/r = 1/2 + A with A > th then cap_i = 1/2 + min(A, 2(A - th)).
Proof. (i) d_i >= d_K >= tau(S), and d_K >= d_{K+1} >= d_j for j outside S. (ii) tau(S) < v(S) as values are positive. K+1 (if <= n) fails, so
d_{K+1} < tau(S_{K+1}) = v(S) + v_{K+1} - max(S_{K+1}) <= v(S). (iii) i moves forward in the order, so the first K sellers are the same set and their smallest d does
not fall: k = K still qualifies. For k > K the sets S_k and the numbers d_k are the same as before, so they still fail. So K, S and d_{K+1} are unchanged.
(iv) f(c_i) = v_i/d_i <= v_i/r, and f(x) >= x. For x > 1/2 the condition f(x) <= 1/2 + A says x <= 1/2 + A and x <= 1/2 + 2(A - th); for A <= th no x > 1/2 qualifies.  QED

Lemma 2 (second stage). Let a rule choose winners inside S by sequential offers: the rule depends only on r and the values in S; the sellers of S are asked one after the
other, each at most once, seller i accepts an offer P_i iff c_i <= P_i, and P_i and the order depend only on earlier answers. If in every run the sum of
min(P_i, cap_i, 1) over the accepting sellers is at most 1, the whole mechanism (pruning, then the rule) has monotone winners and threshold payments within the budget.
Proof. Let i win at c. If i lowers its cost, S and r stay the same by Lemma 1(iii), the sellers asked before i answer as before, i gets the same offer P_i and accepts.
So W is monotone. Let x be any cost of i at which i wins (others fixed). Of the two costs x and c_i lower the larger one to the smaller one: r and S are the same at both,
so P_i is the same and x <= min(P_i, cap_i, 1). So the threshold of i is at most min(P_i, cap_i, 1).  QED
"Seller i is bought at cap" means the offer cap_i; it is always accepted. A set X of S bought at caps costs at most v(X)/r.

## 2. Upper bound for OPT
Lemma 3. Let O be an optimal set. Let s = 1 if O \ S contains a seller of cost above 1/2, else s = 0. Then
   OPT <= sum over i in O cap S of (v_i - r c_i) + r + r th s,                                        (1)
every term v_i - r c_i with i in S is >= 0, and if s = 1 then every other seller in O has cost below 1/2. In particular, if c_i >= l_i for the sellers i of a set N in S,
   OPT <= v(S) + r - r sum over N of l_i + r th.                                                       (2)
Proof. For i outside S, v_i = d_i f(c_i) <= r f(c_i), and f(c_i) <= c_i, or 1/2 < c_i and f(c_i) <= c_i + th. As c(O) <= 1, at most one seller in O costs more than 1/2.
So v(O \ S) <= r c(O \ S) + r th s <= r - r c(O cap S) + r th s. This gives (1). For i in S, r c_i <= r f(c_i) <= v_i. If s = 1 the other sellers of O cost less than
1 - 1/2 together. (2): extend the sum in (1) to all of S, which adds only terms >= 0.  QED

## 3. The rule: r not close to v(S)
If S has only one member, buy it at price 1: by (2) OPT <= v(S) + r(1 + th) < (2 + th) v(S), ratio below 2.1. From now on S has at least two members, so
r >= tau(S) > 0. Scale the values so that v(S) = 1. Let a be a seller of largest value in S (smallest index), p its value, T = S \ {a}, q = v(T) = 1 - p. By Lemma 1(ii) q <= r < 1.
Put e = 1 - r > 0 and e1 = (2 th + eta)/(1 + 2 th) = 0.2/1.18 = 0.16949...

Case 1: e >= e1. Put R = 2 + r(1 + 2 th) and beta = (R p - 1 - r th)/r.
 (1a) beta > 1: buy a at price 1. By (2) OPT <= 1 + r + r th < R p.
 (1b) beta < 0: buy T at caps (cost q/r <= 1). R p < 1 + r th, so R q = R - R p > 1 + r + r th >= OPT.
 (1c) 0 <= beta <= 1: offer beta to a. If a accepts, offer (1 - beta) v_i/q to every i in T. If a refuses, buy T at caps.
   Payments: at most beta + (1 - beta) = 1, or q/r <= 1.
   If a accepts and the accepting sellers of T have value u, the refusing ones have total cost at least (1 - beta)(q - u)/q, so by (2)
   OPT <= 1 + r + r th - r(1 - beta)(q - u)/q =: h(u). h(0) = 1 + r beta + r th = R p and h(q) = 1 + r + r th <= R. h is linear, so OPT <= h(u) <= R(p + u).
   If a refuses, c_a > beta and OPT <= 1 + r + r th - r beta = 2 + r + 2 r th - R p = R(1 - p) = R q, and the value bought is q.
 So the ratio is at most R = 2 + (1 - e)(1 + 2 th) = 3 + 2 th - e(1 + 2 th) <= 3 - eta.

## 4. The rule: r close to v(S)
Now e < e1, so r > 1 - e1 = 0.8305... By (2) always OPT <= 1 + r + r th = 1 + (1 - e)(1 + th) <= 2 + th.                      (3)

Case 2: some j in S has e <= v_j <= 1/2 - th (take the smallest index). Buy S \ {j} at caps, cost at most (1 - v_j)/r <= 1, and offer 1 - (1 - v_j)/r to j.
 If j accepts, all of S is bought: ratio <= 2 + th. If j refuses, c_j > 1 - (1 - v_j)/r and by (2) OPT <= 1 + r - r + (1 - v_j) + r th <= 1 + (1 - v_j) + th, the value
 bought is 1 - v_j >= 1/2 + th, so the ratio is at most 1 + (1 + th)/(1/2 + th) = 3 - 2 th/(1 + 2 th) = 3 - 0.1525... < 2.98.

Otherwise every seller of S has value < e (tiny) or > 1/2 - th = 0.41 (large). At most two are large, since 3 * 0.41 > 1. At least one is large: if all were tiny, then
p < e = 1 - r <= 1 - q = p, a contradiction. So a is large.

Case 3: the tiny sellers have total value z >= e. Add tiny sellers in index order to a group G until v(G) >= e; then v(G) < 2e. Buy S \ G at caps: cost at most
 (1 - v(G))/r <= 1. By (3) the ratio is at most (1 + (1 - e)(1 + th))/(1 - 2e), which increases in e and is at most 1.90526/0.66101 = 2.8824 at e = e1.

Case 4: z < e and a is the only large seller. Buy a at price 1; p = 1 - z > 1 - e1, ratio <= 1.9053/0.8305 < 2.3.
 [(3) at e = 0 is 2 + th = 2.09; the quotient (1 + (1 - e)(1 + th))/(1 - e) is at most its value at e1, below 2.3.]

Case 5: z < e and there are exactly two large sellers, a and b, with values a >= b (the same letters for the values). Z = the tiny sellers, a + b + z = 1.
 Write a/r = 1/2 + A, 1/r = 1 + e', so e' = e/r, and z' = z/r < e'. Then b/r = 1/2 + e' - A - z'. As a >= (1 - z)/2 > r/2, A > 0.
 e' < e1/(1 - e1) = (2 th + eta)/(1 - eta) = 0.2/0.98 = 0.20409.
 Let X = (a + z)/r and Y = (b + z)/r = 1/2 + e' - A <= X. As b > 1/2 - th, X < (1/2 + th)/r < 0.59 * 1.20409 = 0.71042.

Case 5a: A <= th. By Lemma 1(iv) cap_a <= 1/2 and cap_b <= 1/2 (b <= a). Buy a and b at caps. The value is 1 - z > 1 - e1, ratio < 2.3 as in Case 4.

Case 5b: A > th. Let w = min(A, 2(A - th)) > 0, so cap_a = 1/2 + w. Note 1/2 + w + z' <= 1/2 + A + z' = X < 1.
 Rule K1: buy a at cap; offer 1/2 - w to b; if b refuses, buy Z at caps.
 Rule K2: offer 1/2 to a. If a accepts, offer 1/2 to b, and if b refuses, buy Z at caps. If a refuses, buy b and Z at caps.
 Payments: K1 at most (1/2 + w) + (1/2 - w) or 1/2 + w + z' < 1. K2 at most 1, or 1/2 + z' < 1, or (b + z)/r = q/r <= 1.
 Use K1 if min(3A - e' - w - th, 2A - th) >= eta X, otherwise K2.

 If b is bought together with a, the value is a + b = 1 - z > 1 - e and the ratio is < 2.3 as in Case 4. All other outcomes:

 K1, b refuses. c_b > 1/2 - w, value bought a + z = r X. If b is in O, then (1), with the sum extended to S, gives OPT <= 1 + r - r(1/2 - w) + r th, that is
   OPT/r <= 3/2 + e' + w + th.                                                                         (4)
 If b is not in O, then (1) gives OPT <= a + z + r + r th, that is OPT/r <= X + 1 + th.                (5)
 Compare with (3 - eta) X, where 3X >= 3/2 + 3A: (4) is at most (3 - eta) X when 3A - e' - w - th >= eta X, and (5) when 2A - th >= eta X.
 So the ratio is at most 3 - eta whenever K1 is used.

 K2, a accepts and b refuses. c_b > 1/2, value a + z. If b is in O, then s = 0 in Lemma 3 (two sellers of cost above 1/2 do not fit), so OPT/r <= 1 + e' + 1 - 1/2 =
 3/2 + e', which is at most (3 - eta) X when 3A - e' >= eta X. If b is not in O, (5) holds again: enough is 2A - th >= eta X.
 K2, a refuses. c_a > 1/2, value b + z = r Y. If a is in O, then s = 0 and OPT/r <= 3/2 + e'; as 3Y = 3/2 + 3e' - 3A, enough is 2e' - 3A >= eta Y.
 If a is not in O, (1) gives OPT/r <= Y + 1 + th; as 2Y = 1 + 2e' - 2A, enough is 2e' - 2A - th >= eta Y.

 It remains to see that these four conditions hold whenever K1 is not used. Put m = 0.01421 > eta * 0.71042 >= eta X >= eta Y. Since A > th, 2A - th > th > m.
 So K1 not used means 3A - e' - w - th < m.
 If A >= 2 th, then w = A and 3A - e' - w - th = 2A - e' - th >= 3 th - e' > 0.27 - 0.2041 > m, so K1 is used.
 If th < A < 2 th, then w = 2A - 2 th, and K1 not used means e' > A + th - m. Together with e' < 0.20409 this gives A < 0.20409 - 0.09 + 0.01421 = 0.1283. Then
   3A - e' > 0.27 - 0.2041 > m;   2A - th > m;
   2e' - 3A > 2A + 2 th - 2m - 3A = 0.18 - 2m - A > 0.18 - 0.02842 - 0.1283 = 0.02328 > m;
   2e' - 2A - th > th - 2m = 0.06158 > m.
 So in Case 5b the ratio is at most 3 - eta = 2.98.

The rule in every case consists of offers in the sense of Lemma 2, and which case applies depends only on r and the values in S. In every run the accepted offers, cut at
cap_i, sum to at most 1. By Lemma 2 and Fact F the mechanism is truthful, individually rational and within the budget, and its ratio is at most 2.98.  QED (Theorem 1)

## 5. Three sellers: mechanism (Theorem 2, upper part)
Values a >= b >= g of sellers 1, 2, 3.
Mechanism A: buy the first seller in the order 1, 2, 3 with cost at most 1, at price 1. One winner, threshold 1, monotone. The ratio is at most (a+b+g)/a if c_1 <= 1,
at most (b+g)/b if c_1 > 1 >= c_2, and 1 otherwise. Together max(1 + (b+g)/a, 1 + g/b).
Mechanism B: let w = min(1, max(c_1, c_2)). If c_1 <= 1 or c_2 <= 1: buy the cheaper one of the sellers 1, 2 (ties: seller 1), and buy seller 3 iff c_3 <= 1 - w.
If c_1, c_2 > 1: buy seller 3 iff c_3 <= 1.
Payments: let c_1 <= 1 or c_2 <= 1. Seller 1 wins iff c_1 <= min(1, c_2), seller 2 wins iff c_2 <= 1 and c_2 < c_1, and the threshold of the winner equals w in both cases.
w does not depend on c_3, so the threshold of seller 3 is 1 - w. The sum is at most 1. If c_1, c_2 > 1, only seller 3 can win, with threshold 1. The rule is monotone.
Ratio of B. (i) If all three fit, c_3 <= 1 - c_1 - c_2 <= 1 - w, so seller 3 is bought beside seller 1 or 2: ratio <= (a+b+g)/(b+g) <= 1 + a/b. (ii) If the best set has at
most two members and contains seller 1 or 2, then a seller of value at least b is bought and OPT <= a + b: ratio <= 1 + a/b. (iii) If the best set is {3}, then
c_1, c_2 > 1 (a single affordable seller 1 or 2 is at least as good) or the value bought is at least b >= g; the ratio is 1.
Taking the better of A and B (the values are public) gives the formula in Theorem 2. If 1 + (b+g)/a and 1 + a/b were both above 1 + sqrt 2, their product rule
((b+g)/a)(a/b) = 1 + g/b <= 2 would fail; and 1 + g/b <= 2. So the ratio is at most 1 + sqrt 2 for all values.

## 6. Three sellers: lower part (the argument of [1, Theorem 4.1], repeated for values (a,1,1), a >= 1)
Claim: no mechanism has a ratio below min{ 1 + 2/a, 1 + a }, and none below 2. Suppose a mechanism has ratio R < min{1 + 2/a, 1 + a}. Then (i) if all three sellers fit, at least
two are bought; (ii) if {1,2} or {1,3} fits, the winner set is not {2} and not {3}, and not empty. Write t_1(c_2, c_3) and so on for the thresholds.
Step 1. Let c_3 > 1/2 and let (l, u) be an interval inside (0, 1 - c_3). Then some c_2 in (l, u) has t_1(c_2, c_3) < 1 - c_2. Otherwise take c_1 = 1 - c_3 - u. For all c_2
in (l, u) all three fit, and seller 1 wins since c_1 < 1 - c_2 <= t_1. Seller 3 cannot win, as t_1 + c_3 >= 1 - c_2 + c_3 > 1. So seller 2 wins and
t_2(c_1, c_3) <= 1 - t_1 <= c_2. But for a larger c_2' in (l, u) seller 2 wins too, so t_2(c_1, c_3) >= c_2' > c_2, a contradiction. The same holds with sellers 2 and 3 exchanged.
Step 2. By Step 1 there is y in (0.2, 0.3) with t_1(y, 0.7) = 1 - y - x, x > 0, and then z in (y, min(0.3, y + x)) with t_1(0.7, z) < 1 - z. Choose c_1 < 1 - z so
close to 1 - z that c_1 > 1 - y - x and c_1 > t_1(0.7, z). At costs (c_1, y, 0.7) seller 1 loses and {1,2} fits, so by (ii) sellers 2 and 3 both win and
t_3(c_1, y) >= 0.7. At costs (c_1, 0.7, z) seller 1 loses and {1,3} fits, so both 2 and 3 win and t_2(c_1, z) >= 0.7. At costs (c_1, y, z) both 2 and 3 win with
thresholds summing to at least 1.4 > 1, a contradiction.
A ratio below 2 is impossible: take c_1 > 1; whenever c_2 + c_3 <= 1 both 2 and 3 must win, so t_2(c_1, c_3) >= 1 - c_3 and t_3(c_1, c_2) >= 1 - c_2, and for c_2 + c_3 < 1 the sum
of the thresholds is above 1. So for values (a,1,1) the formula of Theorem 2 is exact, and a = sqrt 2 gives 1 + sqrt 2.  QED (Theorem 2)
Remark (two sellers, values a >= b). Buying the first affordable one in the order 1, 2 has ratio 1 + b/a; a smaller ratio would force both to win whenever c_1 + c_2 <= 1, which
is impossible by the last argument.

## 7. Four sellers: a lower bound above 1 + sqrt 2 (Theorem 3)
Let t = 1.52137... be the real root of t^3 = t + 2 (t^3 - t is increasing for t > 1, so the root is unique there). Values: v = (t, t^2 - 1, 1, 1) = (1.5213.., 1.3145.., 1, 1).
Claim: no deterministic truthful mechanism with payments at most 1 has a ratio below 1 + t = 2.52137... on these values.

Suppose a mechanism has ratio R < 1 + t. A profile is written (c_1, c_2, c_3, c_4). "F fits" means that the costs in F sum to at most 1. Then
 (A) if {1,2,3} or {1,2,4} fits, at least two sellers win: OPT >= t + t^2 = (1 + t) t, and one seller has value at most t.
 (B) if {2,3,4} fits, seller 1 wins or at least two sellers win: OPT >= t^2 + 1 = (1 + t)(t^2 - 1), because (1 + t)(t^2 - 1) = t^2 - 1 + t^3 - t = t^2 + 1,
     and each of the sellers 2, 3, 4 alone has value at most t^2 - 1.
 (D) if {1,3} or {1,4} fits, then seller 1 wins, or seller 2 wins, or both 3 and 4 win: OPT >= 1 + t, and {3}, {4}, the empty set have value at most 1.
 (T) if seller i wins at some profile with cost c, then i also wins when only its own cost is lowered, and the threshold of i there is at least c. The thresholds of the
     winners of one profile sum to at most 1, and a winner's cost is at most its threshold (Fact F).

Step 1. Let h be 0.6 or 0.8. Seller 1 wins at (1 - d, 0.92, h, d) for at most one d in {0.01, 0.02, 0.03, 0.04, 0.05}.
 Suppose it wins for d and for e, d < e. At (0, 0.92, h, e) the set {1,2,4} fits, so by (A) two sellers win. Seller 1 is one of them, with threshold at least 1 - e >= 0.95.
 The other one has cost at most 0.05, so it is seller 4. Now look at (0, 0.92, h, d). By (T) seller 1 wins there with threshold at least 1 - d and seller 4 wins there with
 threshold at least e. The sum is above 1, a contradiction. In the same way (sellers 3 and 4 exchanged) seller 1 wins at (1 - d, 0.92, d, h) for at most one d.
 These are four statements (two values of h, two positions) and five values of d. So there is a d, fixed from now on, such that seller 1 loses at all four profiles
 (x, 0.92, h, d), (x, 0.92, d, h), h in {0.6, 0.8}, where x = 1 - d >= 0.95.

Step 2. After exchanging the names 3 and 4 if necessary, seller 2 wins at (x, 0.92, 0.6, d) and at (x, 0.92, 0.8, d).
 In all four profiles {1,3} or {1,4} fits, so by (D) seller 2 wins or both 3 and 4 win. If 3 won at (x, 0.92, h, d) for some h and 4 won at (x, 0.92, d, h') for some h', then at
 (x, 0.92, d, d) both would win with thresholds at least 0.6, a contradiction. So for one of the two positions "3 and 4 win" never happens. The values of 3 and 4 are equal, so
 we may assume that it is the position (x, 0.92, h, d).

Step 3. Let h be 0.6 or 0.8, y >= 0.1 and y + h + 0.1 <= 1. Then exactly the sellers 2 and 3 win at (x, y, h, 0.1).
 {2,3,4} fits, so by (B) seller 1 wins or at least two sellers win.
 Seller 1 loses: otherwise at (0, y, h, 0.1), where {1,2,4} fits, two sellers win by (A), seller 1 with threshold at least 0.95; the other one would have cost at most 0.05,
 but the costs y, h, 0.1 are all at least 0.1.
 Seller 4 loses: otherwise at (x, y, h, d) seller 4 wins with threshold at least 0.1, and by Step 2 seller 2 wins there with threshold at least 0.92; the sum is above 1.

Step 4. By Step 3 with h = 0.8, y = 0.1, seller 3 wins at (x, 0.1, 0.8, 0.1). By Step 3 with h = 0.6, y = 0.3, seller 2 wins at (x, 0.3, 0.6, 0.1).
 At (x, 0.1, 0.6, 0.1) seller 3 therefore wins with threshold at least 0.8 and seller 2 with threshold at least 0.3. The sum is 1.1 > 1, a contradiction.  QED (Theorem 3)

Remarks. (i) The bound holds for every n >= 4: a mechanism for n sellers in which the costs of the extra sellers are fixed at 2 is a mechanism for four sellers. If costs are restricted to [0, 1], give the
extra sellers small values with sum s > 0 instead: the inequalities behind (A), (B) and (D) are strict for R < 1 + t, so they still hold for small s. (ii) The proof uses only profiles with costs in
{0, 0.01, ..., 0.05, 0.1, 0.3, 0.6, 0.8, 0.92, 0.95, ..., 0.99}. (iii) Check by computer, not used in the proof: for the nearby values (9, 8, 6, 6) and (104, 89, 69, 68) a SAT solver finds no monotone
allocation table with costs j/6 and ratio below 5/2 and 173/69 = 2.5072... (sim/bf.py, table uni(4, 6)).

## 8. Four sellers: mechanisms with ratio 1 + t (Theorem 4)
Values a >= b >= c >= d of sellers 1, 2, 3, 4; costs x, y, z, u; t^3 = t + 2 as in Section 7. "Cheap" means cost at most 1/2. Four mechanisms follow. In each one the thresholds
are named, so that monotonicity and the budget can be read off; ties are broken by the index. Whether x > 1 holds depends only on seller 1, who cannot win then. So in the case
x > 1 any mechanism for the sellers 2, 3, 4 may be used without changing a threshold elsewhere.

M1. If x <= 1, buy seller 1 at price 1. If x > 1, use the mechanism of Theorem 2 for the sellers 2, 3, 4 (ratio at most 1 + sqrt 2 < 1 + t).
 Ratio at most 1 + t if b + c + d <= t a.

M2. Let w = min(1, max(x, y)). If x <= 1 or y <= 1, buy the cheaper one of the sellers 1, 2 (threshold w); then buy seller 3 if z <= 1 - w; if z > 1 - w, buy seller 4 if u <= 1 - w.
 If x, y > 1, buy seller 3 if z <= 1, otherwise seller 4 if u <= 1 (ratio at most 2).
 Budget: w does not depend on z, u, and at most one of the sellers 3, 4 is bought, with threshold 1 - w. The sum is at most 1.
 Ratio at most 1 + t if a <= t b and c + d <= t b. Let F be a best set and let i in {1,2} be the seller bought, v_i >= b.
 - Seller 3 is bought: OPT/value <= 1 + (a + d)/(b + c) <= 1 + t, since a <= t b and d <= c.
 - Seller 4 is bought (z > 1 - w): value >= b + d. If F contains 1 and 2, the rest of F costs at most 1 - x - y <= 1 - w, so 3 is not in F and OPT <= a + b + d <= (b + d) + t b.
   Otherwise OPT <= a + c + d <= t b + (b + d).
 - Neither is bought (z, u > 1 - w): if F contains 1 and 2, then F = {1,2} and the ratio is at most 1 + a/b. If F contains exactly one seller j of 1, 2 and also 3 or 4, then
   c_j + (1 - w) < 1, so c_j < w and j is the cheaper one, j = i; the ratio is at most 1 + (c + d)/v_i <= 1 + (c + d)/b. If F is a single seller, OPT/value <= a/b; if F is
   contained in {3,4}, it is at most (c + d)/b.

M3. Case I, at least two of the sellers 1, 2, 3 are cheap: buy the two cheapest ones of the sellers 1, 2, 3.
 Case II, at most one of them is cheap: let m = min(1, second smallest of x, y, z), so m > 1/2. If the smallest of x, y, z is at most 1, buy that seller i, and buy seller 4 iff
 u <= 1 - m. If x, y, z > 1, buy seller 4 iff u <= 1.
 Thresholds: let i be in {1,2,3} and let p <= q be the costs of the other two of 1, 2, 3. If q <= 1/2, then i wins iff it is among the two cheapest, threshold q. If p <= 1/2 < q,
 then i wins iff c_i <= 1/2 (for c_i > 1/2 Case II holds and p is the smallest cost), threshold 1/2. If p > 1/2, then i wins iff c_i is the smallest and at most 1, threshold
 min(1, p) = m. Seller 4 has threshold 1 - m in Case II (or 1 if it is alone) and never wins in Case I. The sums are at most 1/2 + 1/2 and m + (1 - m).
 Ratio at most max{1 + (a + d)/(b + c), 1 + a/c}:
 - Case I: value >= b + c. - Case II with x, y, z > 1: only seller 4 can be affordable, so the best set is {4} (or empty) and the ratio is 1.
 - Case II, i and 4 bought: two of the sellers 1, 2, 3 cost more than 1/2, so a best set F contains at most two of them. If F contains 1 and 2, one of them is cheap, so it is i, value
   >= b + d, OPT <= a + b + d, ratio <= 1 + a/(b + d). Otherwise OPT <= a + c + d and value >= c + d, ratio <= 1 + a/(c + d).
 - Case II, only i bought: u > 1 - m. Two of the sellers 1, 2, 3 together with 4 cost at least m + u > 1 (or a cost above 1 is used), and all three of them cost at least 2m > 1.
   So F has at most two members. If F = {1,2}, one of them is cheap, so i is 1 or 2 and the ratio is at most 1 + a/b. Otherwise OPT <= a + c and value >= c, ratio <= 1 + a/c.

M4. If x > 1, use the mechanism of Theorem 2 for the sellers 2, 3, 4. If x <= 1:
   2 and 3 cheap: buy {2,3}. Neither cheap: buy {1}.
   Exactly one of them cheap, say i: if 4 is not cheap, buy {1}; if 4 is cheap, buy {1,i} when x <= 1/2 and {i,4} when x > 1/2.
 Thresholds for x <= 1: sellers 2 and 3 win only when cheap, and a winner among them loses as soon as its cost is above 1/2: threshold 1/2. Seller 4 wins only when cheap: at most 1/2.
 Seller 1 has threshold 1/2 when it is bought with i, and is bought alone otherwise. Every winner stays a winner at a lower cost. The sums are at most 1.
 Ratio for x <= 1 at most max{2, 1 + (a + d)/(b + c), 1 + a/(c + d), 1 + (b + c)/a}:
 - {2,3}: OPT <= a + b + c + d. - {1,i}: value >= a + c, the rest is at most b + d <= a + c.
 - {i,4}: seller 1 and one of 2, 3 (the one that is not i) are not cheap, so F lacks one of them: either OPT <= a + v_i + d, ratio <= 1 + a/(v_i + d) <= 1 + a/(c + d), or 1 is not in F and
   OPT <= b + c + d <= a + (c + d), the same bound.
 - {1} because neither 2 nor 3 is cheap: F lacks one of them, OPT <= a + b + d, ratio <= 1 + (b + c)/a. - {1} because exactly one of 2, 3 is cheap and 4 is not: F lacks 4 or the
   other one, OPT <= a + b + c, the same bound.

Theorem 4. For all values a >= b >= c >= d one of M1, M2, M3, M4 has ratio at most 1 + t. With Theorem 3 the best ratio for four sellers over all values is exactly 1 + t.
Proof. If b + c + d <= t a, take M1. So let b + c + d > t a.                                                               (6)
 By (6), a + d < (b + c)/t + d (1 + 1/t) <= (b + c)(t + 3)/(2t) <= t (b + c), as d <= (b + c)/2 and t + 3 <= 2 t^2 (4.522 and 4.629).           (7)
 If a <= t c, take M3, by (7). So let a > t c.                                                                             (8)
 If a <= t b and c + d <= t b, take M2. Otherwise take M4; its three conditions are (7), a <= t (c + d) and b + c <= t a:
 - If a > t b, then b + c <= 2b < 2a/t < t a because t^2 > 2; and by (6) c + d > t a - b > a (t - 1/t), so t (c + d) > a (t^2 - 1) > a.
 - If c + d > t b, then b < (c + d)/t <= 2c/t, so b + c < c (t + 2)/t = c t^2 < t a by (8); and by (6) a < (b + c + d)/t < (c + d)(t + 1)/t^2 < t (c + d), as t + 1 < t^3.
 QED (Theorem 4)

## References
[1] On the approximability of budget feasible mechanisms. SODA 2011. arXiv 1007.3801. Lower bound 1 + sqrt 2: Theorem 4.1.
[2] Optimal budget-feasible mechanisms for additive valuations. EC 2019; ACM Transactions on Economics and Computation, 2020. arXiv 1902.04635. Ratio 3, exact against the fractional optimum; open question in Section 6.
