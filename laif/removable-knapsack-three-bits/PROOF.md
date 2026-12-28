# Randomised proportional knapsack with removal: proofs

Model. Items of size in (0,1] arrive one by one; an item is accepted or rejected at once, accepted items may be thrown out later, nothing comes back; the content must always have total
size at most 1. Value = size. The adversary is oblivious. An algorithm has fill ratio f if E[value] >= f OPT after every input; the competitive ratio is c = 1/f.
Two items CONFLICT if their sizes add up to more than 1.

## 1. The conflict class: exact value (PROVED)
Class K: inputs a_1, ..., a_n, b with n >= 1 in which the a_i conflict pairwise; the last item b in [0,1] is arbitrary (b = 0 means that the input ends).
The algorithm knows neither n nor the items. This class contains the inputs of the published lower bound 1.26958 ([3], Theorem 1).

Let phi = (sqrt 5 - 1)/2 = 0.61803..., so 1/phi = 1 + phi, and let v in (phi, 1) be the solution of
    v = 1 - phi + ln( (1-phi)/(1-v) ),      v = 0.73042...
(at v = phi the right side is 1 - phi < phi; the right side minus v has derivative 1/(1-v) - 1 > 0 and tends to infinity: v is unique).

Theorem 1. On class K the optimal randomised competitive ratio is exactly c* = 2 - v = 1.26958..., and it is attained by an online algorithm.

### 1.1 The function K
For a finite pairwise conflicting set S = {a_1 < ... < a_n}, M = a_n < 1, put K(S) = sum_{i<n} (a_{i+1} - a_i)/(1 - a_i) (equal sizes are listed once; K = 0 for n = 1).
Lemma 1. (1-M) K(S) / M <= 1 - v, and the supremum over all such S equals 1 - v.
Proof. Let n >= 2 and u = a_2. Since a_1 + a_2 > 1 we have a_1 > 1 - u and u > 1/2, so the first term, 1 - (1-u)/(1-a_1), is less than 1 - (1-u)/u = 2 - 1/u.
The other terms are at most the integral of 1/(1-x) from u to M, because 1/(1-x) increases. Hence K(S) < k(u,M) := 2 - 1/u + ln((1-u)/(1-M)).
For fixed M the derivative in u is 1/u^2 - 1/(1-u), positive for u < phi and negative for u > phi.
Case M <= phi: K(S) < k(M,M) = 2 - 1/M and (1-M)(2-1/M)/M = -2 + 3/M - 1/M^2 =: r(M), which increases on (1/2, 2/3), so r(M) <= r(phi).
Case M >= phi: K(S) < k(phi,M) = 1 - phi + ln((1-phi)/(1-M)) =: k(M), and q(M) := (1/M - 1) k(M) has q'(M) = (M - k(M))/M^2.
M - k(M) is positive on [phi, v) and negative on (v, 1), so q(M) <= q(v) = (1/v - 1) v = 1 - v. Also r(phi) = q(phi) <= q(v).
The supremum is approached by a_1 slightly above 1 - phi, a_2 = phi and a fine subdivision of [phi, v]. QED

### 1.2 The algorithm
Let f = 1/(2 - v) = 0.78766..., so f (1 - v) = 1 - f. While the items seen conflict pairwise and are smaller than f the algorithm holds exactly one of them. For the set S = {a_1 < ... < a_n} seen
(an item whose size was seen before is ignored), M = a_n and d(S) = f (1 - M), the held item has the distribution
    P(held <= a_i) = F_S(a_i) = d(S)/(1 - a_i) for i < n,   F_S(a_n) = 1.
This is a distribution function because d(S) < 1 - M < 1 - a_{n-1}. If an item of size >= f arrives, it is taken and kept to the end.
If an item b arrives that fits together with an earlier item, it is the last one (class K); a holder of a_i then takes both if a_i + b <= 1 and else keeps the larger one.

Lemma 2 (the distributions can be followed online). Let e be a new size, S' = S + e, both as above, p and p' the probabilities of the sizes. Then p'(a) <= p(a) for every a in S.
So it suffices that a holder of a changes to e with probability 1 - p'(a)/p(a).
Proof. Write d = d(S), d' = d(S') <= d. Let a be in S, r its predecessor in S and r' >= r its predecessor in S' (put 1/(1-r) := 0 if there is none).
If a is not the maximum of S, then p'(a) = d'(1/(1-a) - 1/(1-r')) <= d (1/(1-a) - 1/(1-r)) = p(a).
If a = M is also the maximum of S', then d' = d and p'(M) = 1 - d/(1-r') <= 1 - d/(1-r) = p(M).
If a = M and e > M, then r' = r, d' = f(1-e), and p'(M) <= p(M) means d'/(1-M) + (d - d')/(1-r) <= 1. As 1/(1-r) <= 1/(1-M), the left side is at most d/(1-M) = f < 1. QED

Lemma 3. The expected size of the held item is E(S) = M - d(S) K(S) >= f M.
Proof. Summation by parts gives E(S) = M - sum_{i<n} (a_{i+1} - a_i) F_S(a_i) = M - f(1-M)K(S), and Lemma 1 gives f(1-M)K(S) <= f(1-v)M = (1-f)M. QED

Upper bound of Theorem 1. If an item of size >= f arrives, the final value is at least f >= f OPT. Otherwise, as long as all items conflict, OPT = M and Lemma 3 applies.
Let b be a last item that fits together with a_1, and A = a_j the largest item with A + b <= 1. Then OPT = max(M, A + b). Holders of a_i <= A gain b, nobody loses, so the
expected value is at least E(S) + b F_S(A). If j = n this is at least fM + b >= f(M + b). If j < n, write b = t(1 - A) with 0 <= t <= 1; the value is at least f [M + t(1-M)] >= f M, and
    M + t(1-M) - (A + t(1-A)) = (1-t)(M-A) >= 0,  so the value is also at least f(A + b). QED

### 1.3 The lower bound (short proof of the published bound)
Take S as in Lemma 1 with M = v and (1-M)K(S)/M > 1 - v - eps; then K(S) < k(v) = v < 1. The prefix is S in any order; the input then ends, or one item b_i = 1 - a_i with i < n follows.
Let an algorithm have fill ratio f. After the prefix it holds at most one item. Let F(a_i) be the probability that it holds an item of size at most a_i or nothing, and
E = M - sum_{i<n} (a_{i+1} - a_i) F(a_i); this is an upper bound of its expected value, so E >= f M.
With b_i the optimum is 1. A holder of a_j <= a_i ends with at most a_j + b_i; a holder of a_j > a_i cannot combine, and b_i < a_j (for i = 1 because a_1 + a_j > 1, for i > 1 because
a_i > 1/2), so it ends with at most a_j. Hence f <= E + (1 - a_i) F(a_i). Inserting F(a_i) >= (f - E)/(1 - a_i) into the formula of E gives E <= M - (f - E) K(S), that is
E (1 - K) <= M - f K, and with E >= f M: f (M + (1-M)K) <= M, so 1/f >= 1 + (1-M)K/M > 2 - v - eps. QED

Remark. The published constant is written there as (1-u)/u + (2u-1)/(uv) + ((1-v)/v) ln((1-u)/(1-v)) with (1-u)/(1-v) = e^{1/u+v-2}, u = phi; inserting the second equation gives 2 - v.

## 2. One more round does not help the adversary (PROVED)
Class K2: a pairwise conflicting prefix of any length, followed by at most TWO further arbitrary items.
Theorem 2. The optimal randomised competitive ratio on K2 is also exactly 2 - v = 1.26958...

Proof. The lower bound is Theorem 1. Upper bound: run the algorithm of 1.2 until the first item b arrives that fits together with an earlier item, and from b on be greedy: every member (outcome of
the random choice) keeps a subset of largest total of its content and the new item. Values of members never decrease from then on. If some item has size >= f, every member has value >= f from
its arrival on, and we are done; so let all items be smaller than f. Up to and including b, Theorem 1 gives the claim (keeping a_i when a_i + b > 1 is the greedy choice, since then
b <= 1 - a_1 < a_i). If the second further item arrives while no item has fitted, it is again covered by Theorem 1. So let b fit, S the conflicting set before b, E = E(S), F = F_S, F_i = F(a_i),
p_i the probability of a_i, and A = a_j the largest item with a_j + b <= 1. After b the members with i <= j hold {a_i, b}, those with i > j hold {a_i}.
From 1.2 we use, for every i and every 0 <= t <= 1 - a_i,
    (1)  E + t F_i >= f (a_i + t).
(For i < n this was shown there; for i = n, E + t >= fM + t.)
Let e be the last item, z the optimum before e and z' after e. The expected value W after e is at least the one before e, hence at least f z. Let z' > z, z' = e + |R| with R a subset of S + b.
R holds at most one a_i, because these conflict.
- R empty: every member can take e alone, W >= e = z'.
- R = {a_i, b}, so i <= j: members k <= i end with at least a_k + b + e, the others with at least what they had. W >= E + b F_j + e F_i >= E + (b+e) F_i >= f (a_i + b + e) by (1).
- R = {a_i}: members k <= i can hold {a_k, e}, all others have at least a_k. W >= E + e F_i >= f (a_i + e) by (1).
- R = {b}: members k <= j can hold {b, e} and end with at least z'. If j = n, W >= z'. If j < n, members k > j have at least a_k, and
  sum_{k>j} p_k a_k = E - sum_{k<=j} p_k a_k >= f - (1 - a_j) F_j - a_j F_j = f - F_j by (1) with i = j, t = 1 - a_j. So W >= f - F_j (1 - z').
  As F_j = f(1-M)/(1-a_j) <= f, this is at least f - f(1 - z') = f z'. QED

So an adversary that beats 1.26958 with a conflicting prefix must send at least three further items.
Remark (NUMERICAL). With three further items this rule with its greedy continuation does fail: a random search found an input on which it keeps only 0.6805 OPT.

## 3. Three fair bits: ratio (sqrt(209) - 9)/4 = 1.364208... on ALL inputs (PROVED)

**Theorem 3 (PROVED).** There is an online algorithm for the proportional knapsack with removal that uses three fair random bits and has expected final fill at least
r OPT on every input, where r = (9 + sqrt(209))/32 = 0.733026... Its competitive ratio is at most 1/r = (sqrt(209) - 9)/4 = 1.364208...

For comparison: with two fair bits the best ratio is exactly 1.37965... [4]. The algorithm builds on the four-policy algorithm of [4]: the common stop, the rules for pairs of light
items, the protected pair and the treatment of tiny items come from there. New is that eight policies give both answers to the one decision that is tight for four, and that
the copies are divided differently. According to [4], the common stop and the filling in decreasing order go back to [2]. The proof is self-contained.

### 3.1 Set-up
Draw the bits at the start. This gives eight deterministic policies ("bags"); each may simulate the others. We show that the SUM of the eight loads is at least 2Q OPT after every arrival, where

  r = (9 + sqrt(209))/32, a = 1 - r, Q = 4r, 2Q = 8r, t = 1/(2r), th = (4r-1)r - 1.

r is the positive root of 16r^2 = 9r + 2. Hence 1/r = 8r - 9/2, t = 4r - 9/4, th = (5r-2)/4 and 8r^2 = 9r/2 + 1. The polynomial 16r^2 - 9r - 2 is negative at 0.73302 and positive at 0.73303, so

  0.73302 < r < 0.73303,  0.26697 < a < 0.26698,  2.93208 < Q < 2.93212,  5.86416 < 2Q < 5.86424,  0.68208 < t < 0.68212,  0.41627 < th < 0.41629.   (0)

All numerical inequalities below follow from (0) and these identities; every rounded number is rounded to the safe side.
Used below: Qt = 2; 3 + 2t + 3/2 = 2Q; (Q-1)k - 1 < (Q-1)r - 1 = th for all k < r; 2 + 4a > 3.067 > 3 > Q. An item is *tiny* if its size is at most a, *light* if it lies in (a, 1/2], *heavy* if it lies in (1/2, r).
Light and heavy items form the *core*. Since 4a > 1 and 1/2 + 2a > 1, a feasible core set is one heavy, one heavy and one light, or at most three lights.
Two lights always fit together. "x fits y" means x + y <= 1, "x misses y" means x + y > 1.

**Common stop.** (i) If an item of size at least r arrives, all bags take it alone and nothing changes any more; the sum is at least 8r = 2Q.
(ii) When a core item e arrives, every bag has an *offer*: a feasible subset of its old core plus e of largest total. If the offers add up to at least 2Q, all bags take them and nothing changes any more.
(iii) After every arrival each bag fills up with the tiny items it still has, in decreasing order, skipping those that do not fit. If the sum of the loads is then at least 2Q, nothing changes any more.
After a stop the sum is at least 2Q >= 2Q OPT for ever, so only prefixes without a stop matter. To show that a stop occurs it is enough to name feasible subsets with sum at least 2Q.

**Notation.** The bags are A, B, C, D (group I) and A', B', C', D' (group II). h and k are the smallest and the largest heavy item so far, V is the optimum of the core items so far,
S is the sum of the core loads of the eight bags. Sections 3.2 to 3.7 show, for every prefix without a stop,

  S >= 2Q V.   (1)

Section 3.8 adds the tiny items. Until then only core items are considered.

### 3.2 Only light items (state L)
A, C hold the two smallest lights, B, D the two largest (the only light, if there is one); group II does the same. No three lights fit. Let l1 <= l2 be the two smallest and W the largest pair.
Both groups are equal in this state, so it is enough to compare the sum of one group with Q.
(1): with one light all bags hold it. Otherwise a group has 2(l1+l2) + 2W > 4a + 2W >= QW, because (Q-2)W < 0.933 < 1.067 < 4a.
- *A light z that completes a feasible triple.* Then l1 + l2 + z <= 1, so A and C offer more than 3a each. If W + z <= 1, B and D do so too and the group offers more than 12a > 3.203 > Q.
  Otherwise B and D keep W > 1 - z, and the group offers more than 2(2a+z) + 2(1-z) = 2 + 4a > 3.067 > Q. Stop. With exactly two lights before, all bags take the triple.
- *A heavy v that fits a light.* It fits l1. A and C offer l1 + v. If v fits a light of B, all four offers exceed 1/2 + a, in total more than 2 + 4a > 3.067 > Q.
  Otherwise both lights of B exceed 1 - v, and the group offers more than 2(l1+v) + 4(1-v) = 4 + 2 l1 - 2v > 4 + 2a - 2r = 2 + 4a > 3.067 > Q. Stop.
- *Any other light* is inserted; both rules need only old contents and the new item. *A heavy v that misses all lights*: with one light go to state O; with two or more, A, B, A', B' take v: state P with all heavies equal to v.

### 3.3 Only heavy items (state H)
Each group holds (h, g, h, h) with g = h if k < t and g = k if k >= t. When k reaches t, or grows later, B and B' take the new item; a new smallest heavy goes to the bags of h.
(1): V = k. If k < t, S = 8h > 4 = 2Qt > 2Qk. If k >= t, S = 6h + 2k > 3 + 2k > 2Qk, because (2Q-2)k < (8r-2)r = 5r/2 + 1 < 2.833 < 3.
*First light x.* If x fits h: for k < t the offers are 8(h+x) > 8(1/2+a) > 6.135; for k >= t they are at least 6(h+x) + 2k > 3 + 6a + 2t > 5.965. Stop. If x misses h, it misses all heavies: state O.

### 3.4 One light item x that misses all heavies (state O)
- *doubled*, if k < t or x >= th: both groups hold (h, g, x, x), with g = h for k < t and g = k for k >= t;
- *single*, if k >= t and x < th: three bags hold h, two hold k, three hold x. Layout alpha: (h, k, x, h) and (h, k, x, x). Layout beta: (h, k, x, k) and (h, h, x, x).

From state H with k >= t, and from state L with a heavy of size at least t, enter doubled or single alpha; for k < t enter doubled. When a new heavy that misses x lifts k to t or more,
B and B' take it if x >= th, and B and D take it if x < th (layout beta). Later a new smallest heavy goes to the bags of h, a new largest to the bags of k. All this uses only old contents and the new item.

(1): V = k. If k < t, S = 4h + 4x > 4 = 2Qt > 2Qk. If k >= t and x >= th, S = 2h + 2k + 4x > 2(1 + k + x) >= 2Qk. If k >= t and x < th,

  S = 3h + 2k + 3x > 3 + 2k > 2Qk.   (2)

- *A heavy v that fits x.* Doubled: the offers are at least S + 4v > 4 + 4v > 6. Single: at least S + 3v > 3 + 2k + 3/2 >= 3 + 2t + 3/2 = 2Q (this case fixes r). Stop.
- *A light z that fits h.* If z fits all heavies in the bags, every bag can add z, S + 8z > 4 + 8a > 6.135. Otherwise k >= t, z > 1 - k, and all bags except the two of k add z: S + 6z.
  Doubled: more than 2Qk + 6(1-k) = 6 - (6-2Q)k > 6 - 0.136k > 5.90. Single: more than 3 + 2k + 6(1-k) = 9 - 4k > 9 - 4r > 6.067. Stop.
- *A light z that misses h* misses all heavies. Doubled: C, D, C', D' take x + z; state P with the lights x, z. Single: write w = z; C, C', D' take x + w and D replaces its heavy by w: state B.

### 3.5 State B: two lights x and w
Group I holds (h, g, x+w, w), group II holds (h, g', x+w, x+w). Here x < th, g >= t is the largest heavy at the entry, g' = g (from alpha) or g' = the smallest heavy at the entry (from beta).
g and g' stay fixed, h stays the smallest heavy, so h <= g' <= g < r. All heavies miss both lights. No order between x and w is assumed. From h + x > 1, h + w > 1, g' + x > 1:

  S = 2h + g + g' + 3x + 4w > 3 + g + x + 3w.   (3)

(1): V <= max(r, x+w). By (3) S > 3 + t + 4a > 4.74 > 4.30 > 9r/2 + 1 = 2Qr, and S - 2Q(x+w) > 3 + t - (2Q-1)x - (2Q-3)w > 3.68208 - 4.86424 * 0.41629 - 2.86424 * 0.5 > 0.22.
- *A heavy v that fits w.* C, D, C', D' offer w + v: 2h + g + g' + 4w + 4v > 4 + 4v > 6. Stop.
- *A heavy v that misses w and fits x.* If there is no stop, go to state T.
- *A heavy that misses both* only updates h in A and A'.
- *A light z with x + w + z <= 1.* C, C', D' offer the triple, D offers w + z: (2h + g + g' + 4w) + 3x + 4z > 4 + 7a > 5.868 > 2Q. Stop.
- *A light z that fits h, x + w + z > 1.* Group I offers more than 3: if z fits g, A, B, C, D offer h + z, g + z, x + z, w + z, in total (h+x) + (g+w) + 4z > 2 + 4a; otherwise A offers h + z, B and C keep g and x + w, D offers w + z: (h+z) + g + (x+w) + (w+z) = (h+w) + (g+z) + (x+w+z) > 3.
  Group II offers more than 3: if z fits g', the offers are h + z, g' + z, x + z, w + z, again more than 2 + 4a; otherwise A' offers h + z and the others keep their content: (h+z) + g' + 2(x+w) = (h+x) + (g'+w) + (x+w+z) > 3. Stop.
- *A light z that misses h, x + w + z > 1.* C takes the two smallest of x, w, z and D takes w + z; C' takes the two smallest and D' the two largest: state P, where x is called *omitted* in group I.

### 3.6 State P: at least two lights
Each group holds (h, its own g, two smallest lights, two largest lights), where in group I the two largest are taken among all lights except the omitted item x, if there is one; then x < th and there are at least two other lights.
All heavies miss all lights, no three lights fit, h is the smallest heavy and g a fixed earlier heavy (it may differ between the groups). Let m <= m2 be the two smallest lights and W the load of D.

(1): since h + m > 1 and g + m2 > 1, a group has more than 2 + W. This exceeds 2 + 2a > 2.533 > 2.150 > 9r/4 + 1/2 = Qr, and it is at least QW because W <= 1 and Q - 1 < 2. In group II, W is the best pair.
In group I a pair without x is at most W; for a pair x + u we have W > a + u, and 2 + a + u - Q(x+u) > 2 + a + 1/2 - Q(th + 1/2) > 0.08 (the left side decreases in u <= 1/2). So each group has at least QV.

In the following cases each group alone offers more than 3 > Q; the argument uses only that D holds two lights, each at least m.
- *A heavy v that fits a light.* It fits m, so v < h <= g. C offers m + v. If v fits a light of D, the group offers at least h + g + 2m + 2v > 3. Otherwise both lights of D exceed 1 - v, and the group offers
  h + g + (m+v) + 2(1-v) > 1 + g + 2 - v > 3.
- *A light z that completes a feasible triple.* Then m + m2 + z <= 1 is the offer of C. If W + z <= 1, the group offers at least h + g + 4m + 2z > 2 + 4a > 3. Otherwise it offers more than h + g + (2m+z) + (1-z) > 3.
- *A light z that completes no triple and fits h.* If z fits g, A and B offer h + z and g + z, C and D at least m + z each: at least h + g + 2m + 4z > 2 + 4a > 3. If z misses g there are two choices.
  Using z in A, C, D (h + z, and at least m + z in C and in D; B keeps g): at least h + g + 2m + 3z > 2 + 3z, which is at least 3 for z >= 1/3. Using z only in A: the pairs in C and D exceed 1 - z (no triple) and 2 - 2h (all lights exceed 1 - h), so the sum exceeds
  h + (z+g) + 2[ (3/4)(1-z) + (1/4)(2-2h) ] > h + 1 + 3/2 - (3/2)z + 1 - h = 7/2 - (3/2)z, which is more than 3 for z < 1/3.
- *Any other light* misses all heavies and is inserted. *Any other heavy* only updates h. The state stays P.

### 3.7 State T: a protected pair
Entered from state B with a heavy that fits x and misses w. From now on h, g, g' are fixed. C, C', D' hold x + y, where y is the largest heavy so far that fits x; D holds w. All heavies miss w, and the heavies in A, B, A', B' miss x. Put

  H0 = 2h + g + g' + 3x > 3 + g >= 3 + t > 3.68208,   S = H0 + 3y + w > H0 + 2y + 1,

the latter because w + y > 1. When a heavy u that fits x and misses w arrives (the first one or a later one), C, C', D' can offer x + u and D can offer u. As there was no stop, H0 + 4u < 2Q, hence

  H0 + 4y < 2Q.   (4)

(1): V = x + y, because x + y > a + 1/2 > 0.766 > r, w <= 1/2 < y, and x, w are the only lights. By (4)
S - 2Q(x+y) > H0 + 1 - 2Qx - (2Q-2)y > H0 + 1 - 2Qx - (Q-1)(2Q - H0)/2 = ((Q+1)/2) H0 + 1 - 2Qx - Q(Q-1) > 1.96604 * 3.68208 + 1 - 5.86424 * 0.41629 - 2.93212 * 1.93212 > 0.13.
- *A light z.* D offers w + z: in total S + z > 3 + t + 1 + 1 + a > 5.949 > 2Q. Stop.
- *A heavy u that fits w.* D offers w + u: in total S + u > 3 + t + 1 + 1 + 1/2 > 6. Stop.
- *A heavy u that misses w and fits x.* Without a stop y becomes max(y, u), and (4) holds again. *A heavy that misses x and w* is ignored.

This proves (1) for all prefixes without tiny items: every arrival either stops, or leads to one of the states L, H, O, B, P, T with the stated properties.
Before the first core item (the empty state) V = 0 and all bags are equal, so (1) holds; with tiny items a first skip is then case (e) of 3.8.

### 3.8 Tiny items
Let T be the total size of all tiny items so far. As long as every bag can hold all of them, it does, and without a stop the sum is S + 8T >= 2Q (V + T) >= 2Q OPT, since 2Q < 8 and OPT <= V + T.
Suppose now that for the first time some bag cannot hold all tiny items; it *skips*. A bag with core load b skips exactly if b + T > 1, so bags with a larger core load skip too. We show that the sum after filling is at least 2Q = 8r, so this is a stop.

**Facts.** (a) A skipping bag ends with load more than r, because its first skipped item has size p <= a. If its core load is b <= r, it ends with more than (1+b)/2, that is, it gains more than (1-b)/2: the free space 1 - b >= a admits the
largest tiny item, so before the first skip it kept tiny load K >= p, and K + p > 1 - b. (b) A skipping bag and a non-skipping bag with core load b' together end with more than (1-p) + (b'+T) >= 1 + b'.
(c) If at most two bags skip, the sum is at least 2Q (note 2Q < 6): let b be the smallest core load of a skipping bag. By (1) S >= 2QV >= 2Qb, and T > 1 - b, so the sum is more than 2Qb + 6(1-b) >= 2Q.
(d) If at least as many bags skip as do not, and all non-skipping core loads are at least 2r - 1 (which is below 0.4661), pair them by (b) and use (a) for the rest: the sum is more than 8r.
(e) If all bags skip, the sum is more than 8r by (a). (f) If a heavy with core load b skips, then T > 1 - b > a.

- **L.** One light: (e). Otherwise all core loads exceed 2a > 0.533, and the bags with the smallest pair and with the largest pair are four each, so four or eight skip: (d), (e).
- **H.** Two bags (those of k) or all bags skip: (c), (e).
- **O.** If x skips, all skip. Let x not skip. *k < t:* the four bags of h skip, T > 1 - h, S > 4 > 2Qh, and the sum is more than 2Qh + 4(1-h)/2 + 4(1-h) = 6 - (6-2Q)h > 5.90.
  *k >= t:* the bags of k skip, T > 1 - k. Every heavy bag gains more than (1-k)/2, by (a) or because it gains T, and every bag of x gains more than 1 - k.
  Doubled: more than 2Qk + 4(1-k)/2 + 4(1-k) = 6 - (6-2Q)k > 5.90. Single: by (2) more than 3 + 2k + (5/2 + 3)(1-k) = 17/2 - (7/2)k > 17/2 - (7/2)r > 5.93.
- **P.** All core loads exceed 1/2. At most two skip: (c). At least four: (d). Exactly three: if a heavy skips, T > a by (f), three pairs by (b) give more than 9/2 and the two other bags more than 1/2 + a each, in total more than 6.03.
  If no heavy skips, three of the four pairs of lights skip. The two bags with the two smallest lights are equal and have the smallest loads among the four, so then all four would skip, a contradiction.
- **B.** Put s = x + w. Core loads: h, h, g', g with h <= g' <= g, three times s, and w, which is smaller than all others. If w skips, all skip. Otherwise:
  - *Only bags of s skip:* T > 1 - s, the sum is at least S + 5T > 5 + 2h + g + g' - 2x - w > 5 + 3(1-x) + t - 2x - w = 8 + t - 5x - w > 6.10.
  - *A heavy skips.* Let q be the number of skipping heavies; q is 1, 2 or 4, since the two smallest are equal. T > 1 - g. A skipping heavy gains more than (1-g)/2, the other heavies and w gain more than 1 - g.
    q <= 2: by (3) the sum is more than 3 + g + x + 3w + 4(1-g) = 7 - 3g + x + 3w > 7 - 3r + 4a = 4 + 7a > 5.868.
    q = 4 and s does not skip: these three bags gain T too, the sum is more than 3 + g + x + 3w + 6(1-g) > 9 - 5r + 4a > 6.40.
    q = 4 and s skips: T > 1 - h > a. The heavies end with more than 3 * 3/4 + (1+t)/2 > 3.091, and w with more than w + 1 - h > 2a > 0.533. If s <= r, the bags of s end with more than (1+2a)/2 > 0.766 each: in total more than 5.92.
    If s > r, count the two bags of h with (1+h)/2 each: 1 + h + (1+g')/2 + (1+g)/2 + 3s + w + 1 - h > 2 + 3/4 + (1+t)/2 + 3r + a > 6.05.
- **T.** Three core loads x + y > 0.766 > r > g >= g' >= h, and w, the smallest. If w skips, all skip. Otherwise:
  - *Only bags of x + y skip:* T > 1 - x - y, the sum is at least S + 5T > 5 + 2h + g + g' - 2x - 2y + w > 6 + 3(1-x) + t - 2x - 3y = 9 + t - 5x - 3y. By (4) y < (2Q - 3 - t)/4 < 0.5456, so the sum is more than 5.96.
  - *q = 1, 2 or 4 heavies skip:* S > (3+g) + 2y + 1 > 5 + g, and the heavies and w gain more than (5 - q/2)(1-g) >= 3(1-g). The sum is more than 8 - 2g > 6.5.

All these values exceed 5.86424 > 2Q. So the first skip is a stop, and the sum of the eight loads is at least 2Q OPT after every arrival. The expected load is one eighth of the sum, at least (Q/4) OPT = r OPT. QED

### 3.9 Consequences
**Corollary 1 (PROVED, conditional on the lower bound of [4]).** A third fair bit strictly helps: the best ratio with two fair bits is 1.37965..., with three it is at most 1.364208... The lower bound for two bits is taken
from [4], an unrefereed preprint; only the weaker statement that two fair bits do not reach the fill r is needed. Theorem 3 itself does not depend on it.
**Corollary 2 (PROVED, the lower bound is that of [3]).** Without a limit on the random bits the best ratio lies between 1.26958... and 1.364208...
**Limit of this rule.** Two cases bind: a heavy that fits x in the single state (3 + 1/r + 3/2 >= 8r, that is r <= (9 + sqrt(209))/32, attained here), and a triple in state B (4 + 7a >= 8r, that is r <= 11/15).
The case q <= 2 of state B in 3.8 gives the same condition r <= 11/15, but there only the estimate is weak, not the rule. If s does not skip, its three bags gain more than 1 - g too, and the sum is more than 10 - 6r + 4a > 6.6.
If s skips, then T <= 1 - h (h does not skip) and s + T > 1 give x + w > h > 1 - x, so 2x + w > 1, x + 3w > 1/2 + (5/2)a, and the sum is more than 7 - 3r + 1/2 + (5/2)a > 5.96.

## References
[1] Removable online knapsack problems. ICALP 2002, 293-305.
[2] Randomized algorithms for online knapsack problems. Theoretical Computer Science 562, 395-405, 2015. doi 10.1016/j.tcs.2014.10.017.
[3] Improved results for knapsack with removal. MFCS 2026, LIPIcs 386, article 51. doi 10.4230/LIPIcs.MFCS.2026.51.
[4] The exact value of two fair bits for removable online knapsack. Preprint, 25 December 2026. doi 10.5281/zenodo.25629209.
