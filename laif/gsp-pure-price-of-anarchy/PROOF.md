# Generalised second price auction: the price of anarchy of pure equilibria is the same for every n >= 3

Marks: PROVED = complete proof in this file. The proof is computer-assisted: Lemma 6 (eight inequalities in two to five real variables) is checked by sim/verify.cpp in exact integer interval arithmetic,
and again by the separately written program sim/verify_independent.py.

## 0. Model and result
Click rates a_1 >= ... >= a_n >= 0, values v_1 >= ... >= v_n >= 0, bids b_i with 0 <= b_i <= v_i (no overbidding). Slots go to the bidders in the order of their bids; the bidder in slot k pays per click
the bid of the bidder in slot k+1 (0 in slot n). A bidder who moves down from k to l pays per click what the bidder in l pays now; a bidder who moves up from l to k pays the bid of the bidder who sits in k.
Pure equilibrium: no such move helps. OPT = sum a_k v_k, SW = sum a_k v_{pi(k)}, pi(k) = the bidder in slot k. PoA_n = sup OPT/SW over all equilibria with SW > 0. (Unequal numbers of slots and bidders: add zeros.)

*Remark 1 (quality factors).* With quality factors g_i > 0 (ranking by g_i b_i, clicks a_k g_i, payment per click (next effective bid)/g_i) the utility of i in slot k is a_k (g_i v_i - next effective bid). So this is the same model with values g_i v_i.
*Remark 2 (ties).* If bids are equal, some of the moves above may depend on tie-breaking. The inequalities (U), (D) of Section 2 still hold, for every rule. Down from k to l when b_(l) = b_(l+1) = b (bids by slot): slot l-1 has the same price b and a rate at least a_l, and
the mover has value >= b, so the inequality for l follows from the one for l-1 (or is trivial if l-1 = k); after finitely many steps the target can be reached by a bid strictly between two bids. Up to k when b_(k-1) = b_(k) = b: a bid slightly above b
gives the top slot of the tie group at price b; its rate is at least a_k. This gives the inequality for k if the mover's value is at least b; otherwise the right side of (U) is <= 0, and utilities are >= 0 by b_i <= v_i.

**Theorem. PROVED.** For every n >= 3, PoA_n = r, where r = 1.25913341588..., and rho = r - 1 is the only root in [0, 1] of z^4 + z^3 - 22 z^2 - 87 z + 24.
Known before: n = 3 (arXiv 1011.3268, Lemma 6, value 1.25913; arXiv 1201.6429, Theorem 4.2 and Appendix B.1, value between 1.259133 and 1.259134) and n = 4 (arXiv 1305.5404, Theorem 1), and for every n >= 5 only r <= PoA_n <= (61 + 7 sqrt 217)/128 = 1.28216... (1201.6429, Theorem 4.1 and Appendix B.2).

**Corollary (the conjecture of arXiv 1011.3268, Section 4, also quoted in arXiv 1305.5404). PROVED.** It has two parts: the value for n = 3 is the right one for every n >= 3 (this is the Theorem), and among all orders of n bidders, (2, 3, ..., n, 1) has the largest price of anarchy. The second part is true for every n >= 3:
no order exceeds r by the Theorem, and (2, 3, ..., n, 1) reaches r by Lemma 1(d). It is not the only worst order: for n > 3, (2, 3, 1, 4, ..., n) reaches r too (Lemma 1(b)). That (2, 3, ..., n, 1) has exactly the value r is also Lemma 7 of 1011.3268 and Theorem 2 of 1305.5404.

Throughout rho = r - 1 = 0.25913341588... > 1/4.

## 1. The constant
**Lemma 1. PROVED.** (a) Let r be the maximum of (1 + s al (1-al) + al x) / (1 + s al x), s = 1/(1-x), over 0 <= al <= 1, 0 <= x < 1. Then rho = r - 1 is the root named above. (b) PoA_n >= r for n >= 3.
(c) If al, be in [0,1], al + be >= 1, 0 <= x < 1, s = 1/(1-x), al s <= 1 and w >= x, then F(al,be,x,w) := 1 + al s be + al w - r (al + be + al s w) <= 0.
Proof. (a) With numerator and denominator times 1-x, "ratio <= r" reads H(al,x) := al (1 - rho x - x^2) - al^2 - rho (1-x) <= 0. The ratio is at most 5/4 for x = 0, at most 1 for al = 0 or al = 1, and its upper limit for
x -> 1 is at most 1. The example in (b) has ratio above 5/4, so the maximum exists and is taken at an interior point. There H = 0 is the maximum of H, so for this x the maximum over al,
(1 - rho x - x^2)^2/4 - rho (1-x), is zero and zero is also its maximum in x near this point (al = (1 - rho x - x^2)/2 stays in (0,1)). So the polynomial (1 - rho x - x^2)^2 - 4 rho (1-x) has a double root in x, and its discriminant
256 rho^3 (rho^4 + rho^3 - 22 rho^2 - 87 rho + 24) is zero. Also ratio - 1 <= al(1+x) - s al^2 <= (1+x)^2 (1-x)/4 < 0.3, so rho is in [0,1]. On [0,1] the quartic has derivative 4z^3 + 3z^2 - 44z - 87 < 0, so its root there is unique; its signs at 0.2591334158 and 0.2591334159 differ (sim/constant.py).
(b) Three slots, order (2,3,1), rates 1, al/(1-x), al, values 1, 1-al, x, bids 1-al (bidder 2), x (bidder 3), 0 (bidder 1), at the maximum point (al, x) = (0.47047..., 0.14583...). SW = (1-al) + s al x + al, so OPT/SW = r.
Moves up: bidder 1 to slot 1: al >= 1 - (1-al), equality; to slot 2: al >= s al (1-x), equality; bidder 3 to slot 1: s al x >= 0 >= x - (1-al). Moves down: bidder 2 has 1-al-x = 0.3837 >= s al (1-al) = 0.2917 >= al (1-al);
bidder 3 has s al x >= al x. So this is an equilibrium. For n > 3 add slots with rate 0 and bidders with value 0 and bid 0: a move to a new slot gives 0, and a bidder of value 0 never gains.
(sim/constant.py checks a rational instance with ratio 1.25913341588 from the definition.)
(d) The order (2, 3, ..., n, 1) reaches r for every n >= 3: rates 1, al/(1-x), al, ..., al, values 1, 1-al, x, 0, ..., 0, bids 1-al and x for the bidders 2 and 3, all other bids 0, bidder 1 last among the equal bids 0 (ties may be broken in any way).
OPT and SW are as in (b). All slots from 3 on have rate al and price 0, so the moves of bidders 1, 2, 3 are those of (b); a bidder of value 0 never gains. (Also checked exactly in sim/constant.py for n <= 8.)
(c) F falls in be (coefficient al s - r < 0) and in w (coefficient al (1 - r s) < 0). So F(al,be,x,w) <= F(al,1-al,x,x) <= 0 by (a). QED

## 2. Price systems and removals
For an equilibrium let p_k be the price per click in slot k and P_k the bid of the bidder in slot k; w_k = v_{pi(k)}. Then for all k, and all k < l:
- (B) w_k >= P_k >= p_k >= 0, and p_k >= P_{k+1};
- (U) a_l (w_l - p_l) >= a_k (w_l - P_k);   (D) a_k (w_k - p_k) >= a_l (w_k - p_l).
Any data (a, v, pi, p, P) with (B), (U), (D) is called a *price system*. We show OPT <= r SW for all price systems; with Lemma 1(b) this is the Theorem.

**Lemma 2. PROVED.** If some slots are removed together with their bidders, a price system remains. Proof. The conditions on pairs that remain are a part of the old ones, and p_k >= P_{k+1} >= p_{k+1} >= ... >= P_l gives p_k >= P_l for new neighbours k < l. QED

Suppose the claim is false, and take a counterexample with the smallest n. Scale a_1 = v_1 = 1 (if a_1 v_1 = 0 then OPT = 0). For a set S of slots let OPT_S be the optimum after the removal of S and its bidders, SW(S) = sum_{k in S} a_k w_k.
By minimality OPT_S <= r (SW - SW(S)), so

(*)   OPT - OPT_S > r SW(S)   for every nonempty S.   ("S fails")

So a contradiction is reached as soon as one S with OPT - OPT_S <= r SW(S) is found. For one slot k with bidder m (compare the two sorted sums term by term, then sum by parts):
- (R0) m = k: OPT - OPT_S = a_k v_k. So (*) is false: **pi has no fixed point.**
- (R1) m < k: OPT - OPT_S = a_m v_m - sum_{q=m+1}^{k} v_q (a_{q-1} - a_q).
- (R2) m > k: OPT - OPT_S = a_k v_k - sum_{q=k+1}^{m} a_q (v_{q-1} - v_q).

**Notation for the rest.** i = pi(1), be = v_i = w_1; j = the slot of bidder 1, al = a_j. By (R0) i, j >= 2. sg_q = a_q/al.

**Lemma 3 (first consequences). PROVED.**
(a) al < 1/r and be < 1/r. (b) al (1 - p_j) >= 1 - be. So with e := (al + be - 1)/al we have 0 <= p_j <= e <= be, al + be >= 1 and al, be > 1 - 1/r > 1/5. (c) i != j.
Proof. (a) {j} fails: al r < OPT - OPT_S <= a_1 v_1 = 1 by (R1). {1} fails: r be < 1 by (R2). (b) is (U) for the slots 1 < j with P_1 <= be; e <= be is (1-al)(1-be) >= 0.
(c) If i = j, S = {1, j} removes the bidders j, 1, and OPT - OPT_S = 1 + al be. With t = al + be in [1,2]: 1 + al be - r t <= 1 + t^2/4 - r t <= 5/4 - r < 0, as this falls in t. So S does not fail. QED

**Lemma 4 (prices). PROVED.** Let 1 <= k < j and x_k := 1 - al/a_k (so x_1 = 1 - al, and x_k falls in k).
(a) w_k >= x_k + (1 - x_k) p_j.   (b) p_k <= x_k w_k + (1 - x_k) p_j.   (c) x_q <= x_k w_k for k < q < j.
(d) If l > j > k then w_l (1 - sg_l) <= P_j <= p_k <= x_k w_k + (1 - x_k) p_j.
(e) If l > j > k then w_l (1 - sg_l) <= w_k (1 - sg_l (1 - x_k)), that is (w_l - w_k)(1 - sg_l) <= w_k x_k sg_l.
(f) If l > q > j then (a_q - a_l) w_l <= a_q p_j <= a_q e. (No division: a_q may be 0.)
Proof. (a) (U) for k < j and bidder 1: al (1 - p_j) >= a_k (1 - P_k) >= a_k (1 - w_k); divide by a_k. (b) is (D) for k < j, divided by a_k.
(c) (U) for q < j gives P_q >= x_q + (1 - x_q) p_j as in (a). With P_q <= p_k and (b): x_q + (1-x_q) p_j <= x_k w_k + (1-x_k) p_j, and 1 - x_q >= 1 - x_k.
(d) (U) for j < l: a_l w_l >= al (w_l - P_j) (p_l >= 0 is dropped); then (B) and (b).
(e) (U) for j < l: P_j >= (1 - sg_l) w_l + sg_l p_l. (D) for k < l, divided by a_k, with a_l/a_k = sg_l (1-x_k): p_k <= (1 - sg_l (1-x_k)) w_k + sg_l (1-x_k) p_l. As P_j <= p_k and sg_l p_l >= sg_l (1-x_k) p_l, the claim follows.
(f) (U) for q < l gives a_l w_l >= a_q (w_l - P_q), and P_q <= p_j. QED

**Lemma 5 (counting). PROVED.** (a) If j < i and j < q < i, or q = j, then some bidder with number in [2, q] sits in a slot l >= q+1. (b) Other uses of the same principle are written out where they occur: if a set of bidders is larger than the set of slots
up to a position in which they could sit, one of them sits behind this position.
Proof of (a). The bidders 1, ..., q (q < i) are not in slot 1. These q bidders cannot all sit in the q - 1 slots 2, ..., q. The one behind slot q is not bidder 1, because j <= q. QED

## 3. Case C: j < i
**Step C0. Bidder j sits in a slot k > j.** It is not in slot j (bidder 1) and not in slot 1 (i != j). Suppose 1 < k < j. By (R2) and a_q >= al for q <= j: OPT - OPT_{k} <= a_k v_k - al (v_k - v_j), so (*) gives, after division by a_k,
x_k v_k + (1-x_k) v_j > r v_j, so x_k (v_k - v_j) > rho v_j. As j < i, v_j >= be, and v_k <= 1; Lemma 4(c) with slot 1 gives x_k <= be (1-al). So be (1-al)(1-be) > rho be, (1-al)(1-be) > rho > 1/4. But (1-al) + (1-be) <= 1, a contradiction.

Put u = v_j >= be, c = a_k. S = {1, j, k} removes the bidders i, 1, j, and SW(S) = al + be + c u. Comparing the sorted sums:
- k <= i: OPT - OPT_S = 1 + al u + a_i be + sum_{q=k}^{i-1} v_q (a_q - a_{q+1});
- k > i: OPT - OPT_S = 1 + al u + a_i be - sum_{q=i+1}^{k} v_q (a_{q-1} - a_q).
Facts: c < al/r ({k} fails, (R1): al u > r c u). be <= u <= 1. u (1-c) <= be ((U) for 1 < k, P_1 <= be). u (1 - c/al) <= (1-al) be + al e (Lemma 4(d) with slot 1).  (C)

**Step C1, k <= i.** Claim: a_i be + sum_{q=k}^{i-1} v_q (a_q - a_{q+1}) <= c be + c e ln(u/be). For k <= q < i take from Lemma 5(a) a slot l >= q+1 with w_l >= v_q; l > k > j, so by Lemma 4(f) v_q (c - a_{q+1}) <= w_l (c - a_l) <= c e.
Also v_q <= u, as q > j. So the left side is the integral over a in [0, c] of a step function that is be on [0, a_i] and at most min(u, c e/(c-a)) elsewhere, hence at most
c be + int_0^inf max(0, min(u, c e/z) - be) dz = c be + c e ln(u/be). Therefore S does not fail if
(I-C1)  1 + al u + c be + c e ln(u/be) - r (al + be + c u) < 0 whenever (C) holds.

**Step C2, k > i.** OPT - OPT_S <= 1 + al u + be a_i. Here 0 <= c <= a_i <= al, and Lemma 4(f) with j < i < k: c u >= a_i (u - e). Also u >= be > e, since al (be - e) = (1-al)(1-be) > 0. {1} fails: 1 - a_i (1-be) > r be by (R2) (all a_q >= a_i for q <= i). {1, j} fails: comparing sums,
OPT - OPT_{1,j} = 1 + a_i be + sum_{q=j}^{i-1} v_q (a_q - a_{q+1}) <= 1 + a_i be + (al - a_i) u <= 1 + al u - c (u - be), and this exceeds r (al + be). So a contradiction follows from
(I-C2)  min( 1 + al u + be A - r (al + be + c u),  1 + al u - c (u - be) - r (al + be) ) < 0 whenever (C) holds, with A = min(al, c u/(u-e), (1 - r be)/(1 - be)).
Here a_i <= A, so A >= 0. The case c = 0 is included: then A = 0, a_i = 0, and u (1-c) <= be gives u = be, so the first term is 1 + al be - r (al + be) < 0 as in Lemma 3(c).

## 4. Case B: i < j. Preparation
Now j >= 3. X := be (1-al). By Lemma 4(c) with slot 1, x_k <= X for 1 < k < j. Put x := x_i for i >= 2, s := a_i/al = 1/(1-x) (note i < j, so x is defined, x <= X), m := pi(i), w := w_i = v_m.

**Step B0 (i >= 3): the bidder g of slot 2 has g > i, and v_g >= max(sqrt x, x/X).** g is not 1 (j >= 3), 2, or i. Suppose g < i. Then 2 < g < i < j, v_g >= be, and as in Step C0 the failure of {2} gives x_2 (1-be) > rho be with x_2 <= be (1-al), a contradiction. So g > i.
Lemma 4(a),(c) with 2 < i < j: v_g >= x_2 and v_g x_2 >= x. As x_2 <= v_g and x_2 <= X, v_g^2 >= x and v_g >= x/X. (X > 0 by Lemma 3(a),(b).)

**Step B1: m > i.** m is not i (R0) and not 1 (i < j). For i = 2 this gives m >= 3. Suppose i >= 3 and 2 <= m < i. {i} fails, (R1), and v_q >= be for q <= i: a_m (v_m - be) + a_i be > r a_i v_m, so a_i (r v_m - be) < a_m (v_m - be).
Here v_m > be (else rho be < 0), and (v-be)/(r v-be) increases in v, a_m <= a_2 <= al/(1-X). So 1 <= s < (1-be)/((1-X)(r-be)).
Take S = {1, j}. Comparing sums:   (E)  OPT - OPT_{1,j} = 1 + a_i be - sum_{q=i+1}^{j} v_q (a_{q-1} - a_q).   So 1 + a_i be > r (al + be). This contradicts
(I-A0)  1 + al s' be - r (al + be) < 0 for s' = (1-be)/((1-X)(r-be)) >= 1.

So m > i, w <= be and x <= w (Lemma 4(a)). Put h := wx/(1-wx). By Lemma 4(c) with slot i: x_q <= wx, so **1 <= sg_q <= 1 + h for i < q <= j** (sg_j = 1).   (H)
D0 := 1 - (1+h)/r, G := x w + (1-x) e.

**The set S = {1, i, j}** removes the bidders i, m, 1; SW(S) = be + a_i w + al. Comparing the sorted sums, with F from Lemma 1(c):
- m <= j: OPT - OPT_S - r SW(S) = F(al,be,x,w) + al Y1,  Y1 = sum_{q=m}^{j-1} (sg_q - 1)(v_q - v_{q+1});
- m > j:  OPT - OPT_S - r SW(S) = F(al,be,x,w) + al Y2,  Y2 = sum_{q=j+1}^{m} (1 - sg_q)(v_{q-1} - v_q).
Lemma 1(c) applies (al s = a_i <= 1), so F <= 0. **If m = j, S does not fail: contradiction.** By (H), Y1 <= h (w - v_j), so also v_j < w if m < j. Left: m < j (Section 5) and m > j (Section 6).

**Bidders behind their place.** Let bidder b (b >= 2, b != i) sit in a slot f > b, f > i, f != j. We say b is *high* if b > i, *low* if b < i.
- (High) sg_b <= 1 + h by (H) if b <= j, and sg_b <= 1 if b > j. So (R1) gives: sg_b v_b > r sg_f v_b, so sg_f < (1+h)/r, 1 - sg_f > D0.
- (Low, only for i >= 3) Let T be a lower bound for some v_{q0} with i < q0, such that T = v_g or T = v_m (or T = v_j if f > j). Let s2 := 1/(1-X), s3 := min(s, 1+h), V := v_b in [be, 1]. In (R1) the terms with q <= i have v_q >= be. The terms with i < q <= min(f, q0) have
  v_q >= T and their rates fall from s to a value <= s3 (by (H), or because the slot is behind j). So V (sg_b - r sg_f) > (sg_b - s) be + (s - s3) T, and since V >= be and sg_b <= s2 (b >= 2):
  V (1 - sg_f) > V (1 - s2/r) + K/r, K := (s2 - s) be + (s - s3) T. The right side is linear in V, so V (1 - sg_f) > L(K) := min over V in {be, 1} of V (1 - s2/r) + K/r.
  If f > j, the terms up to q = j have v_q >= v_j, so K may be replaced by K' := (s2 - s) be + (s - s3) max(T, v_j) + (s3 - 1) v_j.

**The set {1, j}, i >= 3.** In (E) the terms up to q = g (or m, or j) have v_q >= v_g (or w, or v_j), and the later terms (up to j) have v_q >= v_j. So with T* := max(sqrt x, x/X, w):
(E1) 1 + al s be - al (s - s3) T* - al (s3 - 1) v_j - r (al + be) > 0, and here T* may be replaced by max(T*, v_j).
**Single sets, i = 2.** With s3 := min(s, 1+h) for m < j and s3 := 1 for m > j, the values v_3, ..., v_{min(m,j)} are >= w, and the rate falls from s to a value <= s3 on them. So the failures of {1}, {j}, {1, j} give
(S) 1 - al s (1-be) > r be;  1 - (1 - al s) be - al (s - s3) w > r al;  1 + al s be - al (s - s3) w > r (al + be).

## 5. Case B with m < j
The slots 2, ..., j-1 without slot i are j-3 slots; none holds 1, i or m; only j-4 bidders with numbers in [2, j-1] are left. So some slot t in [2, j-1], t != i, holds a bidder p >= j. Put W := w_t = v_p <= v_j < w.

**5.1 t < i** (so i >= 3). Lemma 4(c): W x_t >= x_i = x and x_t <= X, so v_j >= W >= x/X and Y1 <= h (w - x/X), with w > x/X.

**5.2 t > i.** Put y := x_t, phi := y/(1-y) = sg_t - 1. Then 0 <= y <= wx, phi <= h, and W >= y + (1-y) p_j >= y. Also w >= x + (1-x) p_j. (Lemma 4(c),(a))
Since sg_q - 1 <= h for all q in [m, j-1] and <= phi for q >= t:  if t >= m then v_t <= w and Y1 <= h (w - v_t) + phi (v_t - v_j);  always Y1 <= h w.
(P1) p = j: {t} fails, (R2) as in Step C0: y (v_t - W) > rho W, so y > 0 and v_t - W > rho W/y >= rho.
(P2) p > j: {t} fails, (R2), rates >= al up to q = j: y v_t + (1-y) v_j > r W.
(Q1) If t < m: the bidders in [2, t] without i are t-2 (m is not among them), and the slots in [2, t] without i and t are t-3, while slot t holds p > t. So a bidder b in [2, t], b != i, sits in a slot f > t, f != j, and v_b >= v_t >= w.
(Q2) If p > j: the bidders in [2, j] without i, m are j-3, the slots in [2, j-1] without i, t are j-4. So a bidder b in [2, j], b != i, sits in a slot f > j, and v_b >= v_j >= W.
*A low bidder b in (Q1) or (Q2).* If f > j then V (1 - sg_f) <= y W + (1-y) p_j <= wx w + e by Lemma 4(d) with slot t; if f < j the left side is <= 0. So L(K) < wx w + e with T = T*. Then we use Y1 <= h w.   (Low1)
*All bidders b in (Q1), (Q2) high.* If 1 + h >= r we use Y1 <= h w. Let 1 + h < r; then D0 > 0, sg_f < 1, so f > j. Lemma 4(d),(e) with slot t: v_b D0 < y W + (1-y) p_j, and v_b <= W (1 + kap y), kap := (1-D0)/D0.
 - t < m: w D0 <= v_b D0 < wx w + p_j, so p_j > pi1 := (D0 - wx) w. We use Y1 <= h w.
 - t >= m, p = j: w >= v_t > W + rho W/y. The bound h (w - v_t) + phi (v_t - W) falls in v_t - W and in W, so with W >= y, v_t - W >= rho: w >= y + rho and Y1 <= h (w - rho - y) + phi rho.
 - t >= m, p > j: by (Q2) v_j <= W (1 + kap y) and W D0 <= v_j D0 < y W + (1-y) p_j, so p_j >= pi2 := max(0, y (D0 - y)/(1-y)) (if D0 > y use W >= y). By (P2), y > 0 (if y = 0, then W (1 + 0) >= v_j > r W is false) and
   v_t > (W/y) (r - (1-y)(1 + kap y)) = (W/y) (rho - (kap-1) y + kap y^2). If the last bracket is >= 0, then v_t is at least this bracket, because W/y >= 1. In every case v_t >= v_j >= W >= y (t < j).
   Hence w >= v_t >= VT := max(y, rho - (kap-1) y + kap y^2), and Y1 <= h (w - VT) + phi (VT - y).
Summary: Y1 <= G1(w, x, e, y) := h w if 1 + h >= r; else the largest of those of the following numbers whose condition holds (minus infinity if none does):
  h w if [pi1]; h (w - rho - y) + phi rho if w >= y + rho; h (w - VT) + phi (VT - y) if [pi2] and w >= VT. Here [z] means: z <= e and w >= x + (1-x) z (both follow from z <= p_j).

**5.3 End of the case.** S = {1, i, j} fails, F + al Y1 > 0. This contradicts
(I-B1) (i = 2; 5.1 and low bidders do not occur) F(al,be,x,w) + al G1(w,x,e,y) < 0 whenever (S), x (be - w) > rho w ({2} fails, (R2)), and 0 <= y <= wx;
(I-J1) (i >= 3) min( F + al max(0, h (w - x/X), h w if L(K) <= wx w + e, G1(w,x,e,y)), the left side of (E1) with v_j replaced by 0 ) < 0 whenever 0 <= y <= wx, T* <= be, K with T = T*.

## 6. Case B with m > j
Put u := v_j; x <= w <= u <= be. 
(N) Let j < q <= m. The bidders in [2, q-1] without i are q-3; the slots in [2, q-1] without i and j are q-4, slot i holds m >= q and slot j holds 1. So a bidder b in [2, q-1], b != i, sits in a slot l >= q; v_b >= v_{q-1} >= v_m = w and
1 - sg_q <= 1 - sg_l. Lemma 4(d) with slot i: v_b (1 - sg_l) <= G = x w + (1-x) e. So 1 - sg_q <= min(1, G/v_{q-1}), and summing the steps, Y2 <= int_w^u min(1, G/v) dv.   (Y)

**6.1 i >= 3.** If one of the bidders b in (N) is high, then D0 w <= G (trivial if D0 <= 0, else D0 w <= D0 v_b < G). If one is low, L(K') < G. If G < D0 w, all of them are low, v_b >= be, so 1 - sg_q <= G/be and Y2 <= G (u - w)/be. (For q = m there is at least one b.) A contradiction follows from
(I-J2) if D0 w <= G or L(K') <= G:  min( F + al Y, left side of (E1) with max(T*, u) for T* and v_j = u ) < 0, where Y := the integral in (Y), or if G < D0 w the smaller of it and G (u-w)/be; T* <= be; K' with T = T*.

**6.2 i = 2.** All bidders b are high. The bidders in [3, j] are j-2, the slots in [3, j-1] are j-3, and slot 2 holds m > j. So a bidder b in [3, j] sits in a slot f > j. Put v := v_b >= u and D := 1 - sg_f. Then D > D0, v D <= G (Lemma 4(d)) and
v <= w (1 + x (1-D)/D) (Lemma 4(e)), both with slot 2. Also {2} fails, (R2): x be + (1-x) u > r w.
*(a) f >= m.* Put M := 1 - sg_m <= D. In (R1) for {f} the terms with q <= m have v_q >= w, so v sg_b - w (sg_b - sg_m) > r (1-D) v. With sg_b <= 1 + h: (v - w)(1+h) + w (1-M) > r (1-D) v, so M w < (r D - rho) v + h (v - w).
As sg_q >= sg_m for q <= m, Y2 <= M (u - w), u <= min(v, be).
*(b) f < m.* In (R1) for {f} all terms have v_q >= v_f, so (v - v_f)(1+h) + v_f (1-D) > r (1-D) v, v_f (h + D) < v (h + r D - rho). And v_f >= w. For q <= f, 1 - sg_q <= D; for q > f use (N):
Y2 <= D (u - v_f) + int_w^{v_f} min(1, G/v') dv' <= D (u - w) + max over z in [w, min(v_f, G/D)] of ( int_w^z min(1, G/v') dv' - D (z - w) ), and the maximum is at the right end (at 0 if the interval is empty).
A contradiction follows from the next two statements, in both of which (S) (with s3 = 1), D0 < D <= 1, v := min(w (1 + x(1-D)/D), G/D) >= w, u := min(v, be) and x be + (1-x) u > r w are assumed (all bounds above increase in v and u, since D > D0 gives h + r D - rho > 0):
(I-B2a) F + al M (u - w) < 0 if M := min(D, ((r D - rho) v + h (v - w))/w) >= 0;
(I-B2b) F + al ( D (u-w) + max(0, int_w^z min(1, G/v') dv' - D (z-w)) ) < 0 if vf := min(u, v (h + r D - rho)/(h + D)) >= w, z := min(vf, G/D).
(If w = 0 in (a), the bound gives v > 0, and M = D is used.)
The divisions by D are allowed: (S) with s3 = 1 implies D0 > 0. This is part of what the computation of Lemma 6 shows: a box that contains a point with D = 0 is accepted only if the conditions above exclude it, so a point
with (S) and D0 <= 0 (where D = 0 would not be excluded) would stop the program from finishing.

This covers all cases, so there is no counterexample, OPT <= r SW holds for all price systems, and with Lemma 1(b) the Theorem is proved, provided:

## 7. The inequalities
**Lemma 6. PROVED (exact computation).** (I-A0), (I-C1), (I-C2), (I-J1), (I-J2), (I-B1), (I-B2a), (I-B2b) hold for all real arguments in the stated ranges.
Method: sim/verify.cpp. Variables and boxes: al, be in [1/5, 4/5] (Lemma 3; and be < 1/r, al + be >= 1); in Cases J and B be = 1 - al + al e with e in [0,1], x in [0, 0.64] (x <= X < 1/r^2 < 0.631), w in [0, 4/5], and one more variable:
y in [0, 0.52] (y <= wx < 0.51), u in [0,1] or D in [0,1]; in Case C c = z al/r with z in [0,1], and u in [0,1] in (I-C2). In (I-C1) the left side increases in u, so u is replaced by its largest value under (C).
Every number is an integer times 2^-40; each operation is rounded outwards and checked against overflow; r is the interval [1.2591334158, 1.2591334159]
(Lemma 1). A box is accepted if the upper bound of the left side is negative or the conditions exclude the box; else it is halved. F is bounded through its corners (linear in e, s, w and concave in al), the logarithm by its series with a
bound for the rest. All boxes are accepted after 205 / 7183 / 92919 / 81029 / 2575113 / 434283 / 113631 / 140197 boxes (A0, C1, C2, J1, J2, B1, B2a, B2b), a few seconds in total.
