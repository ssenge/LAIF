# First Fit applied to k copies of a list: the ratio 11/8 is exceeded for k = 3 and k = 4

Posted 2026-12-29.

## Result

| Question | Result | Status |
|---|---|---|
| In k-times bin packing every item of a list D is packed into k different bins; First Fit is applied to the k copies of D one after the other, and no bin gets two copies of the same item. Is the absolute ratio FF_k(D^k)/OPT(D^k) at most 11/8 for every k > 1? | No for k = 3 and k = 4. For k = 3 a list of 102 items with bin capacity 675 has FF_3 = 141 and OPT = 102, ratio 47/34 ≈ 1.3824. For k = 4 a list of 702 items with capacity 14325 has FF_4 = 1156 and OPT = 840, ratio 289/210 ≈ 1.3762. In general the asymptotic ratio is at least 4/3 + 5/(27k) for every k ≥ 1 (Theorem 1) | Proof.paper; exact computations in `sim/` |

Previous best bounds: the ratio is conjectured to be 11/8 for every k > 1, with asymptotic upper bound 3/2 + 1/(5k) [1]; lower bounds 859/600 for k = 2 and 4/3 + 1/(9k) for every k, with the case k ≥ 3 above 11/8 stated as open, in [2]. For k = 2 the conjectured value was already exceeded: ratio 7/5 by a list of eight items [3], and 859/600 in [2]. For k = 1 the exact value 17/10 is known. Here 4/3 + 5/(27k) is larger than 4/3 + 1/(9k) for every k ≥ 1; for k = 2 the bound 859/600 of [2] is larger, so the improvement is for k ≥ 3.
To our knowledge the lists for k = 3 and k = 4 are the first ratios above 11/8 for k ≥ 3.

Scope. The explicit lists are exact integer computations. The family of Theorem 1 gives ratios above 11/8 only for k = 3 (from h = 2 on) and k = 4 (from h = 4 on); for k ≥ 5 the question is open here, and so is any limit above 4/3 for large k. The table of Section 5 covers lists of at most 7 items.

## 1. The algorithm

D^k is the list D repeated k times. Item i of copy c goes into the first bin that has room and does not contain a copy of item i; if there is none, a new bin is opened at the end. Bins have capacity S, sizes are positive numbers at most S (integers in all lists here). OPT(D^k) is the least number of bins of any packing under the same rule (no bin contains two copies of the same item).

## 2. Theorem 1

Let h, r ≥ 1, q = 2^h, a_1 = 19 and a_{j+1} = a_j(a_j − 1) + 1 (so 19, 343, 117307, ...), and c_r = 1/2 + Σ_{j ≤ r} 1/(a_j − 1). For every N with 3q | 2N, (a_j − 1) | N for all j ≤ r, and there is a list D such that for every k ≥ 1

- OPT(D^k) = k(3N − 4N/(3q)),
- FF_k(D^k) = k(4N − 2N/q) + c_r·N.

Let R_k be the limit for m → ∞ of the supremum of FF_k(D^k)/OPT(D^k) over all lists D with OPT(D^k) ≥ m. Then R_k ≥ (4 − 2/q + c_r/k)/(3 − 4/(3q)) for every h; as h → ∞ the right side tends to 4/3 + c_r/(3k), so R_k ≥ 4/3 + c_r/(3k), and for k ≥ 2 the right side increases with h. With r = 1 (c_1 = 5/9) this is 4/3 + 5/(27k); for r → ∞ it is 4/3 + 0.186163/k, with c = 1/2 + 1/18 + 1/342 + ... = 0.558488. With r = 1 the bounds in the limit h → ∞ are 77/54 = 1.4259 for k = 2, 113/81 = 1.3951 for k = 3, 149/108 = 1.3796 for k = 4 and 37/27 = 1.3704 for k = 5.

**Construction.** The construction extends the list of [2, Section 3]; new are the small items s and v_j. Let S = 3A with A large enough depending on h and r (not on N or k), x_i = A − q + 2^i and y_i = A + 2q − 2^i for 0 ≤ i ≤ h, s = ⌊(A + 2q − 2)/3⌋ + 1, v_j = ⌊S/a_j⌋ + 1 and z = S − y_0 − s − Σ v_j. As A → ∞, z/S → 1 − 1/3 − 1/9 − Σ 1/a_j = 1/2 + 1/(a_{r+1} − 1) > 1/2 (use 1/a = 1/(a − 1) − 1/(a(a − 1))). So for large A: 2z > S, S ≥ a_j(a_j − 1), 2(q + s) ≤ A, A > 4q, s > v_1 and s < x_0, and the v_j are weakly decreasing. The list D, in this order:

0. for j = r, ..., 1: N items v_j;
1. N times the pair x_0, s;
2. N times y_0, x_0;
3. for i = 1, ..., h: N/2^{i−1} times y_i, x_i;
4. N items z.

**Optimum.** y_0 + z + s + Σ v_j = S, 2x_{i−1} + y_i = 3A = S and 3x_h = 3A = S. The numbers of items (x_0: 2N; x_i and y_i: N/2^{i−1}) give a packing of D into N + Σ_{i=1}^h N/2^{i−1} + 2N/(3q) = 3N − 4N/(3q) completely full bins, with distinct items in each bin. k copies of this packing are valid, and the volume bound shows they are optimal.

**First Fit.** Call x_i, y_i, z large (each is at least x_0 = A − q + 1) and v_j, s small. Let P = N + Σ_{i≥1} N/2^{i−1} = 3N − 2N/q be the number of pairs in parts 2 and 3. A pair x_i + y_i = 2A + q leaves room A − q < x_0.

*Copy 1.* Part 0: a_j − 1 items v_j fit in a bin ((a_j − 1)v_j ≤ S since S ≥ a_j(a_j − 1)) and leave room less than S/a_j < v_j; later items are not smaller than v_j. So N/(a_j − 1) bins per j, all closed. Part 1: x_0 opens a bin; then s, x_0, s join it. After x_0, s, x_0 the room is A + 2q − 2 − s ≥ s; after the second s it is A + 2q − 2 − 2s < s < x_0. So N/2 closed bins. Parts 2 and 3: each pair opens one bin, which stays closed to later large items. Part 4: every z opens a bin, as 2z > S. Total c_r·N + P + N = c_r·N + 4N − 2N/q.

*Invariant after copy j.* The last N bins hold one z each and nothing else; every other bin has room less than x_0; directly before those N bins are the P pair bins of copy j, each holding only its pair. This is true for j = 1. Suppose it holds for j. In copy j + 1:

- Every small item goes into a bin not later than the pair bins of copy j. Pair bins of copy j contain no copy of a small item from copies up to j, so the copy rule does not exclude them. If a small item (of size at most s) fitted in none of them, each would hold small items of copy j + 1 of total size more than A − q − s ≥ A/2 (as 2(q + s) ≤ A), together more than P·A/2 ≥ N·A (P = 3N − 2N/q ≥ 2N as q ≥ 2). But the small items of one copy have total size N(S − y_0 − z) < N(3A − A − 3A/2) = NA/2, a contradiction.
- The items x_0 of part 1: only the N z-bins have room at least x_0; there the room is S − z ≥ x_0, and after one x_0 it is less than S/2 − x_0 < x_0 (as 4x_0 > 4(A − q) > 3A). So they fill the N z-bins, one each (these bins hold only a z, so no copy conflict).
- Now all bins have room less than x_0. So each pair of parts 2 and 3 opens one bin, closed afterwards, and each z opens a bin. This gives P + N = 4N − 2N/q new bins, and the invariant holds again.

Summing over the copies gives the formula. ∎

## 3. The explicit lists

**k = 3.** Capacity S = 675, 102 items in this order: 12 × [97], 12 × [218], 12 × (240, 218), 12 × (239, 219), 6 × (237, 221), 3 × (233, 225), 12 × [338]. The total size is 22950 = 34 · 675. This list is a variant of the family of Theorem 1 (c = 1/2, a different order, no items v_j), checked by direct computation.

- *Optimum.* The 34 full bins 12 × {240, 97, 338}, 12 × {218, 218, 239}, 6 × {219, 219, 237}, 3 × {221, 221, 233} and 1 × {225, 225, 225} partition D by item index. Used once per copy this packs D^3 into 102 bins, all full, with distinct items in each bin; the volume 68850 = 102 · 675 gives OPT(D^3) = 102.
- *First Fit.* After copies 1, 2, 3 it uses 51, 96, 141 bins. In copy 1: 2 bins of 6 × 97, 4 bins of 3 × 218, 33 pairs and 12 bins of 338. In each of copies 2 and 3 the items 97 go in twos into 6 further bins {240, 218} of copy 1 (room 217), the items 218 one each into the 12 bins with 338, and the 33 pairs and the 12 items 338 open 45 bins.

So FF_3 = 141, and 141/102 = 47/34 > 11/8, since 47 · 8 = 376 > 34 · 11 = 374.

**k = 4.** Theorem 1 with h = 4, r = 1, N = 72, A = 4775, S = 14325 gives 702 items (A = 4775 satisfies all the inequalities listed in the construction, for example 2z = 14326 > S); FF_4 = 319, 598, 877, 1156 bins after 1, 2, 3, 4 copies, and an explicit packing into 840 full bins, so FF_4/OPT = 1156/840 = 289/210 ≈ 1.3762 > 11/8.

Both are absolute ratios on one list, so the conjectured value 11/8 of [1] is exceeded for k = 3 and k = 4. The asymptotic ratio of the family also exceeds 11/8, since N can be any multiple of a fixed number, at h = 2 for k = 3 and at h = 4 for k = 4.

## 4. Small cases of the family

`sim/verify.py` simulates First Fit exactly for the family with (h, r, N) = (1, 1, 18), (2, 1, 36), (3, 1, 72), (4, 1, 72), (5, 1, 144), (1, 2, 342), for up to 5 copies, and compares with the closed forms; it also builds the explicit packings and the 102-item list.

## 5. Exhaustive table for at most 7 items

Maximum of FF_k/OPT over all lists with exactly n items (exact OPT):

| n | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|
| k = 2 | 1 | 1 | 5/4 | 4/3 | 4/3 | 7/5 |
| k = 3 | 1 | 1 | 7/6 | 6/5 | 4/3 | 4/3 |
| k = 4 | 1 | 1 | 9/8 | 7/6 | 5/4 | 13/10 |

First Fit and OPT depend only on the order of the items and on the family of feasible sets. After sorting by size, these families are closed under deleting an item and under replacing an item by a smaller one, they contain all singletons, and they have no 2-summability violation (feasible A_1, A_2 and infeasible B_1, B_2 with the same multiset union). There are 17, 92, 994 and 28262 such families for n = 4, 5, 6, 7, and integer sizes with maximum at most 4, 6, 10, 18 realise all of them, so the table covers all real sizes. So the least number of items n* with ratio above 11/8 satisfies 8 ≤ n* ≤ 102 for k = 3 and 8 ≤ n* ≤ 702 for k = 4.

## Files

- `sim/verify.py`: Section 4 (about 1 second).
- `sim/exhaustive.cpp`: Section 5; compile with `c++ -O2 -std=c++17`; arguments n, k, shard, number of shards (for n = 6 the run takes under a second).

## References

[1] D. Baghel, A. Ravsky, E. Segal-Halevi, k-times bin packing and its application to fair electricity distribution. arXiv:2311.16742 (SAGT 2024).

[2] D. Ireland, A lower bound for first fit applied to k copies of a list. Hexagon 2612.10715, 2026.

[3] K. Wu, First Fit run twice can use 7/5 of the optimal number of bins, https://kenwu.is-a.dev/lab/first-fit-twice-ratio/, December 2026.
