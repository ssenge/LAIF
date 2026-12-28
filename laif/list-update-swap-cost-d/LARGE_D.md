# One rule for all swap costs d ≥ 13

Setting as in [`PAIRS_TO_LISTS.md`](PAIRS_TO_LISTS.md): a list of n items, no free exchanges, every exchange of neighbours costs the integer d.

**Theorem 2.** For every integer d ≥ 13 and every n there is a deterministic online algorithm with cost at most ρ(d)·OPT on every request sequence, where

ρ(d) = 3.81107 + 1.58821/d, and ρ(d) = 3.81107 if 8 divides d.

The largest value is ρ(13) = 3.93324. No additive constant is needed when both sides start with the same list.

The inequalities in Section 2 are finitely many and are checked in integers by `sim/check_timer.py`. Sections 3 and 4 are a written argument for all d ≥ 13 and all n.

## 1. The rule

Every item x has an age, a real number that starts at 0, and at times a marker in the list. A marker is a remembered place and costs nothing. The items and the markers stand in one common order. Putting an item or a marker at the front means putting it before all items and all markers, and an item that goes to its marker takes the place of the marker in this order. A request to x adds 1/d to the age of x. If the age of x reaches or passes one of the values below, x takes one of the listed actions after the request. Since 1/d < 1/8, at most one value is passed per request.

| age | possible actions, with weights |
|---|---|
| 4/8 | put the marker of x at the front of the list (1) |
| 5/8 | nothing (0.366), marker to the front (0.634) |
| 6/8 | nothing (0.651), marker to the front (0.349) |
| 12/8 | nothing (0.531), marker to the front (0.145), x goes to its marker (0.324) |
| 13/8 | x goes to its marker (0.778), x goes to the front (0.222) |

When x goes to its marker or to the front, its marker is removed and 12/8 or 13/8 is subtracted from its age. A marker is always ahead of its item. Among the possible actions x takes one with the least value of

d·(number of items passed) + the sum over all y ≠ x of d·Φ(state of the pair {x, y} after the request and the action),

with the potential Φ of Section 2 for ε = 1/d, or for ε = 0 if 8 divides d (see Section 3). Ties are broken in any fixed way. The weights are used only in the proof.

In short: an item marks the front of the list after about 0.5d of its requests, may renew the mark later, and after about 1.5d to 1.6d requests jumps to its mark or to the front.

## 2. Pair states and the potential

Take two items 0 and 1. A pair state consists of the order k of the two items and of the markers that are present, the ages a_0 and a_1, and

u = (W(1 ahead) − W(0 ahead))/d in [−1, 1],

where W(·) is the least cost of serving the requests to the pair so far and ending in the given order. A request to 0 changes d·u to min(d·u + 1, d) and raises the optimum min W of the pair by 1 if u < 0 and by 0 otherwise. For a request to 1 the signs are exchanged.

The age axis has the nodes j/8 for j = 0, ..., 13. Each action age below 13/8 is a double node: "before" and "after" the action. An age equal to an action age always means "after". Φ(k, ·) is given at the nodes, with u a multiple of 1/8, and is linear on every simplex of the triangulation cut out by the planes x_i ∈ Z/8 and x_i − x_j ∈ Z/8 in the coordinates (x_1, x_2, x_3) = (u, a_0, −a_1). Exchanging the two items maps (u, a_0, −a_1) to (−u, a_1, −a_0). This keeps the triangulation, and Φ is symmetric under it. On a slice "a_0 = node" the triangulation is the same planar one for all nodes.

Let beh_z = 1 if the other item is ahead of z, and 0 otherwise. The two files `sim/timer_0.json` (ε = 0, R_0 = 3.81107) and `sim/timer_13.json` (ε = 1/13, R_1 = 3.93324) use the same weights p_a. For each of them the script checks Φ ≥ 0, that Φ = 0 at the start (ages 0, no markers, u = 1 with 0 ahead), and

- **(I)** on every simplex: ∂_u Φ + ∂_{a_0} Φ + beh_0 ≤ R·[simplex in u ≤ 0] and −∂_u Φ + ∂_{a_1} Φ + beh_1 ≤ R·[simplex in u ≥ 0];
- **(B)** on u = 1: ∂_{a_0} Φ + beh_0 ≤ 0 along every edge in direction a_0, and on u = −1: ∂_{a_1} Φ + beh_1 ≤ 0 along every edge in direction a_1;
- **(E)** at every action age of z, for all nodes of u and of the other age: Σ_a p_a [(1 + ε) sw_a + Φ(state after a)] ≤ Φ(state before), where sw_a = 1 if action a exchanges the two items and 0 otherwise.

In (B) the derivative on each triangle of the face is the difference along one such edge, so (B) holds on the whole face. The files store 8·10^6·Φ as integers: 12359 values, 70464 simplices and 14314 inequalities (E) in each file.

For fixed weights the conditions are linear in (Φ, R, ε). For 0 ≤ ε ≤ 1/13 the convex combination of the two certificates with the factor 13ε on the second one is therefore a certificate for ε with

R(ε) = R_0 + 13ε(R_1 − R_0) = 3.81107 + 1.58821·ε.

## 3. One request

Let ε = 1/d, or ε = 0 if 8 divides d, and let Φ and R belong to this ε.

**Lemma.** For a request to z in {0, 1} and for every pair state that the rule can reach,

beh_z + d·E[sw] + d·E[Φ(new)] − d·Φ(old) ≤ R·inc,

where E is the mean over the weights p_a and inc is the increase of the optimum of the pair.

*Proof.* By symmetry let z = 0. The number d·u is an integer. Consider the path

s ↦ (min(u + s, 1), a_0 + s, a_1), 0 ≤ s ≤ 1/d.

If inc = 1, then d·u ≤ −1 and the path stays in u ≤ 0. If inc = 0, it stays in u ≥ 0. While the first coordinate is below 1 the path has direction (1, 1, 0) in (u, a_0, a_1). At each of its points some closed simplex contains the next piece of the path. This simplex can be chosen in the half u ≤ 0 or u ≥ 0 in which the path stays, and, if a_1 is an action age, on the side after the action. By (I) the derivative of Φ along the path is at most R·inc − beh_0. If u = 1, the same follows from (B).

*No action.* Integration gives d·Φ(new) − d·Φ(old) ≤ R·inc − beh_0.

*An action age is reached at s = t, 0 < t ≤ 1/d.* Up to s = t the potential grows by at most t(R·inc − beh_0). At s = t use (E). It holds for all real values of u and a_1, since both sides are linear on the triangles of the slice, and these are the same for all nodes. After action a continue from the new state, for the remaining length 1/d − t. The growth there is at most (1/d − t)(R·inc − beh^a), where beh^a belongs to the new order. The end point is the true new state, because the action changes only the order and the age and neither has an influence on the change of u. Together

d·E[Φ(new)] − d·Φ(old) + (1 + ε)d·E[sw] + d·t·beh_0 + (1 − d·t)E[beh^a] ≤ R·inc.

Item z only moves forward, so beh_0 − E[beh^a] = E[sw], and

beh_0 − d·t·beh_0 − (1 − d·t)E[beh^a] = (1 − d·t)E[sw] ≤ ε·d·E[sw].

The last step holds because 1 − d·t < 1 = ε·d if ε = 1/d. If 8 divides d, all ages that occur are multiples of 1/d, so t = 1/d and the left side is 0. Adding the last two displays gives the claim. ∎

## 4. From pairs to lists

Each action moves x or its marker to the place of the marker of x or to the front. It therefore acts on the pair {x, y} in the way described above for every y, and it does not change pairs without x. The weights depend only on the age of x, so they are the same for all pairs {x, y}. Sum the Lemma over all y ≠ x. The weighted mean over the actions of

Σ_y [beh + d·sw + d·Φ(new) − d·Φ(old)]

is at most R·Σ_y inc. The rule takes an action with the least value of this sum, so the inequality holds for the action taken. The first two terms are the cost of the algorithm for this request, if a request at position l costs l − 1. Sum over all requests. Since Φ = 0 at the start and Φ ≥ 0, the cost of the algorithm is at most R times the sum of the optima of all pairs. This sum is at most OPT, because every plan for the list gives a plan for each pair, and the costs add up. If a request at position l costs l, both costs grow by the number of requests, and R ≥ 1. ∎

## Scripts

`sim/check_timer.py sim/timer_0.json sim/timer_13.json` checks Section 2 in integers. `sim/sim_timer.py` plays the rule on lists with exact fractions and tests the summed inequality of Section 4 at every request. Both use only the standard library.
