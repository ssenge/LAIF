# List update with uniform swap cost: deterministic algorithms with ratios 3.24698 and 3.2297

*24 December 2026, Lean proofs 25 December 2026*

**Model.** All results on this page are for the uniform cost model of [1]: every swap of two neighbouring items costs 1, also for the requested item, the set of items is fixed (no insertions or deletions), and the algorithm is deterministic. They say nothing about the standard model, in which the requested item moves forward for free.

**Problem.** A list of n items receives requests one after the other. A request to the item at position l costs l-1, and swapping two neighbouring items costs 1. An online algorithm decides after each request how to rearrange the list. How close can its cost stay to the cost of an optimal plan that knows all requests in advance? No deterministic algorithm has a ratio below 3 [2]. The best ratio known before was (23+√17)/8 = 3.3904 [1], which also covers insertions and deletions.

**Theorem 1.** The marker rule below has cost at most R times the optimum, for every list length and every request sequence, with

R = 2 + 2cos(2π/7) < 3.24698.

**Theorem 2.** A rule with two markers and one bit per item has cost at most 3.2297 times the optimum, for every list length and every request sequence.

Neither bound has an additive constant. The optimum starts from the same list as the algorithm. Both bounds also hold if a request at position l costs l: with T requests both costs grow by T, and cost + T ≤ R·(OPT + T). The proof of Theorem 1 fits on a page. Theorem 2 rests on 98 inequalities between whole numbers. Both theorems are proved in Lean.

**Theorem 3 (limit of the method).** Consider rules in which a requested item stays, goes to the front, or goes forward to a place that was the front at one of its own earlier requests. Both rules on this page are of this kind. If such a rule has a proof with weights that depend only on the earlier actions of the requested item and with a potential that is a sum over pairs, the ratio obtained is at least 3 + 1/91. The exact hypotheses and the proof are in [`LIMITS.md`](LIMITS.md).

| | ratio |
|---|---|
| Previous best bound [1] | 3.3904 |
| Theorem 1, one marker per item | 3.24698 |
| Theorem 2, two markers and one bit per item | 3.2297 |
| Lower bound for deterministic algorithms [2] | 3 |

## The marker rule

Every item x owns a marker m(x) that costs nothing to pass or to move. Items and markers together form one ordered list of 2n objects. At the start m(x) lies directly in front of x. For two items, the *pair optimum* is the optimal cost of the requests to these two items on a list of only the two. The pair *prefers* y if ending with y in front is cheaper so far, and it is *tied* if both orders cost the same.

On a request to x, count the items y in front of x:

- N: those with m(x) in front of m(y);
- A: those with m(y), m(x), y in this order whose pair preferred y before the request;
- B: those with m(y), m(x), y in this order whose pair was tied before the request.

Let u = 2cos(2π/7) = 1.24697... and p = 1/u = 0.80193.... If u·N ≥ (2+p)·A + B, move x to its marker; otherwise leave x where it is. In both cases put m(x) at the front of the list. If both sides of the inequality are equal, then N = A = B = 0 and the two actions give the same list.

In other words: when x is requested again, the rule weighs the items in front of x that were not requested in the meantime against those that were requested and stand behind the place that was the front of the list at the last request to x. On the first request to x it leaves x where it is.

## Proof of Theorem 1

W denotes the work function of a pair: W(xy) is the optimal cost of the two-item problem so far, ending with x in front of y. At the start it is 0 for the starting order and 1 for the other. OPT2 is the sum of the pair optima; OPT2 ≤ OPT, since every swap and every unit of access cost belongs to exactly one pair [1].

The idea: leaving x with weight 1-p and moving it to its marker with weight p meets the bound for every single pair. The weights do not depend on the pair, so the better of the two actions meets it for the whole list.

Write p = 1/u, q = 1-p, g = 1+u. From u³ + u² - 2u - 1 = 0 it follows that p³ + 2p² - p - 1 = 0. Also R = 2+u.

**Pair states.** Fix a pair and let f be its front item, b its back item in the current list. |W(fb) - W(bf)| ≤ 1. Mode: α if W(fb) < W(bf) (the list order is preferred), β if equal, γ if W(bf) < W(fb).

Always m(z) lies in front of z: true at the start; a request puts m(z) at the front, and other requests do not change the order of m(z) and z. So the four objects have one of the orders

- d: m(f) f m(b) b;
- o: m(f) m(b) f b;
- n: m(b) m(f) f b.

**Requests to a third item** move neither f, b, m(f), m(b) nor change W of the pair. They leave the pair state unchanged.

**Work function.** A request to z adds 1 to W for the order with z behind, then caps the difference at 1. So the preference moves one step towards z (no change if z is already preferred), and min W grows by 1 exactly if the other item was preferred before, else by 0. OPT2 is the sum over pairs of the final min W, all 0 at the start.

**Transitions.** "Stay": item stays, marker to the front. "Move": item to its old marker, then marker to the front. inc = growth of min W.

Request to the back item b (access cost 1 for this pair; 1 more if the pair is swapped):

| state | after stay | after move | inc |
|---|---|---|---|
| αd | βn | βn (no swap: m(b) is behind f) | 1 |
| αo | βn | βo, swapped | 1 |
| βo | γn | αo, swapped | 0 |
| βn | γn | αd, swapped | 0 |
| γn | γn | αd, swapped | 0 |

Check of the orders. d, stay or move: b remains behind f, m(b) goes to the front: m(b) m(f) f b = n. o, move: m(f) m(b) f b becomes m(b) m(f) b f; the front item is now b, whose marker comes first, so this is o. n, move: m(b) m(f) f b becomes m(b) b m(f) f = d. Every stay gives m(b) m(f) f b = n. Modes: the preference moves one step to b, and a swap exchanges α and γ and keeps β.

Request to the front item f (no cost for this pair, no swap, since f only moves forward):

| state | after stay | after move | inc |
|---|---|---|---|
| αd | αd | αd | 0 |
| αo | αo | αd | 0 |
| βo | αo | αd | 0 |
| βn | αo | αo | 0 |
| γn | βo | βo | 1 |

Check: n, stay: m(b) m(f) f b becomes m(f) m(b) f b = o. n, move: f goes to the place of m(f), behind m(b), so again m(f) m(b) f b = o. d: stays d. o: stay gives o; move gives m(f) f m(b) b = d.

The start state of every pair is αd, and the tables only lead to αd, αo, βo, βn, γn. So no other state occurs. In state n the mode is β or γ.

**Potential.** Φ = sum over pairs of Φ(αd) = 0, Φ(αo) = Φ(βn) = Φ(γn) = g = 1 + u, Φ(βo) = g + 1 + p.

**Request to f.** The change of Φ minus R·inc is ≤ 0 for both actions: αd: 0; αo: 0 or -g; βo: -(1+p) or less; βn: 0; γn: (1+p) - R < 0.

**Request to b.** Let S(s) and M(s) be pair cost + change of Φ - R·inc for stay and move in state s.

| state | S | M |
|---|---|---|
| αd | 1 + g - R = 0 | 0 |
| αo | 1 - R | 2 + (1+p) - R = 3 + p - R |
| βo | 1 + g - (g+1+p) = -p | 2 + g - (g+1+p) = 1 - p |
| βn, γn | 1 | 2 - g = 1 - u |

Then q·S + p·M ≤ 0 in every state:

- αd: 0.
- αo: q + 3p + p² - R = (1+p)² - R, and (1+p)² = R = 2 + 1/p because p(1+p)² - 2p - 1 = p³ + 2p² - p - 1 = 0. So the value is 0.
- βo: -pq + p(1-p) = 0.
- βn, γn: q + p(1-u) = q + p - 1 = 0.

**Choice of the rule.** Summing over the items in front of x, with N, A, B as above (items in state d contribute 0 to both): the sum for stay minus the sum for move is N·u - A·(2+p) - B. The rule moves exactly if this is ≥ 0, so it takes the smaller of the two sums, and the smaller one is at most q·(sum S) + p·(sum M) ≤ 0.

Hence in every step cost + ΔΦ ≤ R·(increase of the sum of the pair optima). Φ = 0 at the start and Φ ≥ 0 always. Summing over all steps gives cost ≤ R·OPT2. ∎

## The rule with two markers

Every item z has two markers m1(z), m2(z), at the start directly in front of z, and a bit, at the start 1. On a request to z one of the three actions listed for its bit is chosen. "To i" means that z moves to the old place of m_i. In all six actions m1(z) goes to the front of the list. Objects of one item at the same place may be in any order.

| bit | item | new m2 | new bit | weight |
|---|---|---|---|---|
| 0 | stays | old m1 | 1 | 0.1602 |
| 0 | to 1 | old m1 | 0 | 0.7506 |
| 0 | to 2 | old m1 | 1 | 0.0892 |
| 1 | to 1 | front | 0 | 0.0779 |
| 1 | to 1 | old m1 | 0 | 0.7753 |
| 1 | to 2 | front | 0 | 0.1468 |

The file `sim/two_markers.json` gives a potential Φ(s) ≥ 0, a multiple of 1/10000, for each of 49 pair states s. The rule takes the action with the least number of swaps plus sum of the new potentials over all pairs. The weights are used only in the proof.

**Proof of Theorem 2.** The state of a pair consists of the order of the six objects of its two items, without the order among neighbouring objects of the same item, the preference of the pair and both bits. The item of the first object is called 0, the other 1.

1. A request to a third item does not change the state.
2. A request to z puts every object of z at the front or at an old place of an object of z. So the new state, the cost of the pair (1 if the other item is in front, 1 more for a swap) and the growth inc of the pair optimum depend only on the old state and the action. From the start, 49 states can be reached.
3. For each of the 49 states and each of the two items as the requested one, the weighted mean of cost + Φ(new state) over the three actions is at most Φ(old state) + 3.2297·inc. These are the 98 inequalities.
4. The weights depend only on the bit of the requested item. So the inequalities add up over all other items, and the best action is at most the weighted mean.
5. The start state has Φ = 0. Summing over all requests gives cost ≤ 3.2297·OPT2 ≤ 3.2297·OPT. ∎

## Files

- `sim/marker_rule.py` builds the pair table of Theorem 1 from the moves, checks every inequality in exact arithmetic in the field of u, and plays the rule on lists of up to 20 items.
- `sim/two_markers.py` finds the 49 pair states of Theorem 2, checks the 98 inequalities with exact fractions, and plays the rule on lists of up to 12 items. `sim/two_markers.json` holds the potential.

## Lean

The folder `lean/` proves Theorems 1 and 2 in Lean 4 with Mathlib, for every finite set of items, every starting list and every request sequence. No result is assumed, and the proofs use only the standard axioms (`axioms.txt`).

- `ListUpdate/Model.lean`: lists as orders of the items, the cost of an online algorithm, which sees only the requests made so far, and the cost of an offline plan, which may use any lists.
- `ListUpdate/Pair.lean`: the preference of a pair, the bound of the pair optima by the cost of any offline plan (`lag_move`, `lag_serve`), and for the marker rule the states of a pair, their potential and the inequalities for the two actions "stay" and "move".
- `ListUpdate/Main.lean`: the marker rule and the sum over all pairs. `listUpdate_main` is Theorem 1, `listUpdate_full` is the version in which a request at position l costs l, and `ratio_lt` is the bound 2 + 2cos(2π/7) < 3.24698.
- `ListUpdate/TwoPair.lean`: the pair states of the rule with two markers as a table of 98 rows (49 states, each in both orders of the items) with their potentials. `next_ok` shows that a request never leaves the table, and `ineq_ok` is the list of the 98 inequalities, evaluated by the kernel of Lean.
- `ListUpdate/TwoMain.lean`: the rule with two markers, `rule2`, and the sum over all pairs. `listUpdate_two` is Theorem 2, and `listUpdate_two_full` is the version in which a request at position l costs l.
- `ListUpdate/Fidelity.lean`: two checks that the model has content. `swaps_isLeast` shows that the swap cost between two lists is the least number of swaps of neighbouring items that lead from one to the other. `two_le_ratio` shows that on any list with at least two items no online algorithm has a ratio below 2, so the bounds are not met for trivial reasons.

## Scope

Theorems 1 and 2 are proved above and in Lean. Theorem 3 has a written proof in `LIMITS.md`, which is not formalized; it limits the method and not the best possible ratio. The lower bound 3 is cited from [2] and is not part of the Lean files. The gap between 3 and 3.2297 is open.

## References

1. M. Basiak, M. Bienkowski, M. Böhm, M. Chrobak, Ł. Jeż, J. Sgall, A. Tatarczuk. A 3.3904-competitive online algorithm for list update with uniform costs. ESA 2025, LIPIcs 351, 76. arXiv:2503.17264.
2. N. Reingold, J. Westbrook, D. D. Sleator. Randomized competitive algorithms for the list update problem. Algorithmica 11(1):15-32, 1994.
