# Online bin packing with dispatch deadlines, two deadline values: the ratio lies in [7/4, 17/9]

Posted 2026-12-26.

## Result

| Question | Result | Status |
|---|---|---|
| Deterministic competitive ratio of online bin packing with dispatch deadlines when the deadlines take only two values (the question left open in [1]) | between 7/4 and 17/9; First-Fit has ratio exactly 2 | lower bound: Empirical.exhaustive (explicit adversary tree, checked in exact arithmetic); upper bound and First-Fit: Proof.paper |

For comparison, in the general problem the ratio of First-Fit is exactly 16/7 and no deterministic algorithm is below 11/5 [1]; the optimal general ratio is reported to be 16/7 in [2].
Scope. Absolute competitive ratio, two deadline values d₁ < d₂, deterministic algorithms. The exact value (7/4 versus 17/9), the case of tight deadlines and randomized
algorithms are not treated.

## Model

As in [1]: items arrive over time with a size in (0, 1] and a dispatch deadline; an item is assigned on arrival to an undispatched bin of capacity 1; every bin must be dispatched
no later than the earliest deadline of its items, and after dispatch it cannot be used; the objective is the number of bins. The ratio is absolute: bins used by the algorithm divided by the optimum.
With two deadline values d₁ < d₂ there are three kinds of items: E (deadline d₁), L (arrives by d₁, deadline d₂) and P (arrives after d₁, deadline d₂).
An E item and a P item cannot share a bin (the bin must be dispatched by d₁, before P arrives); all other pairs can. If all intervals meet, the problem is classical bin packing.

## Lower bound 7/4

Take ε = 1/1000, δ = 1/100 and the unit u = (1 − δ)/14.

1. At the first arrival time: an E item of size ε, an L item of size δ (if the algorithm puts it into another bin than the first E item the ratio is already 2 against 1), then an E item of size 1 − ε, which needs a new bin. Both bins
   are dispatched at d₁; the optimum packs both E items into one bin and has δ left. (If L is placed separately: ratio 2.)
2. At the second arrival time, in units of u: eleven items of size 1, which must share one bin (otherwise 4 bins against 2), then two items of size 4.
   - If both 4s are in one bin: release 7, 8, 8; the algorithm uses 7 bins against an optimum of 4 ({8,4,1,1}, {8,4,1,1}, {7,1,...,1} and the E bin).
   - If the 4s are in different bins: release a 1. If it opens a new bin, 6 bins against 3; otherwise release 11, 11 and the algorithm uses 7 bins against 4 ({11,1,1,1} twice, {4,4,1,...,1} and the E bin).
`sim/check_lower_bound_tree.py` and `sim/check_tree_and_algorithm.py` check the whole tree with exact fractions: every algorithm response including voluntary new bins, the optimum of every leaf by exact search with the conflict rule.
The tree has 16 leaves and the minimum ratio over all leaves is exactly 7/4.

## An algorithm with at most 2·OPT − 1 bins

Let c₁, ..., c_K be the bins that contain an E item, in the order they are opened, and call the other bins L-bins. E: First-Fit over the E-bins; if there is none yet, First-Fit over the L-bins (the bin
becomes c₁); else a new bin. L: First-Fit over the L-bins; else First-Fit over the E-bins but not c_K when K is even; else a new bin. P: First-Fit over the open bins (all are L-bins).
While only one deadline value has appeared the algorithm is plain First-Fit under either labelling, and the second value reveals the labels before they matter, so it is online.

Facts. (1) Any two E-bins have total load above 1, and so have any two L-bins. (2) While K = 2i the bin c₂ᵢ holds only E items, so the E volume of c₂ᵢ plus the opener of c₂ᵢ₊₁ exceeds 1. (3) Every L-bin opened before d₁ has
load plus the load of c₁ above 1 once K ≥ 1.

Let n = OPT and V the total volume, so V ≤ n. If the number K + m of bins is at least 2n, then by (1) the volume exceeds (K + m)/2 unless K = 1 with m odd, or m = 1 with K odd; so these are the only cases to exclude.
(a) Some L-bin l was opened before d₁: for K = 1, c₁ + l > 1 and the remaining m − 1 (even) bins pairwise exceed 1, so V > n; for K ≥ 3 odd and m = 1, c₁ + l > 1 and the other K − 1 E-bins pairwise exceed 1, so V > n. Contradiction.
(b) All L-bins were opened after d₁, so they hold only P items (and L items that did not fit). In an optimum packing the bin of an E item has no P item and the bin of a P item no E item. For K = 1, m = 2n − 1: the P volume exceeds n − 1/2 but is at most n − 1.
For m = 1, K = 2n − 1: the E volume is at most n − 1, but (2) for i = 1, ..., n − 1 gives more than n − 1. For K = m = 1 the optimum has n ≥ 2. Contradiction. So the algorithm uses at most 2n − 1 bins.

## The bound 17/9

The E-bins and the L-bins are each a First-Fit packing of their own items. For First-Fit with the classical weights w(a) = 6a/5 + v(a), where v = 0 on (0, 1/6], v(a) = (3/5)(a − 1/6) on (1/6, 1/3], v = 1/10 on (1/3, 1/2] and v = 2/5 above 1/2, every bin of an optimum packing has weight at most 1.7,
and First-Fit uses fewer than W + 1 bins, W the total weight. Proof of the second statement: bins with load at least 5/6 or a single item above 1/2 have weight at least 1. Consider the bins with at least two items and load in [2/3, 5/6) in the order they are opened: the next bin C has two items
larger than 1 minus the load of the previous bin B, so (6/5)·load(B) + v(C) ≥ 1; only the last bin of the chain can lose, by at most 1 − (6/5)·load. Exceptions: at most one single item of size at most 1/2 and at most one bin with at least two items and load below 2/3; if both exist their loads
sum to more than 1 and the total loss is below 0.8 plus the chain loss at most 0.2; with one exception of load z the other bins have load above 1 − z, and checking z ≤ 1/6, 1/6 < z ≤ 1/3 and z > 1/3 gives a loss below 1; with no exception the loss is at most 0.2. So the algorithm uses fewer than 1.7n + 2 bins
and at most min(2n − 1, 1.7n + 2) bins, whose ratio is at most 17/9 (largest at n = 9).

## First-Fit has ratio exactly 2

Example (sizes in 1/300): E 60, L 145, E 120, L 96, E 120, P 59 gives 4 bins for First-Fit against an optimum of 2. Upper bound: within each class pairwise loads exceed 1, so the volume exceeds (K + m)/2 unless K = 1 with m odd or m = 1 with K odd; in these cases the count is at most 2V + 1 with K + m even, hence at most 2·OPT.

## Checks

`sim/check_tree_and_algorithm.py` also tests the algorithm exhaustively on small grids (capacity 3 and 4, optimum up to 3) and on random instances including planted full packings: no instance uses more than 2·OPT − 1 bins (the worst
bins by optimum: 1, 3, 5, 6, 7, 8, ...). An independent program tested about 26 million further instances (exhaustive on small grids, random, planted full packings) with no violation.

## References

[1] Online bin packing with dispatch deadlines, ISAAC 2026 (arXiv:2611.08792): contains the question for two deadline values and for tight deadlines.
[2] Optimal rules for online bin packing with dispatch deadlines, preprint, Dec 2026 (hexagonmath 2612.03502).
