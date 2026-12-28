# List update with swap cost d: better deterministic algorithms

*28 December 2026*

**Problem.** A list of n items receives requests one after the other. A request to the item at position l costs l, and swapping two neighbouring items costs d, also for the requested item (the P^d model). An online algorithm decides after each request how to rearrange the list. How close can its cost stay to the cost OPT of an optimal plan that knows all requests in advance? In [2] a deterministic algorithm with ratio 5 for all d is mentioned, and it is asked for a better deterministic upper bound. No deterministic algorithm has a ratio below 3 for any d [2]. For d = 1 see [list-update-uniform-swaps](../list-update-uniform-swaps/).

## Results

"Ratio R" means: for every list length n there is a deterministic online algorithm with cost at most R·OPT + B on every request sequence, where B depends only on n and d.

**Theorem 1.** For 2 ≤ d ≤ 14 the following ratios are reached.

| d | ratio | exact value | previous best bound (implied by [1, Theorem 19]) | ratio of Counter on two items (computed) |
|---|---|---|---|---|
| 2 | 3.3721 | 33721/10000 | 5 | 4.00 |
| 3 | 3.4631 | 34631/10000 | 5 | 4.00 |
| 4 | 3.5037 | 35037/10000 | 4.6667 | 4.20 |
| 5 | 3.5106 | 17553/5000 | 4.6 | 4.34 |
| 6 | 3.5610 | 3561/1000 | 4.6667 | 4.40 |
| 7 | 3.6181 | 36181/10000 | 4.7143 | 4.34 |
| 8 | 3.6609 | 36609/10000 | 4.6667 | 4.34 |
| 9 | 3.6942 | 18471/5000 | 4.5715 | 4.40 |
| 10 | 3.7194 | 18597/5000 | 4.6 | 4.46 |
| 11 | 3.7405 | 7481/2000 | 4.6364 | 4.45 |
| 12 | 3.7565 | 7513/2000 | 4.6667 | 4.40 |
| 13 | 3.7710 | 3771/1000 | 4.6 | 4.44 |
| 14 | 3.7831 | 37831/10000 | 4.5715 | 4.47 |

**Theorem 2.** One rule covers all integers d ≥ 13.

| d | ratio | previous best bound for d to infinity [1] |
|---|---|---|
| every d ≥ 13 | 3.8111 + 1.5883/d | (5+√17)/2 = 4.5616 |
| every d ≥ 13 divisible by 8 | 3.8111 | same |

Together: for every integer d ≥ 2 the ratio is at most 3.9170, which is the bound of Theorem 2 for d = 15. The values in the table are rounded up; the exact constants are 3.81107 and 1.58821. In Theorem 2 no additive constant is needed (B = 0).

In [1, Theorem 19] it is shown that the deterministic algorithm Counter with parameter l has ratio at most max{3+2l/d, 2+2d/l}. The column "previous best bound" in Theorem 1 gives the least value over all integers l ≥ 1, rounded up to four decimals. The last column there is the largest ratio of Counter on two items with its best parameter, computed numerically by `sim/counter.py` (which needs numpy) and rounded up; it is lower than the bound of [1, Theorem 19] and higher than the ratio in Theorem 1. For d = 16 and 24 this computed value is about 4.47 and 4.52.

## The idea

For a single pair of items there is a randomized rule whose probabilities depend only on what the requested item remembers. Its expected cost for the pair, plus the change of a potential, is at most R times the growth of the pair's optimum. Since the probabilities are the same for all pairs with the requested item, the best single action does at least as well for the whole list, and the algorithm becomes deterministic.

In Theorem 1 every item remembers two places in the list and one of up to six marks. In Theorem 2 it remembers one place and the number of its own recent requests. After about 0.5d requests the item marks the front of the list, it may renew the mark later, and after about 1.5d to 1.6d requests it jumps to the mark or to the front. Time is scaled so that d requests are one unit; the potential is then piecewise linear, and one certificate covers all large d.

## Proofs

- [`PAIRS_TO_LISTS.md`](PAIRS_TO_LISTS.md): from the inequality for one pair to a deterministic algorithm for the whole list. Theorem 1 follows with the exact rational certificates `sim/cert_<d>.json.gz` (3048 to 41760 inequalities each, compressed with gzip).
- [`LARGE_D.md`](LARGE_D.md): the rule for d ≥ 13 and the proof of Theorem 2, with the certificates `sim/timer_0.json` and `sim/timer_13.json`.
- In the folder `sim`, `python3 check_cert.py cert_*.json.gz` checks all inequalities for Theorem 1 with exact fractions, and `python3 check_timer.py timer_0.json timer_13.json` those for Theorem 2 in integers. `python3 sim_timer.py <d> <n> <steps> <seed>` plays the rule of Theorem 2 on lists. These three use only the standard library.

## Scope

Covered are integer d, a fixed set of items, and the same initial list for both sides. In Theorem 1 the additive constant grows with n and d. The algorithm moves items after an access. The theorems also hold in the variant in which exchanges are made after a request is seen and before it is served: moves made after one access can be made just before the next, and the offline optimum is the same. The ratios are not claimed to be optimal. The proofs are not formalized. To our knowledge the results are new.

## References

1. S. Albers, J. Westbrook. Self-organizing data structures. In: Online Algorithms: The State of the Art, LNCS 1442, Springer, 1998.
2. N. Reingold, J. Westbrook, D. D. Sleator. Randomized competitive algorithms for the list update problem. Algorithmica 11(1):15-32, 1994.
