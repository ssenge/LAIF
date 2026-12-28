# List update with swap cost d: better deterministic algorithms

*28 December 2026*

**Problem.** A list of n items receives requests one after the other. A request to the item at position l costs l, and swapping two neighbouring items costs d, also for the requested item (the P^d model). An online algorithm decides after each request how to rearrange the list. How close can its cost stay to the cost OPT of an optimal plan that knows all requests in advance? In [2] a deterministic algorithm with ratio 5 for all d is mentioned, and it is asked for a better deterministic upper bound. No deterministic algorithm has a ratio below 3 for any d [2]. For d = 1 see [list-update-uniform-swaps](../list-update-uniform-swaps/).

## Results

"Ratio R" means: for every list length n there is a deterministic online algorithm with cost at most R·OPT + B on every request sequence, where B depends only on n and d.

**Theorem 1.** For 2 ≤ d ≤ 12 the following ratios are reached.

| d | ratio | exact value | previous best bound (implied by [1, Theorem 19]) | ratio of Counter on two items (computed) |
|---|---|---|---|---|
| 2 | 3.4285 | 6857/2000 | 5 | 4.00 |
| 3 | 3.5329 | 35329/10000 | 5 | 4.00 |
| 4 | 3.6775 | 1471/400 | 4.6667 | 4.20 |
| 5 | 3.6926 | 18463/5000 | 4.6 | 4.34 |
| 6 | 3.6889 | 36889/10000 | 4.6667 | 4.40 |
| 7 | 3.7245 | 7449/2000 | 4.7143 | 4.34 |
| 8 | 3.7639 | 37639/10000 | 4.6667 | 4.34 |
| 9 | 3.7892 | 9473/2500 | 4.5715 | 4.40 |
| 10 | 3.8181 | 38181/10000 | 4.6 | 4.46 |
| 11 | 3.8388 | 9597/2500 | 4.6364 | 4.45 |
| 12 | 3.8530 | 3853/1000 | 4.6667 | 4.40 |

**Theorem 2.** One rule covers all integers d ≥ 12.

| valid for | ratio | previous best bound for d to infinity [1] |
|---|---|---|
| all d ≥ 12 | 4.193 + 1.708/d | (5+√17)/2 = 4.5616 |
| all d ≥ 24 | 4.108 + 2.447/d | same |
| all d ≥ 48 | 4.066 + 3.579/d | same |

Together: for every integer d ≥ 2 the ratio is at most 4.3244.

In [1, Theorem 19] it is shown that the deterministic algorithm Counter with parameter l has ratio at most max{3+2l/d, 2+2d/l}. The column in Theorem 1 gives the least value over all integers l ≥ 1, rounded up to four decimals. The last column there is the largest ratio of Counter on two items with its best parameter, computed numerically by `sim/counter.py` and rounded; it is lower than the bound in the theorem. For d = 16 and 24 this computed value is 4.47 and 4.52.

## The idea

Every item remembers one place in the list and one of up to six marks. For a single pair of items there is a randomized rule whose probabilities depend only on the mark of the requested item. Its expected cost for the pair, plus the change of a potential, is at most R times the growth of the pair's optimum. Since the probabilities are the same for all pairs with the requested item, the best single action does at least as well for the whole list, and the algorithm becomes deterministic. For large d, time is scaled so that d requests are one unit; the potential becomes a piecewise linear function, and the step back to integer d costs an explicit term of order 1/d.

## Proofs

- [`PAIRS_TO_LISTS.md`](PAIRS_TO_LISTS.md): from the inequality for one pair to a deterministic algorithm for the whole list. Theorem 1 follows with the exact rational certificates `sim/cert_<d>.json` (324 to 10800 inequalities each, compressed with gzip for d ≥ 5).
- [`LARGE_D.md`](LARGE_D.md): Theorem 2, with the exact rational certificates `sim/pl6_12.json`, `pl6_24.json`, `pl6_48.json`.
- `sim/check_cert.py cert_*.json*` and `sim/check_pl.py pl6_<N>.json [d ...]` check all inequalities with exact fractions; both use only the standard library.

## Scope

Covered are integer d, a fixed set of items, and the same initial list for both sides. The additive constant grows with n and d. The algorithm moves items after an access. The theorems also hold in the variant in which exchanges are made after a request is seen and before it is served: moves made after one access can be made just before the next, and the offline optimum is the same up to an additive constant. The ratios are not claimed to be optimal. The proofs are not formalized. To our knowledge the results are new.

## References

1. S. Albers, J. Westbrook. Self-organizing data structures. In: Online Algorithms: The State of the Art, LNCS 1442, Springer, 1998.
2. N. Reingold, J. Westbrook, D. D. Sleator. Randomized competitive algorithms for the list update problem. Algorithmica 11(1):15-32, 1994.
