# List update with swap cost d: better deterministic algorithms

*28 December 2026*

**Problem.** A list of n items receives requests one after the other. A request to the item at position l costs l, and swapping two neighbouring items costs d, also for the requested item (the P^d model). An online algorithm decides after each request how to rearrange the list. How close can its cost stay to the cost OPT of an optimal plan that knows all requests in advance? In [2] a deterministic algorithm with ratio 5 for all d is mentioned, and it is asked for a better deterministic upper bound. No deterministic algorithm has a ratio below 3 for any d [2]. For d = 1 see [list-update-uniform-swaps](../list-update-uniform-swaps/).

## Results

"Ratio R" means: for every list length n there is a deterministic online algorithm with cost at most R·OPT + B on every request sequence, where B depends only on n and d.

**Theorem 1.** For these d the following ratios are reached.

| d | ratio | exact value | previous best bound (implied by [1, Theorem 19]) | ratio of Counter on two items (computed) |
|---|---|---|---|---|
| 2 | 3.4285 | 6857/2000 | 5 | 4.00 |
| 3 | 3.5329 | 35329/10000 | 5 | 4.00 |
| 4 | 3.6775 | 1471/400 | 4.6667 | 4.20 |
| 6 | 3.8639 | 38639/10000 | 4.6667 | 4.40 |
| 8 | 3.9559 | 39559/10000 | 4.6667 | 4.34 |
| 12 | 4.2429 | 42429/10000 | 4.6667 | 4.40 |

**Theorem 2.** One rule covers all integers d ≥ 12.

| valid for | ratio | previous best bound for d to infinity [1] |
|---|---|---|
| all d ≥ 12 | 4.369 + 0.550/d | (5+√17)/2 = 4.5616 |
| all d ≥ 24 | 4.286 + 0.862/d | same |
| all d ≥ 48 | 4.245 + 1.251/d | same |
| all d ≥ 96 | 4.224 + 1.732/d | same |

In [1, Theorem 19] it is shown that the deterministic algorithm Counter with parameter l has ratio at most max{3+2l/d, 2+2d/l}. The column in Theorem 1 gives the least value over all integers l ≥ 1. The last column there is the largest ratio of Counter on two items with its best parameter, computed numerically by `sim/counter.py` and rounded; it is lower than the bound in the theorem. For d = 16 and 24 this computed value is 4.47 and 4.52.

## The idea

Every item remembers one place in the list and one of two or three marks. For a single pair of items there is a randomized rule whose probabilities depend only on the mark of the requested item. Its expected cost for the pair, plus the change of a potential, is at most R times the growth of the pair's optimum. Since the probabilities are the same for all pairs with the requested item, the best single action does at least as well for the whole list, and the algorithm becomes deterministic. For large d, time is scaled so that d requests are one unit; the potential becomes a piecewise linear function, and the step back to integer d costs an explicit term of order 1/d.

## Proofs

- [`PAIRS_TO_LISTS.md`](PAIRS_TO_LISTS.md): from the inequality for one pair to a deterministic algorithm for the whole list. Theorem 1 follows with the exact rational certificates `sim/cert_<d>.json` (324 to 1836 inequalities each).
- [`LARGE_D.md`](LARGE_D.md): Theorem 2, with the exact rational certificates `sim/pl_12.json`, `pl_24.json`, `pl_48.json`, `pl_96.json`.
- `sim/check_cert.py cert_*.json` and `sim/check_pl.py pl_<N>.json [d ...]` check all inequalities with exact fractions; both use only the standard library.

## Scope

Covered are integer d, a fixed set of items, and the same initial list for both sides. The additive constant grows with n and d. The algorithm moves items after an access. The theorems also hold in the variant in which exchanges are made after a request is seen and before it is served: moves made after one access can be made just before the next, and the offline optimum is the same up to an additive constant. For d = 5, 7, 9, 10 and 11 no ratio is stated. The ratios are not claimed to be optimal. The proofs are not formalized. To our knowledge the results are new.

## References

1. S. Albers, J. Westbrook. Self-organizing data structures. In: Online Algorithms: The State of the Art, LNCS 1442, Springer, 1998.
2. N. Reingold, J. Westbrook, D. D. Sleator. Randomized competitive algorithms for the list update problem. Algorithmica 11(1):15-32, 1994.
