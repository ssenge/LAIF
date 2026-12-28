# Buying under a budget: a lower bound of 2.521 and an upper bound of 2.98 for deterministic truthful mechanisms

Status: complete written proofs. Not peer reviewed. To our knowledge the results are new.

## Problem
A buyer with a fixed budget wants to buy from n sellers. Seller i has a known value v_i and a private cost c_i. A mechanism asks for the costs, picks the sellers and pays them.
It must be truthful (no seller gains by misreporting), no truthful seller may lose money, and all payments together must stay within the budget. The mechanisms here are deterministic, and the value of a set is the sum of the values.
The ratio compares the best set the buyer could afford if the costs were known (an integral knapsack optimum) with the value that is bought, in the worst case. How small can it be?

## Previous best
- A mechanism with ratio 3 [2, Theorem 2]. Its analysis compares with the fractional knapsack optimum, and against that stronger benchmark 3 cannot be improved [2, Theorem 3].
- No mechanism has a ratio below 1 + sqrt 2 = 2.4142..., already with three sellers [1, Theorem 4.1].
- For the integral optimum the exact value is named as open, "somewhere between" the two numbers [2, Section 6].

## Result
Below, t = 1.52137... is the real root of t^3 = t + 2.
1. **Lower bound** (Theorem 3). With four or more sellers no mechanism has a ratio below 1 + t = 2.52137... for all values. The hard values are t, t^2 - 1, 1, 1; further sellers are unaffordable. So three sellers are not the worst case.
2. **Upper bound** (Theorem 1). For every number of sellers and all values there is a mechanism with ratio at most 2.98. So the integral and the fractional benchmark have different exact values.
3. **Four sellers** (Theorem 4). The best possible ratio over all values is exactly 1 + t = 2.52137...: one of four explicit mechanisms always reaches it.
4. **Three sellers** (Theorem 2). The best possible ratio over all values is exactly 1 + sqrt 2. For values a >= b >= g an explicit mechanism reaches min{ max(1 + (b+g)/a, 1 + g/b), 1 + a/b }, and this is exact for values (a, 1, 1) with a >= 1.

Together: the best ratio over all instances lies between 2.52137... and 2.98 (before: between 2.4142... and 3).

## Idea of the proof
- *Lower bound.* For the values above, a ratio below 1 + t forces at least two winners in many cost profiles. Take a first seller of cost 1 - d and one small seller of cost d.
  With the other two costs fixed, the first seller can win for at most one such d, since otherwise the payments exceed the budget. So the second seller must win there at a high cost (or both small sellers win, which is possible in only one of two symmetric positions).
  This shuts out one small seller elsewhere and forces the sellers 2 and 3 to win at two profiles. At a third profile, with both costs lowered, both then win with thresholds that add up to at least 1.1 times the budget. The proof is one page and uses fixed numbers as costs.
- *Upper bound.* The known mechanism removes sellers in the order of value per cost and then makes offers to the remaining set S. Its ratio is 3 also against the integral optimum: for a small s > 0, values (1, 1, 1, 3 - s) and costs (0, 0, 0, 1)
  it keeps the first three sellers and buys two of them, value 2 against 6 - s. So a new mechanism is needed, not only a better analysis. With better offers to S one critical case remains: S is essentially two sellers of almost equal value whose price limits are both close to half of the budget.
  The new mechanism treats costs just above half of the budget as slightly larger during the removal step. Then the two critical sellers stay in S only if both cost at most half of the budget, and both can be bought.
  The change can hurt the comparison with the optimum only through a seller that costs more than half of the budget, and an affordable set contains at most one of those. This is the step where the integral optimum, not the fractional one, is used.
- *Four sellers, upper side.* Buy the most valuable seller at the full budget; or the cheaper one of the two most valuable at the cost of the other one, plus a small one; or the two cheapest of the three most valuable sellers,
  and if at most one of them costs at most half of the budget, the cheapest one at the second lowest cost and the fourth seller with the rest; or a rule with the fixed price of half the budget. The equation t^3 = t + 2 makes the conditions of these four mechanisms cover all values.
- *Three sellers, upper side.* Buy the cheaper one of the two most valuable sellers at the cost of the other one, and spend the rest of the budget on the third seller; or buy the most valuable affordable seller at the full budget, whichever is better for the given values.

## Scope and limits
- To our knowledge the results are new. Not peer reviewed.
- All four theorems are proved by hand; no computation is part of a proof.
- For five or more sellers the exact value remains open between 2.52137... and 2.98. The constant 2.98 is not optimised.
- For two, three and four sellers the exact values are 1 + t with t = 1, t^2 = 2 and t^3 = t + 2. We do not know how this continues.
- Values are additive and public; the statements are about deterministic mechanisms. For randomised ones the exact value 2 is stated in [2].
- Computations, as a check only: the mechanism of Theorem 1 was tested in exact arithmetic on 1,485,008 instances with 2 to 8 sellers, largest ratio 2.9783. For values close to those of the lower bound, tables with costs in steps of 1/6 give at least 2.5 and 2.507.
- [1] and [2] were read in the sections that matter here, not in full.

## Files
- PROOF.md: all proofs.
- sim/mech.py: exact implementation of the mechanism of Theorem 1, with a random test of ratio, monotonicity and payments (argument: seconds per process).
- sim/bf.py: solves small cost grids with a SAT solver (needs python-sat). It pointed to values close to those of the lower bound; no proof depends on it.

## References
[1] On the approximability of budget feasible mechanisms. SODA 2011. arXiv 1007.3801.
[2] Optimal budget-feasible mechanisms for additive valuations. EC 2019; ACM Transactions on Economics and Computation, 2020. arXiv 1902.04635.
