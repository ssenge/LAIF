# One ordering for all cardinalities: new bounds for incremental submodular maximisation

Status: complete written proofs; the upper bound 1.359 is computer-assisted (a finite check in exact arithmetic). Not peer reviewed. To our knowledge the results are new.

## Problem
Let f be a monotone submodular set function on a finite ground set with f(empty) = 0, and let OPT(k) be the largest value of a set with k elements.
Order the ground set once; the first k elements serve as the solution for cardinality k. The ordering is rho-competitive if OPT(k) <= rho * f(first k elements) for every k.
Orderings are deterministic, and running time does not matter. What is the smallest rho that is possible for every f?

## Previous best
The greedy ordering gives e/(e-1) = 1.582 [2]. The best published bounds are 1.25 from below and 1.3729 from above [1, Theorems 1.1 and 1.2]; closing this gap is stated there as open.

## Result
| | previous | here |
|---|---|---|
| lower bound | 5/4 = 1.25 | 9/7 = 1.2857 (Theorem 1), 1.28996 (Theorem 2) |
| upper bound | 1.3729 | 1.359 (Theorem 4, computer-assisted) |

1. **Lower bound, integer example.** There is a coverage function on 14 sets and 180 points for which every ordering has ratio at least 9/7. The proof is a one-page case check with integers.
2. **Lower bound, weighted.** With weights on the points of the same 14 sets the bound becomes 1/r = 1.28996..., where r = 0.7752... is the largest root of 36 r^3 - 20 r^2 - 10 r + 3 = 0.
3. **Upper bound (computer-assisted).** An ordering rule, the *tangent rule*, is 1.359-competitive for every monotone submodular f with f(empty) = 0.
4. **Few cardinalities.** If only two cardinalities count, the best possible ratio is exactly 5/4 (Theorem 5). For three cardinalities it lies between 1.28996 and 1.3 (Theorem 6).
   So a lower bound above 1.3 needs an instance in which at least four cardinalities matter.

## Idea of the proof
- *Lower bound.* One set, four sets and nine sets form three groups. Each group is the best choice for its own size (1, 4 and 9), and the groups overlap like layers, rows and columns of a box.
  Such chains of groups are used in [1] against one particular rule, here against every ordering. An ordering with a better ratio must start with the single set, must then have three of the four sets, and is then too late for the nine.
- *Upper bound.* The rule of [1] works in phases and heads for the target with the steepest growth. The tangent rule heads for the largest target whose growth is just enough:
  it draws the tangent from the current point to the curve OPT/rho, with slope s, and takes the largest cardinality k whose optimum is worth at least s per element on top of the current value. Phases become longer, so less is wasted on earlier targets.
  The analysis follows two numbers, the overhead of finished phases and the slope of the last line, and reduces the statement to two inequalities for an unknown function of one variable. A step function with 3000 rational values satisfies both.
- *Few cardinalities.* Two (Theorem 5) or four (Theorem 6) explicit orderings are compared; if all of them fail, the inequalities contradict each other.

## Scope and limits
- To our knowledge the results are new. Not peer reviewed.
- Proved by hand: Theorem 1 (9/7), Theorem 2 (1.28996), Theorem 3 (the reduction for the upper bound), Theorem 5 (5/4 for two cardinalities) and Theorem 6 (three cardinalities).
- Computer-assisted: only Theorem 4 (1.359). It needs 3000 conditions of one kind and 9,000,000 of a second kind. sim/cert.py checks them with exact fractions, with square roots replaced by rational bounds on the safe side; sim/table.py checks them in integers without square roots.
- The gap between 1.28996 and 1.359 stays open, and so does the exact value for three cardinalities. This analysis of the tangent rule ends near 1.358 (numerical).
- The upper bound is about the existence of a good ordering; the rule given here uses optimal sets for every cardinality.
- Randomised orderings are not treated.
- [2] is cited as the standard reference for the greedy bound; it was not read for this work.
- Small numerical searches over longer chains of groups found nothing better than Theorem 2. This is weak evidence: some runs even missed the known best instance.

## Files
- PROOF.md: all proofs.
- sim/cert.py: builds tables for Theorem 4 and checks them in exact fractions. sim/cert_1359_1000_3000.json: the table for 1.359. sim/cert_34_25_1000.json: a smaller table for 1.36.
- sim/table.py: second check of the table for 1.359, in integers (part of the support of Theorem 4), and a floating-point test of the reduction.
- sim/orders.py: goes through all orderings of the 14 sets of Theorems 1 and 2. On these instances the bounds are attained: 9/7 exactly, and 1.28997 (rounded) for a rational value close to r.
- sim/chain.cpp: numerical search over chains of groups; no proof uses it.

## References
[1] Incremental Submodular Maximization: Better Than Greedy. ESA 2026, LIPIcs 388, article 134. arXiv 2606.28558.
[2] An analysis of approximations for maximizing submodular set functions. Mathematical Programming 14 (1978) 265-294.
