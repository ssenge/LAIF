# Placing an unwanted facility on a segment by a truthful rule: a better lower bound

## Problem
Agents sit at points of the segment [0,1] and report their positions. A rule, which may use random choices, then places one unwanted facility on the segment. Every agent wants the expected distance to it to be large.
The rule is *truthful in expectation* if no agent can raise their expected distance by a false report. Its ratio is the largest possible value of (best total distance) / (expected total distance under the rule).
How small can the ratio of a truthful rule be?

## Previous best
- Upper bound 1.47359 and lower bound 105/88 = 1.19318 [1].
- Before that, upper bound 3/2 [2] and lower bound 2/sqrt(3) = 1.1547 [3].

## Result
1. For two agents, every rule that is truthful in expectation has ratio at least 1 + max_{0<y<1} (1-y)^2 / (2 ln(1/y)) = 1.20363...
2. The same bound holds for every even number of agents. For odd n the excess over 1 is multiplied by 1 - 1/n. So no family of truthful rules, one for each n, has a common ratio below 1.20363...

The bound also covers universally truthful, deterministic and group-strategyproof rules, since these are truthful in expectation. The rule need not treat agents alike or be symmetric.

## Idea of the proof
Fix 0 < q < 1 and an integer N >= 2. For integers i, j >= 0 put one agent at q^i/2 and the other at 1 - q^j/2. The expected distance to the facility is a convex function of the point, and its values at 0 and 1 add up to 1. Each position is an average of an end point and the next position
towards the middle, so convexity and truthfulness bound the welfare (expected total distance) of one profile (pair of positions) using two neighbouring profiles. In the middle the expected distance is at most 1/2. By induction the average welfare over the
profiles with i + j = N is at most 1, while the average optimum is larger. A fine grid gives the formula. With more agents, two blocks move together.

## Scope and limits
- The upper bound 1.47359 is unchanged, and the exact constant is open, also for two agents.
- For odd n the bound is slightly weaker, 1 + 0.2036 (1 - 1/n), for example 1.1357 for n = 3; it exceeds 105/88 for odd n >= 21.
- A finite case, q = 23/25 and N = 30, gives 1.19494, already above 105/88; it was confirmed in exact arithmetic (sim/check_bound.py). The proof does not need this check.
- Of [1] the model, the lower bound with its proof and the conclusion were read, not the whole proof of the upper bound. [2] and the journal version [3] were not read; for [3] the preprint arXiv 1412.3414 was read in part.
- To our knowledge the results are new. Not peer reviewed.

## Files
- PROOF.md: complete proofs.
- sim/check_bound.py: exact check of the finite case, and the constants (Python standard library only).

## References
[1] Improved randomized approximations for strategic obnoxious facility location. ISAAC 2026 (LIPIcs 399). arXiv 2609.07261 (version 1: Theorem 1 upper bound, Theorem 2 lower bound).
[2] Strategy-proof approximation mechanisms for an obnoxious facility game on networks. Theoretical Computer Science 497, 154-163, 2013 (upper bound 3/2, as cited in [1]).
[3] Strategic facility location problems with linear single-dipped and single-peaked preferences. Autonomous Agents and Multi-Agent Systems 34(2):49, 2020 (lower bound 2/sqrt(3), as cited in [1]).
