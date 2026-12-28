# Pursuit of an unknown gambler: trees worse than the star

## Problem
A gambler fixes a probability law on the n vertices of a connected graph and sits at an independent sample at every time step. A cop walks on the graph, one edge or no edge per step, without seeing anything and without knowing the law. The capture time counts the moves up to and including the capture. How large can the expected capture time be, over all connected graphs and all laws, if the cop plays (at random) as well as possible?

## Previous best
- If the law is known to the cop, the value is exactly n on every connected graph [1].
- If the law is unknown, the worst value is at least about 1.082 n (cycle, sharp there) [1, 3] and at most 1.95328 n [2]. These bounds are quoted as the best ones in 2019 [4, 5].
- The guess in [1], repeated in [2]: "The right bound is 3n/2, the star being the worst case." For the star, [1] gives a strategy that costs about 3n/2 against two particular laws.

## Result
1. *The star is not the worst case, and the conjectured value 3n/2 does not hold.* Take a centre with m legs of l vertices each, whose last vertex carries k leaves. For m -> infinity the value divided by n is at least 1.53608 for l = 3, k = 12, and at least 1.50992 for l = 2, k = 6 (computer-assisted). So 3n/2 is not an upper bound, and the star is not the worst graph.
2. *The star.* For large n its value divided by n lies between 1.44904 and 1.4654 (lower and upper limit; computer-assisted). By hand: it is at most 3n/2 + 3/2 for every n >= 6.
   Also by hand: at least (1+w) n - 3 for n >= 3, where w e^w = 1 - 1/e, so 1 + w = 1.41670...
3. *All connected graphs.* The value is at most 1.6684 n + O(1) (computer-assisted). Before: 1.95328 n.

## Idea of the proof
- The laws used against the cop mix "one random leaf" with "uniform on a random group of leaves". A cop who prepares for the first law visits every leaf briefly; against the second one longer stays are better. On trees with legs the cop also pays for the way to each group.
- Lower bounds: a price per step separates the game into independent small problems, one per leg or one per leaf. Each is a short dynamic programme that is checked in exact arithmetic.
- Upper bounds: if every leaf draws its own visiting schedule at random, the expected cost is a convex function of the law. So the worst laws are uniform ones, and one parameter remains.

## Scope and limits
- The computer-assisted numbers in results 1 and 2 are limits for large graphs. They and result 3 rest on certificates (sim/certs/) that are checked by short programmes in exact rational or interval arithmetic: sim/tree_check.py (result 1), sim/star_check.py (star, lower bound), sim/ub_check.py (star, upper bound, and result 3). sim/ub_cross.py is a floating-point cross-check.
- The worst graph and the exact constant are open: the gap for all graphs is now 1.53608 to 1.6684. The exact constant of the star is open as well.
- The lower bounds hold also if the start of the cop is prescribed; the upper bounds then grow by at most 1.
- The doctoral thesis [3] could not be consulted; its results are quoted from [1]. It has a section on the unknown gambler, so it may contain a bound for the star that we do not know.
- The journal version of [1] (Discrete Mathematics 339 (2016) 1677-1681) was not read, only the arXiv version; [4] and [5] were read in part.
- To our knowledge the results are new. Not peer reviewed.

## Files
- PROOF.md: complete proofs, with the finite checks named above.
- sim/tree_check.py, sim/star_check.py, sim/ub_check.py: the checks that are part of the proofs. Each takes certificate files as arguments; star_check.py and ub_check.py need the package mpmath.
- sim/ub_cross.py: cross-check in floating point (needs numpy).
- sim/certs: certificates. cert_12_3.json and cert_6_2.json (trees), starcert_2_120.json (star), plan_*.json (upper bounds; the numbers in the name are the interval of L/n, L = number of leaves of a spanning tree).

## References
[1] Cops vs. Gambler, arXiv 1308.4715 (2013).
[2] An anti-incursion algorithm for unknown probabilistic adversaries on connected graphs, arXiv 1701.01599 (2017).
[3] Capture time in variants of cops and robbers games, doctoral thesis, Dartmouth College (2013).
[4] Expected capture time and throttling number for cop versus gambler, arXiv 1902.05860 (2019).
[5] Throttling numbers for adversaries on connected graphs, arXiv 1906.07178 (2019).
