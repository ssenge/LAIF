# Voting rules that see only pairwise vote shares: averaging over proxies

Status: complete written proofs; the bounds for 5 to 10 candidates and the limits of the method (item 6) are computer-assisted (exact integer certificates). Not peer reviewed. To our knowledge the results are new.

## Problem
Voters and candidates are points in an unknown metric space. Each voter ranks the candidates by distance. A deterministic C2 rule sees only the weighted tournament, that is the fraction w_ab of voters
who rank a above b, and picks one candidate. Its distortion is the worst ratio between the total distance to the chosen candidate and the total distance to the best candidate. How small can it be?
For every preference profile the shares satisfy the *triangle constraint* w_ac >= w_ab + w_bc - 1.

## Previous best
- Upper bound 1 + 2 sqrt 2 = 3.8284 for every number m of candidates, and 3.3346 for m = 5 and m = 6 [1, Theorems 1 and 2].
- Lower bound 3.1128 for m >= 5 [2, Theorem 4.10] and 3.1828 for m >= 17 [1, Theorem 3]. For m <= 4 the value 3 is known [1, 2].
- The triangle constraint is used in [2, proof of Theorem 4.10]; [1, Section 6] suggests using it for upper bounds.
- The rule of [1] compares two candidates i and j through one third candidate k, a proxy. Using several proxies together is named there as an open direction (Section 6).

## Result
**The rule.** For a pair (i,j) take weights on all possible proxies k. The pair passes at lambda if, for one fixed choice of the weights, an averaged inequality holds for every division of the candidates that separates i from j.
The mixture rule picks the candidate j whose worst pair needs the smallest lambda.
1. The distortion is at most 1 + 2 lambda, where lambda is this smallest value.
2. The rule is computable in polynomial time: one linear program of polynomial size for each pair.
3. It never needs a larger lambda than the rule of [1]. So its distortion is at most 1 + 2 sqrt 2 for every m.
4. For few candidates it is much better. This table is **computer-assisted**: it rests on complete case trees whose leaves are checked in exact integer arithmetic.

| candidates m | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---|---|---|---|---|---|
| distortion at most | 3.122 | 3.18 | 3.30 | 3.394 | 3.60 | 3.80 |
| before [1] | 3.3346 | 3.3346 | 3.8284 | 3.8284 | 3.8284 | 3.8284 |

   For m = 5 the best possible distortion of a deterministic C2 rule now lies between 3.1128 and 3.122.
5. If no pair of candidates is nearly unanimous, that is delta <= w_ab <= 1 - delta for all pairs with a fixed delta > 0, the bound is below 1 + 2 sqrt 2 by an amount that does not depend on m. For delta >= 0.0473 it is 3.761.
6. Limits of the method: with the triangle constraint alone, the bound 1 + 2 lambda of this rule cannot be below 3.12 (m = 5), 3.16 (m = 6), 3.18 (m = 7) and 3.26 (all m >= 12).
7. Steps towards all m. Let the level of a division be the smallest share of voters that prefer a candidate on the side of i to j. There is a candidate j such that, for every i and every level above 0.57, some choice of weights works at lambda = 1.3248 for all divisions of at least this level,
   compared with this level; the weights may depend on the level (Theorem 10 of MIX_ALL_M.md). For a single division lambda = 1 is enough (Theorem 9). This is not yet a bound on the distortion.
   Two natural explicit choices cannot work with this method: for every lambda < 2 there are matrices with the triangle constraint in which all candidates in the support of the maximal lottery (a random choice of candidate that no other candidate beats on average) fail,
   and others in which the candidate with the least sum of a strictly convex increasing function of its losses fails (Propositions 6 and 5).

## Idea of the proof
- *Item 1.* Along the distances from i the candidates form a growing chain of sets. For each proxy k twice the average distance of the voters to i is at least an integral over this chain. This inequality is known for each single proxy [2, proof of Lemma 4.2].
  Its average over the proxies, with weights that do not depend on the metric, is compared with the corresponding integral for the distance between i and j.
- *Item 2.* For fixed weights the worst division is a minimum cut in a small network, so all conditions together are one linear program with flows.
- *Item 4.* If no candidate passes, there is a cycle of candidates in which every consecutive pair fails; this step and the idea of a computer search for few candidates are from [1, Lemma 3 and Section 4]. New are the triangle constraint in the search, the mixtures and the search tree over the possible divisions,
  which is closed by integer combinations of linear inequalities. The value for m = 8 comes from the rule of [1] with the parameter 1.197 (PROOF.md, Theorem 3), which the mixture rule never exceeds.
- *Item 5* is the existence proof of [1, Lemmas 3 to 7] with one sharper inequality.

## Scope and limits
- To our knowledge the results are new. Not peer reviewed.
- Proved by hand: items 1, 2, 3, 5 and 7 (with the published results of [1] and [2] that are named in the proofs). Computer-assisted with exact integers: items 4 and 6.
- A constant below 1 + 2 sqrt 2 for all m is open. Item 7 allows different weights for different levels; one choice of weights for all levels is what is missing.
- The lower bounds are not improved here.
- The values for m = 8, 9, 10 are what the search could close. Numerical experiments with up to 16 candidates never needed more than lambda = 1.1331, that is 3.27.
- The matrices behind the limits in item 6 satisfy the triangle constraint exactly. That they come from rankings was confirmed in floating point only. For the matrices in item 7 this was not checked.
- Values marked NUMERICAL in the proof files are floating point results without a certificate.
- Literature: [1] was read in full; of [2] the statements and proofs that are used were read, not the whole paper.

## Files
- FULL_RULE.md: the main proofs. Theorem F4 (item 1), Proposition F11 (item 2), Lemma F5 (item 3), Theorem F7 (item 4), Theorem F9 (item 5), Proposition F8 and the copy lemma (item 6).
- PROOF.md: the rule of [1] with the triangle constraint: notation, the existence proof used for item 5, and few candidates (m = 8 in item 4).
- MIX_ALL_M.md: item 7.
- sim/lazyverify.py (Theorem F7) and sim/verify_path.py (Theorem 3 of PROOF.md): the checkers. They use integers and the Python standard library only. The commands are given next to the theorems.
- sim/certs: the small certificates in full (m3, m4, m5, path_q3 to path_q7). sim/trees: all case trees, without the integer multipliers (made by sim/pack.py).
  To rebuild the large certificates, sim/refill.py finds integer multipliers for each tree with a floating-point linear program (needs numpy and highspy; minutes). The final check of every leaf and of the completeness of the tree, by sim/verify_path.py and sim/lazyverify.py, uses integers only.
- sim/mixbarrier.py with sim/certs/barrier_m*.json (Proposition F8; needs numpy and highspy; the final inequalities are checked with integers).
- sim/lazytree.py, sim/search_path.py: the searches that produced the case trees (need numpy and highspy).
- sim/sharp.py with sim/points.json: exact check of the four matrices in PROOF.md, Section 8 (the optional comparison with rankings is floating point and needs numpy and scipy).
- sim/check_upper.py, sim/clones.py, sim/support.py, sim/mincut.py: exact checks of Proposition 2, Propositions 5 and 6, and the network of Proposition F11.
- sim/check_full_step1.py (with sim/full_crit.py and sim/mixture.py): numerical comparison of the bounds with the worst metric on small profiles (needs numpy, scipy and highspy).

## References
[1] Improved Metric Distortion Bounds for Deterministic Weighted-Tournament Voting Rules. arXiv 2608.15247v2, 2026.
[2] Metric Distortion for Tournament Voting and Beyond. EC 2025, arXiv 2505.13630v1.
