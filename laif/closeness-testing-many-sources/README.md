# Closeness testing when every sample comes from a different source

Status: complete written proofs. Not peer reviewed. To our knowledge the results are new.

## Problem
There are two groups of T unknown distributions on k elements, p_1..p_T and q_1..q_T. From each distribution we may draw c independent samples.
We want to decide whether the two averages, pbar and qbar, are equal or differ by at least eps in l1 distance, with success probability 2/3.
How large must T be? If all p_t are equal and all q_t are equal, this is ordinary closeness testing.

## Previous best
- c = 3: T of order k^{2/3}/eps^{8/3} is enough [1, Theorem 1.7]; learning both averages needs order k/eps^2 [1, Claim 1.1].
- c = 1: impossible for T <= k/2, already when one average is known to be uniform and the total variation distance is 1/4 [1, Claim 1.2].
- c = 2: no sublinear bound is stated, so the best bound is order k/eps^2 by learning. The text of [1], in section 1.1 and in its open directions, expects the same rate as for c = 3.
- The dependence on eps is named in [1] as an open direction.
- Ordinary closeness testing needs order max(k^{2/3}/eps^{4/3}, sqrt(k)/eps^2) samples, and this is optimal [2, Theorem 1].
- For a known reference distribution, c = 2 and T of order sqrt(k)/eps^2 suffice [3, Theorem 2.1].

## Result
- Theorem A: with c = 3, T >= 207 k^{2/3}/eps^{4/3} and T >= 2975 sqrt(k)/eps^2 suffice. For eps <= 1 and k >= 2 this is optimal up to constants.
- Theorem B: with c = 2, T >= 692 (k/eps^2)^{3/4} and T >= 1910 sqrt(k)/eps^2 suffice. For eps <= k^{-1/2} and k >= 2 this is optimal up to constants.
- Theorem C: with c = 2, no test succeeds when T <= c0 (k/eps^2)^{3/4}, for k^{-1/20} <= eps <= 1/4 and k large. So Theorem B is optimal there too, and for constant
  eps <= 1/4 the order is k for c = 1, k^{3/4} for c = 2 and k^{2/3} for c >= 3.

## Idea of the proof
Complete proofs are in PROOF.md, sections 2, 4 and 6. Both tests multiply the count difference of the first samples with that of the second samples. For c = 3 the
third samples split heavy elements into copies, and the expectation is a squared distance of the averages even though the sources differ.
For c = 2 the second samples also supply a weight that is 1 on light elements and decreases on heavy ones; under equality the expectation stays exactly 0.
For the lower bound, two random instances are built: one with equal averages, one with distant averages. An algebraic identity moves the difference that two samples
per source can see from light elements to elements of mass about T^{1/3}, where the sampling noise hides it. A chi-squared bound then covers all tests.

## Scope and limits
- To our knowledge the results are new. Not peer reviewed.
- The proofs are written out in full and use no computation. The algebraic identities behind Theorem C were confirmed in exact arithmetic. The step that gives the exponent 3/4 was not confirmed by a computation;
  it rests on the written proof.
- In a simulation of the tests of Theorems A and B at the stated T (14 settings, several kinds of instances) no wrong decision occurred, and none at 10 percent of it. So the constants are far from tight.
- For constant eps Theorem A does not improve the dependence on k; the gain is in eps.
- For c = 2 and k^{-1/2} < eps < k^{-1/20} there is a gap between (k/eps^2)^{3/4} and the lower bound for ordinary closeness testing.
- Theorem C is an asymptotic statement: its constants c0 and k0 are not computed and are far beyond practical sizes. No simulation reaches the sizes at which its exponent would show.
- The constants are not optimized. The success probability is 2/3; splitting the sources into groups to raise it is not valid, since groups have other averages.
- Optimality is not claimed for eps close to 2.

## Files
- PROOF.md: model, theorems and proofs.
- sim/: check_moments.py and check_c2.py (moment formulas and inequalities of Theorems A and B on small cases), thm_mc.py (simulation of both tests), check_c2_lower.py, exact.py and generic.py (algebra of Theorem C).

## References
[1] Testing with Non-identically Distributed Samples. TMLR 2025, arXiv 2311.11194v2.
[2] Optimal Algorithms for Testing Closeness of Discrete Distributions. SODA 2014, arXiv 1308.3946.
[3] Non-iid hypothesis testing: from classical to quantum. arXiv 2510.06147, 2025. The classical part was read.
