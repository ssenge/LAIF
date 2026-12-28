# How bad is Smith's rule when processing times are random? Exact answers

## Problem
Jobs with weights w_j and independent random processing times with known means are scheduled without preemption on m identical machines. The aim is a
small expected weighted sum of completion times. A policy learns the length of a job only when the job ends. WSEPT, the random version of Smith's
rule, always starts the waiting job with the largest ratio of weight to expected length. How far can it be from the best policy?

## Previous best bounds
- Exponential times: ratio between 1.243 [1] and 4/3 [2]; the gap is repeated as current in a preprint of November 2026 [3].
- Squared coefficient of variation at most D: at most 1 + (1+D)/(2+2 sqrt(2+2D)) for D <= 1 [2], at most 1 + (1+D)/(3+sqrt(7+2D)) for D >= 1 [3];
  the order sqrt(D) is known to be right. Exact for D = 0 (fixed lengths, (1+sqrt 2)/2 = 1.207 [4]).
- A repository record of December 2026 [5] says, according to its summary in a search engine, that the bound of [2] is attained by two-valued times and
  that exponential times have a ratio strictly below 4/3 (about 1.3). The record answered "410 Gone" on 27 December 2026, so it could not be read.
  Result 1 is stronger than what the summary says about exponential times. We do not claim the first statement (Theorem 6 in PROOF.md) as new.

## Result
1. For exponential times the worst-case ratio, taken over all numbers of machines, is exactly 1/(1 - e^(-2x)) = 1.24422..., where 2 sinh x = 1 + x. For each fixed number it is smaller. The upper bound holds for every number of
   machines and also against policies that may preempt.
2. For every fixed m the exact ratio is the maximum of an explicit function of m job sizes. For two machines it is 1.22043.
   For three or more machines the numbers in PROOF.md are only numerical lower bounds for this maximum.
3. The worst case over the whole class of laws with decreasing mean residual life and no mass at 0 (it contains all laws with increasing hazard rate and no mass at 0) is the same constant 1.24422.
   For jobs that all have the same such shape, a one-line formula gives the exact ratio; fixed lengths give 1.207 again.
4. If the squared coefficient of variation is at most D >= 1, the ratio is at most 1 + (1+D)/(2(k^2-1)), where k >= 2 solves k^4 - 3k^2 - 2k + 1 = D. This is exact when k >= 3 is an integer (D = 49, 201, 541, ...),
   and it is within 0.15 % of an explicit lower bound for all D tested up to 2000. For large D the ratio is 1 + (1/2) sqrt(D) to first order;
   the earlier upper bound had 0.707 sqrt(D).

## Idea of the proof
With all ratios equal (the worst case) the cost is half the expected sum of squared machine loads plus a constant, if no machine idles early (otherwise it is larger). When the last job of a list
starts, all machines are busy. Everything finished before can be treated as sand, and the at most m running jobs, by memorylessness, as fresh jobs. This gives the
exact cost of the list. For every policy, keeping the same few jobs and turning all others into sand gives a lower bound with the same correction term. What
remains is an optimization over the sizes of a few large jobs, and a pricing argument reduces it to an inequality in one variable.
For result 4, prices for the job lengths compare each machine of the list schedule and each machine of any other schedule with the same total.

## Scope and limits
- The benchmark is the best non-anticipatory policy. Preemption is covered only for exponential times.
- The worst cases constructed here use many tiny jobs or special two-valued laws. The results say nothing about typical instances.
- The programs test the lemmas for results 1 to 3 on small instances and do not replace the proofs. Result 4 rests on the written proof.
- A web page of 24 December 2026 studies how the ratio grows with the variance for a fixed number of machines; we know it by its abstract only and see no overlap with the constants here.
- To our knowledge results 1 to 4 are new. Not peer reviewed.

## Files
PROOF.md (complete proofs, with marks), sim/ (exact small instances, values for fixed m, checks).

## Literature
[1] Analysis of Smith's rule in stochastic machine scheduling, Operations Research Letters 41, 2013.
[2] Generalizing the Kawaguchi-Kyan bound to stochastic parallel machine scheduling, STACS 2018, arXiv 1801.01105.
[3] Via a new LP relaxation: stronger performance guarantees for WSEPT, and an LP-based proof of Kawaguchi & Kyan, arXiv 2611.30731, 2026.
[4] Worst case bound of an LRF schedule for the mean weighted flow-time problem, SIAM Journal on Computing 15, 1986.
[5] Sharp variance bounds and an exponential gap for stochastic WSEPT scheduling, Zenodo record 25034432, December 2026 (not available on 27 December 2026).
