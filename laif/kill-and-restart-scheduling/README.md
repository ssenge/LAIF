# Kill-and-restart scheduling with unknown job lengths: the exact randomised ratio 2.728, and a deterministic ratio strictly between 5 and 5.24

Status: complete written proofs for all results; the proofs of 5 < c* and c* <= 5.239 contain finite checks in interval and exact rational arithmetic. Not peer reviewed. To our knowledge the results are new.

## Problem
One machine has n jobs with known weights w_j > 0 and unknown lengths p_j > 0, all present at time 0. A job can be run for a chosen time; if it does not finish in that time, all its progress is lost and only "p_j is larger" is learned.
The goal is a small sum of weighted completion times. An algorithm is c-competitive if its (expected) cost is at most c times the optimal cost for known lengths, on every instance; for randomised algorithms the instance is fixed before the random choices.
Which c is best possible, with and without randomness?
Two extensions: m identical machines, where a job runs on one machine at a time; and a *recall factor* gamma in [0, 1], where an interrupted job keeps the fraction gamma of its progress [2]. Here gamma = 0 is kill-and-restart and gamma = 1 is ordinary preemption.

## Previous best
- Randomised, one machine: at most 3.032 [1, Theorem 4.8], with an extension to every gamma [2, Theorem 13]; both values are exact for the algorithm used, *b-scaling* with a common random offset. At least 2, the bound for ordinary preemption [3], which can simulate every restart algorithm.
- Randomised, m identical machines: at most 4.547 [2, Theorem 16].
- Deterministic: at least 3 - 2/(n+1) for n >= 3 jobs, so 3 in the limit [1, Theorem 3.1]; with recall factor at least 3 - gamma [2, Theorem 1, k = 1]. At most 1 + 3 sqrt 3 = 6.196 by probing all jobs with lengths 3^i w_j [1, Theorem 4.4], which is exact for that algorithm [1, Theorem 4.5].
- The best strategy is named as an open problem in [2, Section 8].

## Results
1. **Randomised, one machine: the exact ratio.** The best possible ratio is

   rho(gamma) = inf over g > 0 of (e^g - 1)(2 - (1 + gamma) e^(-g)) / g^2,      rho(0) = 2.72837...

   for every recall factor gamma. The algorithm works for all weights and every number of jobs; the lower bound already holds for unit weights.

   | gamma | 0 | 0.2 | 0.4 | 0.6 | 0.8 | 1 |
   |---|---|---|---|---|---|---|
   | best ratio (here) | 2.728 | 2.639 | 2.540 | 2.425 | 2.281 | 2 |
   | randomised b-scaling [1, 2] | 3.031 | 2.897 | 2.750 | 2.583 | 2.378 | 2 |

   (Rounded to three digits; the value 3.0311 is given as 3.032 in [1].)

2. **Randomised, m identical machines.** For every m <= 52 the best ratio is again exactly rho(0) = 2.72837..., for all weights and also against the preemptive optimum. For every m it is at most 2.7305 and at least rho(0), so at most 0.0022 is left between the bounds.
3. **Deterministic, one machine.** The best ratio c* satisfies 5 < c* <= 5.239. The upper bound holds for all weights and every number of jobs; the lower bound needs only unit weights. It is strict: some fixed delta > 0 exists such that no algorithm is (5 + delta)-competitive. The proof gives no useful value of delta.
4. **Deterministic, small n and partial recall.**
   - For n >= 4 jobs the ratio is at least 1 + R_n with R_n = min over b > 1 of n b^n / ((b-1) sum_{i<n} (n-i) b^i): 3.411 for n = 4, 3.568 for n = 5, 3.830 for n = 8, 4.305 for n = 100; the limit is 2 + L + 1/L = 4.351, where e^L = 1 + L + L^2.
     For n = 2 and n = 3 the best ratios are exactly 2 and 3.
   - With recall factor 0 <= gamma <= 2/5 the ratio is at least 3 - gamma + 2 sqrt(1 - gamma), instead of 3 - gamma.

   Remark: the lower bound of result 1 holds for deterministic algorithms too. For gamma between about 0.54 and 1 it is larger than 3 - gamma, for example 2.281 instead of 2.2 at gamma = 0.8.

## The algorithms
- *Result 1, independent phases.* Every job j draws its own random phase theta_j, uniform in [0, L), independently of the others, with L = 2g = 2.63 for gamma = 0. Its probes have the lengths w_j e^s for s = theta_j, theta_j +- L, theta_j +- 2L, ...
  The probes of all jobs are carried out in increasing order of s. With a common offset all jobs of a round are probed with the same length per unit of weight; with independent phases the shorter probes come first.
- *Result 2.* Every job goes to a uniformly random machine, independently of the other jobs and of all phases, and each machine runs the algorithm of result 1, with L = 2.74 for m > 52.
- *Result 3, staggered scaling.* Keep the unfinished jobs in a queue and a scale e^s. Always probe the front job, for about e^s per unit of weight. After a failed probe of a job with weight w the job goes to the end and s grows by 1.7 w/W, where W is the
  weight in the queue. So the lengths already tested are spread evenly on a logarithmic scale, and when jobs leave, the remaining ones are spread again. Scaling with fixed lengths b^i cannot do this. The exact rule, with its treatment of completed jobs, is in UPPER.md, Section B.1.

## Proof ideas
- *Result 1, upper bound* (CLOSE.md, Theorems E and E'). The expected cost is an integral over s of (weight still unfinished) x (machine time spent per unit of s). After scaling by e^(s/2) and e^(-s/2) both factors are convolutions of one function with non-negative kernels,
  and the inequalities of Cauchy-Schwarz and Young give the product of the two kernel masses.
- *Result 1, lower bound* (CLOSE.md, Theorem G). The lengths are independent with P(p > x) = x^(-1/2) up to a large maximum. If machine time at time t is charged with a price proportional to 1/t, the problem splits into single jobs.
  For one job the arithmetic-geometric mean inequality, applied to waiting time and priced machine time between two probes, gives exactly the function in the definition of rho.
- *Result 2* (CLOSE.md, Theorem F). Two jobs share a machine with probability 1/m, and the classical lower bound for the optimum on m machines has the same factor 1/m, so little or nothing is lost compared with one machine.
- *Result 3, lower bound* (PROOF5.md for 5; CLOSE.md, Theorem C, for more than 5). The adversary watches each probe of a job already tested up to y. Either the job survives, or its length is just above y and the probe finishes it. A quadratic potential in the numbers of unfinished and
  finished jobs above each length has the property that a fixed convex combination of its changes under the two answers is never negative, so one answer always keeps it positive. For more than 5 the finish probability in this combination also oscillates slightly,
  in the slowest mode that the first-order conditions allow; the second-order effect is a small gain. Its sign is proved with interval arithmetic.
- *Result 3, upper bound* (UPPER.md, Sections B.1 to B.3, and CLOSE.md, Theorem D). The run is compared with a process on divisible mass, in which cost and optimum are integrals over the scale. A potential built from two polynomials and one extra integral compensates every step.
  This needs polynomial inequalities, which are verified in exact rational arithmetic.
- *Result 4* (PROOF.md, Sections 1 to 4; PROOF5.md, Section A.7). For fixed n the adversary lets all probes fail and stops at the best moment. For partial recall the proof of the bound 5 is repeated with changed constants.

## Scope and limits
- All jobs are present at time 0. For randomised algorithms the adversary is oblivious.
- The exact deterministic ratio is open. The proof of the upper bound seems to stop near 5.22 for staggered scaling, and in computations this algorithm loses at least about 5.168 for every tried growth rate; a smaller ratio seems to need another algorithm.
- The lower bounds in results 1, 2 and 3 are statements about very many jobs (in result 2: many more than m). In result 1 the ratio of the bad instances approaches rho only logarithmically: a proved lower bound of 2.7 needs length ranges of about e^1250 and even more jobs.
  In result 3 the proof uses more than exp(2/eta) jobs for the ratio 5 - 4 eta, for example about 10^11 jobs for 4.6. For moderate n result 4 is stronger.
- The algorithms use, like the one in [1], infinitely many very short probes at the start. For result 3 a finite start suffices if a positive lower bound on all p_j/w_j is known.
- The deterministic upper bound is for one machine and gamma = 0. The bound with partial recall in result 4 is not shown for gamma > 2/5.
- Scripts: check_random.py and check_rho.py (results 1 and 2), check_close.py (interval arithmetic, part of the proof of c* > 5), check_close_upper.py with close_cert.json (exact, part of the proof of 5.239), check_potentials.py (exact, for the bound 5 and result 4),
  check_upper.py (exact, for the earlier constant 5.31 in UPPER.md); check_upper_grid.py, check_recall.py, simulate.py, game.cpp and dp.cpp are floating-point checks and simulations. All are in the folder sim.

## References
[1] Competitive kill-and-restart and preemptive strategies for non-clairvoyant scheduling. Mathematical Programming, doi 10.1007/s10107-024-02118-8; arXiv 2211.02044v3.
[2] Non-clairvoyant scheduling with lossy preemption. arXiv 2612.06462v1, 2026.
[3] Nonclairvoyant scheduling. Theoretical Computer Science 130(1), 17-47, 1994. Cited after [1]; not read in the original. A short proof of the bound 2 is in CLOSE.md, Theorem G, case gamma = 1.
