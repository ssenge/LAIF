# Scheduling with unit tests: exact deterministic ratio and exact asymptotic randomised ratio for arbitrary upper limits

Status: complete written proofs. Not peer reviewed. To our knowledge the results are new.

## Problem
There are n jobs and one machine. Job j has a known upper limit u_j and a hidden processing time p_j between 0 and u_j. We may run j untested, which takes time u_j, or
spend one time unit on a test that reveals p_j and then run it, at once or later, in time p_j. The goal is a small sum of completion times. An algorithm is compared with the
best schedule for known p_j, in which job j takes time min(1 + p_j, u_j).

## Previous best (arbitrary upper limits)
- Deterministic: ratio 2, lower bound 1.8546 [1, Theorems 7 and 9]. Whether a ratio below 2 is possible for arbitrary limits is named there as an immediate open question.
- Randomised: ratio 1.7453 for every number of jobs, lower bound 1.6257 [1, Theorems 10 and 11].
- The same four numbers are listed in June 2026 [2].
- If all jobs have the same upper limit and every p_j is 0 or equal to it: ratio at most (1 + sqrt(3 + 2 sqrt 5))/2 = 1.86676... for the algorithm UTE [1, Theorem 18].
- If all jobs have the same upper limit u, the exact asymptotic ratios are known for every u [3, Theorems 4.1 and 5.1]. Their maxima over u are the same two constants as below: (1 + sqrt(3 + 2 sqrt 5))/2 for deterministic
  algorithms, attained when u equals this number, and (27 + 6 sqrt 3)/23 for randomised ones. Different upper limits are not treated there.

## Result
- Deterministic, arbitrary limits: ratio rho0 = (1 + sqrt(3 + 2 sqrt 5))/2 = 1.86676... for every number of jobs. No deterministic algorithm has a smaller ratio, even for equal limits:
  with n jobs every algorithm has an instance with ratio at least rho0 - 12/n.
  With the golden ratio phi, rho0 is the solution of rho0 (rho0 - 1) = phi. The number itself is not new: it is the bound of UTE [1, Theorem 18] for the special case above and the largest ratio for a common limit [3]. The step made here is that the
  same ratio is reached for arbitrary limits and arbitrary p_j, and for every number of jobs. So different limits do not make the problem harder in the worst case.
- Randomised, arbitrary limits: the exact asymptotic ratio is R = (27 + 6 sqrt 3)/23 = 1.62575... One explicit algorithm has expected cost at most (R + 50 (ln n / n)^(1/4)) OPT, where n >= 2 counts the
  jobs with u_j >= R and the bound is of interest for large n; the lower bound R is known [1, Theorem 11], and for one common limit the ratio R is known to be reached [3, Theorem 5.1]. "Asymptotic" means that the optimal cost OPT tends to infinity, for example because the number of jobs with u_j >= 1 grows. (The number of all jobs is not a good measure:
  jobs with limit 0 can be added at no cost.)
- If the p_j are independent with known laws, a simple order-by-key policy has expected cost at most R times the expected optimum, for every number of jobs.

### The deterministic algorithm
Run jobs with u_j < rho0 untested, shortest limit first. Test the other n jobs in order of increasing upper limit. Run a job directly after its test if p_j <= rho0 - 1. Among the
remaining (long) jobs, run the i-th one directly if i <= (1 - u_j/phi^2) n + 1/2, and otherwise keep it for the end. At the end run the kept jobs, shortest first.

## Idea of the proof
PROOF.md has the complete proofs. Upper bound: all costs are sums over pairs of jobs. For fixed decisions the difference rho0 OPT - ALG is concave in each hidden time, so only a few values
matter; what remains is an inequality in two variables that is tight at one point. Testing by increasing limit makes the directly executed long jobs a prefix.
Lower bound: tested jobs turn out long and untested ones short, until the tested jobs are a fraction 1/phi of the jobs that were not run untested; then all others are short.
Randomised: under an order-by-key policy the expected cost of a pair is the expected minimum of two completion keys. A short argument with Chebyshev's integral inequality compares it with the
optimum for each pair. Unknown laws are learned from a small random sample in each class of similar limits.

## Scope and limits
- To our knowledge the results are new. Not peer reviewed.
- The proofs are written out in full and use no computation. As a check, for limits u_j >= rho0 (smaller limits are easy) the deterministic algorithm was run on all critical instances with up to 8 jobs (largest ratio 1.7835) and in a local search with up to 250 jobs
  (largest ratio 1.8636), and the inequalities were tested on grids. The size of the error term in the randomised result rests on the written proof; simulations are too small to confirm it.
- One machine, test time 1 for all jobs, unweighted sum of completion times.
- The deterministic ratio is absolute: it holds for every number of jobs. The randomised ratio for unknown p_j is asymptotic only. The bound 1.7453 of [1] holds for every number of jobs, so for the absolute
  randomised ratio the range from 1.6257 to 1.7453 stays open.
- The constants of the randomised result are large: the guarantee (PROOF.md, Section 4.7) falls below the known 1.7453 only from about 10^12 jobs on. The result is about the limit, not about
  practical sizes.
- The adversary against the randomised algorithm fixes the instance in advance.
- The deterministic lower bound is already contained in [3, Theorem 4.1] (equal limits, many jobs); it is proved here in a short way for completeness.

## Files
- PROOF.md: model, theorems and proofs (Section 2 lower bound, Section 3 deterministic algorithm, Section 4 randomised algorithms).
- sim/: programs for the checks; PROOF.md, Section 5, says which program belongs to which part.

## References
[1] An Adversarial Model for Scheduling with Testing. Algorithmica 2020, arXiv 1709.02592v3.
[2] Scheduling with Testing: Competitive Algorithms for Minimizing the Total Weighted Completion Time in the Adversarial Model. arXiv 2606.25166, 2026. The table of known bounds was read.
[3] Test or Run? Scheduling Jobs of Unknown Length. arXiv 2608.30911, 2026. The statements were read, the proofs were not.
