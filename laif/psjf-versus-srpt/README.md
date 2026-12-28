# Small jobs first: the exact price of ignoring the remaining size

Status: complete written proofs. Not peer reviewed. To our knowledge the results are new.

## Problem
Jobs arrive in a Poisson stream at one server; sizes are random with any law of finite mean and are known on arrival; the load rho is below 1. Service may be interrupted without loss (M/G/1 queue).
Serving the job with the shortest remaining size (SRPT) minimizes the mean response time. PSJF is simpler: it always serves the job whose original size is smallest and ignores how much has been done already.
How much can this cost, in the worst case over all size laws? And how much can any policy of the class SMART cost? This class of policies that favour small jobs is defined in [1] and contains both.

## Previous best
- The mean response time of PSJF is at most 3/2 times that of SRPT, and every policy in the class SMART is within a factor 2 [1, Theorem 5.1]. This theorem assumes "a differentiable service distribution having finite variance" [1, Section 1], so no two sizes are equal.
- Later texts call the factor 2 tight [5, Remark 4.1; 7]. Their example has exactly equal sizes and serves ties last-come-first-served.
- For PSJF no example with factor 3/2 was known; the largest ratio reported was about 1.125, for a Pareto law [2, footnote 6]. That paper names a tighter constant as an open direction, since it would also improve its bound for PSJF with estimated sizes [2, Section 10].

## Result
Tie rule: PSJF serves jobs of equal size in order of arrival or by independent random labels. For continuous size laws ties do not occur. With last-come-first-served ties results 1 and 2 are false: equal sizes then give 2/(2-rho).

Write L = ln(1/(1-rho)) and g(l) = (e^l - 1 + l)/(2 sinh l).
1. **Exact constant.** The exact worst-case ratio of PSJF to SRPT, over all size laws and loads, is c* = (l*/2) coth(l*/2) = 1.16993..., where l* = 1.4525... is the positive root of e^l - 1 = l cosh l. It is approached by nearly equal sizes at load 0.766.
2. **Exact curve.** For each load the exact worst case is R(rho) = max over n = 1, 2, 3, ... of g(L/n). For loads up to 1 - e^-2 = 0.8647 this is g(L) = [rho/(1-rho) + L] / [2 rho + rho^2/(1-rho)]. For every load from 1 - 1/e = 0.632 on it lies between 1.1565 and 1.1700.
3. **The class SMART.** For every continuous size law and every load, PSJF is the slowest policy of the class SMART, among policies that do not see future arrivals. So every policy of the class is within a factor 1.16994 of the optimum, and no constant below c* holds for the whole class.
4. **On every arrival sequence.** At every time, no SMART policy has more jobs in the system than PSJF, and its k-th completion is never later. Here no Poisson assumption is needed and the policy may know the future; sizes must be different, or ties treated by one fixed order (conditions (A+) and (B) in PROOF.md).
5. **Estimated sizes.** For every joint law of size and estimate, independent from job to job, PSJF with size estimates between beta s and alpha s, 0 < beta <= alpha (equal estimates ordered by independent labels) is within 1.16994 alpha/beta of SRPT (before, for joint densities: 1.5 alpha/beta [2, Theorem 9.1(b)]). The first step is [2, Theorem 9.1(a)]; PROOF.md contains a short proof. It is an upper bound only; it is not claimed to be tight.
6. **Pareto sizes.** For index alpha between 1 and 2 the ratio tends to alpha(3-alpha)/2 as the load tends to 1. The largest value, 9/8 at alpha = 3/2, explains the example in [2]. The limit for SRPT alone is known [6, Theorem 4]; the limit for PSJF and the ratio are new.

## Idea of the proof
- *Results 1 and 2.* Use as variable the load v of all jobs up to size x(v). Then both means, multiplied by the arrival rate, take the form L + (1/2) iint_{v<w} (x(v)/x(w)) G(v,w) dv dw, with G = (1-w)^-2 for PSJF and G = (1-w)^-2 - (1-v)^-2 for SRPT.
  If the size law has finitely many values, x(v)/x(w) is a product of ratios t_i of neighbouring values, and "c times SRPT minus PSJF" is affine in each t_i separately. So its smallest values are approached when every t_i is 0 or 1: groups of equal sizes, with the groups infinitely far apart.
  Each group contributes (e^l - 1 + l)/2 to PSJF and sinh l to SRPT, where l is its share of L. What remains is a problem in one variable.
- *Result 3.* Count for each r the work of jobs with remaining size at most r. A policy can exceed the SRPT value only through partly served jobs that wait while a later, smaller job runs, and the bound for the time such jobs spend waiting is reached by PSJF.
- *Result 4.* Every policy of the class can be written as PSJF plus a sequence of single changes, each of which moves one partly served job to the front of the queue. No change increases the number of jobs at any time.

## Scope and limits
- To our knowledge the results are new. Not peer reviewed.
- One server. Several servers are open.
- Result 3 needs a continuous size law, or a tie rule that does not let a later job of the same size overtake a started one. With last-come-first-served ties the factor 2 remains.
- The definition of SMART in [1] does not speak about knowledge of future arrivals. Result 3 is proved without such knowledge; for continuous laws result 4 removes this restriction.
- The constant belongs to Poisson arrivals. On single arrival sequences the ratio of PSJF to SRPT has no bound (PROOF.md, Section 10.6).
- The extremal laws are nearly atomic. The exact constant for restricted classes, for example decreasing densities, is not determined.
- The proofs do not depend on computations. The programs in sim/ are checks only.
- Literature: of [1], [2], [5] and [7] the statements used and the text around them were read, not every proof; [6] was read in full. [3] and [4] are quoted for standard facts. Not read: the 2003 technical report CMU-CS-03-199 that preceded [1], the longer 2011 version of [6], and textbook chapters on SRPT.

## Files
- PROOF.md: model, theorems and complete proofs (Sections 1 to 7: Poisson arrivals; Section 10: every arrival sequence).
- sim/check_formulas.py: formulas, constant and ratio curve (needs sympy and mpmath).
- sim/check_policies.py: event simulation of several policies.
- sim/check_paths.py: exact integer checks for result 4.

## References
[1] Nearly insensitive bounds on SMART scheduling. ACM SIGMETRICS 2005, 205-216. doi 10.1145/1064212.1064236.
[2] Uniform bounds for scheduling with job size estimates. ITCS 2022, LIPIcs 215, 114. arXiv 2110.00633.
[3] A proof of the optimality of the shortest remaining processing time discipline. Operations Research 16, 687-690, 1968.
[4] The queue M/G/1 with the shortest remaining processing time discipline. Operations Research 14, 670-684, 1966.
[5] Scheduling for today's computer systems: bridging theory and practice. PhD thesis, Carnegie Mellon University, CMU-CS-07-126, 2007.
[6] The average response time in a heavy-traffic SRPT queue. ACM SIGMETRICS Performance Evaluation Review 38(2), 12-14, 2010. https://ir.cwi.nl/pub/19445/19445.pdf.
[7] Scheduling despite inexact job-size information. ACM SIGMETRICS 2008.
