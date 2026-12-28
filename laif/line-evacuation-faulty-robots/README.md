# Evacuation of the line with faulty robots: lower bounds above the search bound

## Problem
n robots of speed 1 start at the origin of the infinite line and look for a target at an unknown point x with |x| >= 1. They communicate by radio at any distance. At most f of them are faulty. A crash-faulty robot does not report the target; a Byzantine robot may also lie.
*Evacuation* ends when all reliable robots are at the target. *Search* ends when a reliable robot is there (crash faults), or when the reports prove that the target is there (Byzantine faults).
The quality of a strategy is its competitive ratio, the largest value of time / |x|. For n >= 2f+2 evacuation with crash faults has ratio at most 3; the interesting cases are n <= 2f+1.

## Previous best
- *Crash faults, evacuation.* Three robots, one fault: between 5.233069 and 7.437011 [1, Table 1 and Theorem 3.2]. The other upper bounds for n = 2f+1 are from [1] as well (Table 1; asymptotic value 4+2 sqrt 2 in Theorem 2.2).
  All lower bounds were those of crash search, whose exact ratio is known for all f < n <= 2f+1 [2, Theorem 1]. Search is easier, since only one reliable robot has to reach the target.
- *Byzantine faults, search.* Three robots, one fault: between 5.233069 [2, remark after Theorem 1; first bound 3.93 in [3, Lemma 9]] and 7.437011 [1, Theorem 4.1; before that 8.653055, quoted there from [4]].
- [1] names better lower bounds for evacuation as an open problem.

## Result
Deterministic strategies; complete proofs in PROOF.md.

| n, f | 3, 1 | 5, 2 | 7, 3 | 9, 4 | n = 2f+1, f large |
|---|---|---|---|---|---|
| previous lower bound [2] | 5.2330 | 4.4343 | 4.0763 | 3.8701 | tends to 3 |
| **lower bound now** | **6.4128** | **5.6232** | **5.3034** | **5.1148** | **> 2+sqrt 5 = 4.2360** |
| previous upper bound for evacuation [1] | 7.4371 | 7.2538 | 7.2538 | 7.1470 | tends to 4+2 sqrt 2 = 6.8284 |

- Theorem A: these lower bounds, and bounds of the same kind for all n <= 2f+1, hold for evacuation with crash faults. For n = 2f+1 they also hold for search with at most f Byzantine faults.
  So for n = 2f+1 evacuation is harder than crash search by at least a fixed constant for every f.
- Theorem B: for three robots and one crash fault there is an evacuation strategy with ratio below 7.43108 (before: 7.437011). It is given by explicit decimals; the last step of the proof is a finite numerical evaluation at five levels.
  With groups of k robots it also works for (n, f) = (3k, 2k-1).

## Idea of the proof
A robot that reaches a point y too late must at least be near y when the (f+1)-st visitor arrives. This limits how long it can stay on the other side, and so which other distances it can serve. A counting argument shows that every distance x is served completely by at least 2f+2-n robots.
So some single robot serves at least the share (2f+2-n)/n of all distances on the logarithmic scale. The proof then shows that a single path cannot do this when the ratio is small.

## Scope and limits
- The gap stays open: 6.4128 to 7.43108 for three robots with one crash fault, 6.4128 to 7.437011 for Byzantine search with three robots.
- For three robots the argument about single paths cannot give more than about 6.4129 (numerical evidence in PROOF.md, Section 7).
- Randomised strategies are not covered. Theorem B is not claimed for Byzantine search.
- For n < 2f+1 with n/(2f+2-n) below about 1.86 the crash search bound [2] is still the better one.
- The constants of Theorem A follow by hand from concave functions of one variable, evaluated at a few points. The smallest margins are in the columns 3, 1 and 5, 2: the logarithms to be shown negative are at most -0.0001.
- Targets have |x| >= 1. In [1] schedules may start with infinitely many small turns and all x count, which can only raise the ratio, so the lower bounds hold there too.
- Not read: [4] (its bound is quoted from [1]), the thesis [5], the survey [6], and the journal versions of [2] and [3] (only the arXiv versions were read).
- To our knowledge the results are new. Not peer reviewed.

## Files
- PROOF.md: complete proofs.
- sim/ub_exact.py with sim/schedule_7431.txt: exact rational evaluation of the strategy of Theorem B. Usage: python3 ub_exact.py schedule_7431.txt
- sim/verify_constants.py: independent check of the constants of Theorem A in rational arithmetic; the proof does not depend on it.
- sim/test_lemmas.py: tests of the lemmas on random paths, support only. Usage: python3 test_lemmas.py SEED SECONDS. Case (a0) of Lemma 6 without (a1) did not occur in the samples and rests on the written proof only.

## References
1. Search and evacuation with a near majority of faulty agents. arXiv 2605.08355 (full version of a paper at ACDA 2021, doi 10.1137/1.9781611976830.20).
2. Lower bounds for searching robots, some faulty. arXiv 1707.05077 (PODC 2018; Distributed Computing, doi 10.1007/s00446-019-00358-y).
3. Search on a line by Byzantine robots. arXiv 1611.08209 (ISAAC 2016; International Journal of Foundations of Computer Science 2021, doi 10.1142/S0129054121500209).
4. Better upper bounds for searching on a line with Byzantine robots. Lecture Notes in Computer Science 2020, doi 10.1007/978-3-030-41672-0_9.
5. Search and rendezvous by mobile robots in continuous domains. Doctoral thesis, Carleton University 2021, doi 10.22215/etd/2021-14519.
6. A survey of the impact of knowledge on the competitive ratio in linear search. Lecture Notes in Computer Science 2024, doi 10.1007/978-3-031-74498-3_2.
