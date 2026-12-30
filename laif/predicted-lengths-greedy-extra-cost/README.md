# Predicted job lengths: the greedy algorithm's extra cost is not within a constant factor of the best

Posted 2026-12-30.

## Result

| Question | Result | Status |
|---|---|---|
| Deterministic non-clairvoyant scheduling of n jobs on one machine, total completion time, with predicted lengths y. For robustness R, [1] gives the best consistency B_y(R) for each single prediction y by a linear program. Is the extra cost of the greedy algorithm of [2] always within a constant factor of the best extra cost? | No. For every integer R ≥ 5 there is a prediction with n = 3R jobs on which the greedy extra cost exceeds R/2 while the best extra cost at robustness R is below 11/2. The ratio of the two extra costs is therefore larger than R/11 = n/33, so no constant independent of R and n works. | Proof.paper |

Previous best: in [1] the question is stated as open (Section 11, item 5); in the numerical examples there (Section 10) the greedy extra cost is at most 14% larger than the best one, and Proposition 5 gives a four-job prediction, y = (1, 3, 4, 5) with R = 9/4, on which greedy is slightly worse than the best plan. To our knowledge the unbounded growth is new.

Scope. The extra cost of an algorithm on correct predictions is its cost minus the optimum Φ(y). Both extra costs are measured at the same robustness R and for the same y, so dividing both by Φ(y) does not change the ratio. The family has one value of n for each R. We do not decide whether the ratio stays bounded for a fixed R when n and y vary, and we give no upper bound on the ratio. The relative extra cost of both algorithms on the family is small (it tends to 0 as R grows, since greedy is c(R)-consistent with c(R) = 1 + O(1/R²) [2, Theorem D.6, Lemma F.2]); the statement is about their ratio.

## 1. Setting

There are n jobs with unknown lengths x and predicted lengths y_1 ≤ ... ≤ y_n, all available at time 0, one machine of rate 1 that may be shared and interrupted freely, cost Σ_j C_j. For known lengths the optimum is Φ(u) = Σ_j u_j + Σ_{a<b} min{u_a, u_b}. For a fixed prediction y, an algorithm has robustness R if its cost is at most R·Φ(x) for every x, and consistency c if its cost is at most c·Φ(y) when x = y.

By [1, Theorem 1] and Program (4) there, the best consistency for robustness R (with r_n ≤ R ≤ n, where r_n < 2) is B_y(R) = (optimal value of (4))/Φ(y), where (4) is: choose vectors u^1, ..., u^n with 0 ≤ u^1_j ≤ ... ≤ u^n_j ≤ y_j, u^i_j = y_j for j ≤ i, and H_i ≤ R·Φ(u^i) for all i, where H_i = T_1 + ... + T_{i-1} + (n − i + 1)·T_i and T_i = Σ_j u^i_j, minimizing Σ_i T_i. Here u^i is the service vector when job i completes on correct predictions and T_i is the completion time of job i. Because the machine is busy, T_i = Σ_j u^i_j, hence

  Σ_i T_i = Φ(y) + Σ_{i<j} u^i_j,

so the extra cost of a plan is E = Σ_{i<j} u^i_j, the service that jobs receive before the jobs ahead of them complete.

The greedy algorithm of [2, Algorithm 1] runs the jobs in predicted order as fast as the robustness invariant F(t) ≤ R·Φ(e(t)) allows, where e(t) is the service vector and F(t) the cost if everything stopped at t, and gives equal service to all waiting jobs otherwise. On correct predictions it completes the jobs in the order 1, ..., n, and all waiting jobs have a common service level ℓ(t) that never decreases [2, Lemmas B.1 and D.1]. The invariant holds at all times [2, Theorem C.1].

## 2. The family

Let R ≥ 5 be an integer, n = 3R, m = 2R − 1, h = 1/R², Y = R²/2. The prediction y has R jobs of length 1 followed by 2R jobs of length Y.

**Theorem.** (a) The greedy algorithm with robustness R has extra cost E_greedy > R/2 on y. (b) There is a feasible plan for (4) with extra cost E = 11/2 − 3/(2R) − 1/R² < 11/2, so the best extra cost is less than 11/2 (and it is positive because R < n, by [1, Theorem 1(c)]). (c) Hence E_greedy / E_best > R/11 (this exceeds 1 only for R > 11; the table in Section 6 shows ratios above 1 already for R = 9).

## 3. Proof of (a)

Let ℓ be the common level of the m = 2R − 1 waiting jobs at the moment T = T_{R+1} when job R + 1 (the first long job) completes. At this moment the service vector e has R ones, the value Y, and m entries equal to ℓ.

If ℓ ≥ 1, the extra cost is at least ℓ·m·R ≥ R(2R − 1) > R/2 by the last step below. Let ℓ < 1. Then T = R + Y + mℓ, since the machine has been busy since time 0 and the delivered service is Σ_j e_j. The invariant at this moment gives H_{R+1} ≤ R·Φ(e). Using T_a ≥ a for a ≤ R (each of the first R jobs has length 1) we get

  H_{R+1} ≥ R(R+1)/2 + 2R·(R + Y + mℓ),

and, by direct summation (sorted order: the m levels, the R ones, Y),

  Φ(e) = R(R+1)/2 + R + Y + ℓ·m·(2R + 1).

Inserting Y = R²/2 and cancelling, the invariant gives R² + R/2 ≤ ℓ·m·(R(2R + 1) − 2R) = ℓ·m·R(2R − 1), that is, ℓ·m ≥ (R + 1/2)/(2R − 1) > 1/2.

The extra cost counts service given to a job before all jobs ahead of it complete. From completion R + 1 on, each of the n − i jobs waiting at completion i has service at least ℓ, because the level does not decrease. So E_greedy ≥ ℓ·Σ_{i=R+1}^{n−1}(n − i) = ℓ·m(m + 1)/2 = ℓ·m·R > R/2. ∎

## 4. Proof of (b)

The plan: u^i_j = y_j for j ≤ i, u^i_j = h for j > i, except that at completion R + 1 the job R + 2 has service 1 (so u^i_{R+2} = h for i ≤ R, = 1 for i = R + 1, and = y_{R+2} for i ≥ R + 2). The vectors are monotone in i, the entries are at most y_j, and they equal y_j for j ≤ i.

Extra cost: the levels contribute h·n(n − 1)/2 and the unit of service contributes 1 − h, so E = h·n(n − 1)/2 + 1 − h = 11/2 − 3/(2R) − 1/R².

Feasibility of H_i ≤ R·Φ(u^i), where S_i = R·Φ(u^i) − H_i is the slack:

* i = R + 1: with the unit service the slack is exactly 7R/2 − 15/2 + 3/(2R) > 0. (With neither the unit service nor the levels h the deficit is R² + R/2; the unit service repays R(R + 2) − 2R = R²; the level terms repay the rest.)
* i = R + k, k ≥ 2: the slack equals (R³ − R)/2 + R²k − 2R² + (R²/4)·k·[(R + 1)k − 3R − 1] plus the terms from h and the unit of service, which total h·[R·q·(n − (q − 1)/2) − q(q + 1)/2 − n(n − 1)/2] − (1 − h) with q = n − i. Since R·q·(n − (q − 1)/2) ≥ q(q + 1)/2, this is at least −E > −11/2. The first part equals R(R − 1)/2 at k = 2 and is larger for k ≥ 3, and R(R − 1)/2 ≥ 10 for R ≥ 5.
* i ≤ R: the level-free part is (i/2)[(R + 1)i − 5R − 1], negative only for i ≤ 4 (values −2R, −3R + 1, −3R + 3, −2R + 6 at i = 1, 2, 3, 4), and the level part is 4.5R − 7.5 + {2/R, 3/R − 1/R², 3/R − 3/R², 2/R − 6/R²} for i = 1, ..., 4 and positive for i ≥ 5 (it is h·[R·q·(n − (q − 1)/2) − q(q + 1)/2 − n(n − 1)/2] with q = n − i ≥ 2R). The smallest slack is at i = 2: 1.5R − 6.5 + 3/R − 1/R² > 0 for R ≥ 4.

All slacks are positive for R ≥ 5, which is checked exactly in rational arithmetic for every R from 4 to 60 and for 80 and 100 (`sim/audit.py`, `sim/verify_family.py`). (The plan needs R ≥ 4.) ∎

(c) follows from (a) and (b).

## 5. Why greedy loses

Both algorithms have to repay the same deficit of about R² before the long jobs. The plan gives one unit of service to the next long job, which delays one job. Greedy spreads its extra service equally over the 2R − 1 waiting long jobs, which delays about R jobs on average. The argument in (a) uses only the invariant, the completion order and the common level, and the invariant holds for every R-robust deterministic algorithm [1, Lemma 6]. So the bound applies to every such algorithm that completes the jobs in predicted order and keeps the waiting jobs at a common level.

## 6. Numbers

Computed in exact arithmetic, rounded (greedy extra, plan extra E, ratio at least):

| R | n | greedy extra | plan extra | ratio ≥ |
|---|---|---|---|---|
| 9 | 27 | 6.9628 | 5.3210 | 1.309 |
| 10 | 30 | 7.4290 | 5.3400 | 1.391 |
| 20 | 60 | 12.2893 | 5.4225 | 2.266 |
| 40 | 120 | 22.2261 | 5.4619 | 4.069 |
| 100 | 300 | 52.1900 | 5.4849 | 9.515 |

The best extra cost (the linear program, floating point) is below the plan's; for R = 14 it is 4.03 against 9.35 for greedy. The greedy implementation reproduces the example of [1] (cost 26 + 196/143 for y = (1, 3, 4, 5), R = 9/4).

## Files

* `sim/audit.py`: a second exact implementation of greedy and the plan check, R = 2 to 60, with the example of [1] (about 3 s).
* `sim/verify_family.py`, `sim/core.py`: exact greedy, exact plan check, and the linear program (4) (needs scipy), the family for R from 9 to 100 (about 2 s).

## References

[1] S. Agrawal, Strongly optimal deterministic non-clairvoyant scheduling with predicted job lengths, Zenodo, 2026, record 25610919.
[2] Z. Benomar and V. Perchet, Pareto-optimal non-clairvoyant scheduling with predictions, arXiv:2610.32503, 2026.
