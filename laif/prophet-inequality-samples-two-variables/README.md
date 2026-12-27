# Prophet inequalities with two variables: three samples per variable give the best free-order ratio 4/5

_26 December 2026_

Limits: horizon n = 2 only; n = 3 and larger horizons are not treated. In free order, whether two samples per variable reach exactly 4/5 with a rule that uses the magnitudes of the values is undecided here: the least budget for 4/5 is 2 or 3 in general, and it is 3 for rules that use only labels and relative order. The least budget is also not determined for 0.0067 ≤ ε < 1/45 (1 or 2) and for 0 < ε < 1/500 (2 or 3). The i.i.d. rate is up to constant factors. The free-order bounds 4/5, 399/500, 0.793244 and 0.799994 use finite certificates that are checked in exact rational arithmetic. [701] is cited by its abstract, which states the ratio 4/5 for free order and (2+√2)/4 for i.i.d. pairs.

**Model.** Two independent nonnegative variables have unknown laws with 0 < E max < ∞; atoms are allowed. A learner with budget k may draw at most k samples from each law. This is a hard limit on every outcome, and the requests may be adaptive. It then sees the two online values one after the other, with their labels, accepts at most one, and decides at once. In **free order** the learner fixes the order from the samples and private randomness before any online value is seen; in **random order** the order is uniformly random; in the **i.i.d.** version the two laws are equal and the learner knows this. The benchmark is the expected maximum: the ratio is E[accepted value]/E[max], with the expectation also over samples and private randomness. Ties are broken by independent uniform marks attached to all samples and online values. For a target C, k(ε) is the least k for which one learner has ratio at least C − ε for all pairs of laws.

For n variables, [698] (free order) and [699] (random order) determine the number of samples per variable, Θ(min{n, 1/ε}) for small ε (in [698] also for large n), when the target is the infimum of the best ratios over all horizons, minus ε. Both ask in Section 12 how many samples are needed for the stronger target, the best ratio at the given horizon n minus ε. This folder treats the case n = 2 of that question, and adds the same question for i.i.d. pairs, which [698, 699] do not pose.

## Result

| Quantity | Free order, target 4/5 − ε | I.i.d. pair, target (2+√2)/4 − ε |
|---|---|---|
| Previous best bound | ratio 4/5 for known laws [701, 703], example from [702]; to our knowledge no sample count for this target | ratio (2+√2)/4 for known laws [701]; to our knowledge no sample count for this target |
| This folder | k(ε) ≤ 3 for all ε ≥ 0, so 3 samples give 4/5 with no loss; k(ε) ≥ 2 for ε < 0.0067 | k(ε) = Θ(log(1/ε)) |

**Theorem 1 (free order).** The best ratio for known laws is 4/5 (known [701, 703]). For the target 4/5 − ε with unknown laws:

1. k(ε) ≤ 3 for every ε ≥ 0: one explicit rule with three samples per variable has ratio at least 4/5 for all pairs of laws.
2. k(ε) ≤ 2 for ε ≥ 1/500, k(ε) ≤ 1 for ε ≥ 1/45, and k(ε) = 0 for ε ≥ 3/10.
3. For every learner, k(ε) ≥ 1 for 0 ≤ ε < 3/10 and k(ε) ≥ 2 for 0 ≤ ε < 0.0067.
4. For rules that use only the labels and the relative order of the values, the best ratio with one sample per variable is exactly 7/9, with two samples it is at most 0.799994 < 4/5, and with three samples it is 4/5.

The rule for 7/9: open the variable with the smaller sample with probability 2/3 and the other one with probability 1/3; accept the first value if and only if it exceeds both samples, and otherwise take the second.

**Theorem 2 (random order; the rule and its ratio are known [700]).** The best ratio for known laws is 3/4, and one sample per variable attains it: accept the first value if and only if it exceeds both samples, and otherwise take the second. So for the target 3/4 − ε, k(ε) = 1 for 0 ≤ ε < 1/4 and k(ε) = 0 for ε ≥ 1/4. The rule is in [700] (Section 2.1 and Appendix A.3), for a stronger two-sided model. It is included with a short proof and an example for known laws that gives the upper bound 3/4.

**Theorem 3 (i.i.d. pairs).** For the target (2+√2)/4 − ε, k(ε) = Θ(log(1/ε)) as ε → 0. For every finite budget the worst-case ratio is strictly below (2+√2)/4. In explicit form, N = 2k ≥ 1200 pooled samples give ratio at least (2+√2)/4 − 1.45 e^(−0.045 N), and ratio at least (2+√2)/4 − ε with 0 < ε ≤ 0.06 needs N ≥ ln(1/(31ε))/ln(1+√2).

**What is known and what is added.** Known: the ratio 4/5 in free order [701, 703] with its matching example [702], the ratio (2+√2)/4 for i.i.d. pairs [701] (lower bound also in [703]), the one-sample rule with ratio 3/4 in random order [700], and the bound 1/2 for learners without samples, whose argument is in [699] (end of Section 11). [701] also gives (Theorem 4, Section 8.1) a finite-query bound: 3200n² + 1 nonadaptive replies per item about its distribution function, given a scale estimate, for a target Γ* + Ω(1/n), where Γ* ≈ 0.7454 is the constant over all horizons; this is query access to the distributions and not samples, and [701] contains no sample count for the target 4/5 − ε. Added here, to our knowledge: the sample counts in free order for n = 2, the value 7/9 for one sample with order-only rules, the lower bounds for one sample (all learners) and two samples (order-only rules), and the rate log(1/ε) for i.i.d. pairs.

**Idea.** The ratio ρ follows from the inequality Pr(reward > t) ≥ ρ Pr(max > t) for all t. For an order-only rule with k samples this is a statement about the order of a few independent draws of each label, and it is proved by writing the difference as squares plus nonnegative terms. The lower bound for all learners with one sample uses values on a two-scale lattice, where a learner can be made invariant under rescaling, and then a finite duality argument. In the i.i.d. case the best threshold for known laws sits at one fixed quantile. A randomized choice between two neighbouring order statistics of the samples has exactly the right mean quantile, so only exponentially rare deviations cost anything. Conversely, two laws whose N samples look the same with probability (√2−1)^N need different decisions.

## Proof

See [proof.md](proof.md).

## Status and checks

Proof.paper: complete written proof (Theorems 1 to 3), with exact rational certificates for the finite parts of Theorem 1. No part is formalized in Lean.

The folder [certificates](certificates/) contains the data and short verifiers in Python (standard library only, rational arithmetic, seconds each):

- `verify_upper.py` with `certificate_FO_k3.json` (three samples, 4/5) and `certificate_FO_k2.json` (two samples, 399/500). It checks that the rule is feasible, that 15 matrices are positive definite and that 630 linear inequalities hold. The three-sample rule is printed in proof.md; the two-sample rule is given in its certificate file.
- `lower_all.py` with `lower_all_k1.json`: every learner with one sample per variable has ratio below 0.793244.
- `lower.py` with `lower_k2.json`: every order-only rule with two samples per variable has ratio below 0.799994.
- `table_one_sample.py`: the table in the proof of the ratio 7/9.
