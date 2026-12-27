# Active learning from positive and unlabeled examples: the label complexity is linear in the disagreement coefficient

_26 December 2026_

Limits: stated as of v1 of [663] (arXiv, 2 February 2026); realizable setting, continuous distribution (no atoms), the unlabeled pool is free and set masses under the distribution are treated as known (as in [663]); the learner knows the disagreement coefficient θ; the lower bound is for VC dimension 1 and carries a logarithmic gap (ln θ against 1/ln θ). The agnostic setting and discrete distributions are not treated. For π < ε with unknown coin bias ω the factor ε/π in Theorem 3 is not shown to be necessary.

In active learning from positive and unlabeled examples [663] the learner has a free pool of unlabeled points and may query a point; a query returns "positive" if the label is 1 and an independent coin of bias ω succeeds, and nothing otherwise. With θ the disagreement coefficient (θ = sup over h in the class H and r > 0 of Pr[DIS(B(h, r))]/r), VC dimension d, and π = Pr[label = 1], [663] gives label complexity O(ln(1/ε) θ² (d ln θ + lnln(1/ε) + ln(1/δ))/ω) when π is known (Theorem 4.3) and an additional term of order θ d ln(θ/π)/(π² ω) when π and ω are unknown (Theorem 5.5); it has no lower bound for active PU learning and asks in Section 6 whether the dependence θ² is fundamental or can be reduced to θ.

## Result

| Quantity | Value |
|---|---|
| Previous best bound | O(ln(1/ε) θ² (d ln θ + lnln(1/ε) + ln(1/δ))/ω) [663], plus θ d ln(θ/π)/(π²ω) for unknown π, ω |
| This folder | O(ln(1/ε) θ (d ln 2θ + lnln(1/ε) + ln(1/δ))/ω); necessary up to ln² θ at d = 1, apart from the lnln(1/ε) and ln(1/δ) terms |

**Theorem 1 (π unknown, a lower bound w ≤ ω known).** With probability at least 1 − δ the error is at most ε after O(ln(1/ε) · θ · (d ln 2θ + lnln(1/ε) + ln(1/δ))/w) queries. There is no term in π. The same holds with θ replaced by θ_ε = max(1, sup over h in H and r ≥ ε of Pr[DIS(B(h, r))]/r) ≤ θ.

**Theorem 2.** The algorithm of [663] for known π (Algorithm 1 there), unchanged, has the same label complexity O(ln(1/ε) θ (d ln 2θ + lnln(1/ε) + ln(1/δ))/ω) with the disagreement coefficient θ of [663].

**Theorem 3 (π and ω unknown).** With β = min(1, π/ε) > 0 and θ known, with probability at least 1 − δ the error is at most ε after O(ln(1/ε) θ (d ln 2θ + lnln(1/ε) + ln(1/δ))/(ω β)) queries. For π ≥ ε this is the bound of Theorem 1: the term θ d ln(θ/π)/(π² ω) is not needed. The learner does not need to know whether π ≥ ε.

**Theorem 4 (lower bound at d = 1).** For all k ≥ 8, ω ∈ (0, 1] and ε ≤ 1/(8k) there are a distribution and a class with VC dimension 1 and k/2 ≤ θ ≤ k such that every learner with error at most ε and success probability above 1/2 on every target needs more than L k/(16 ω) queries in the worst case, where L = ⌊ln(1/(4ε))/ln(2k)⌋ ≥ 1; that is Ω(θ ln(1/ε)/(ω ln θ)), even when the distribution, π and ω are known.

The upper bound is a tighter count of the argument of [663]. After a round the version space V has positive rate p = Pr[label = 1 | DIS(V)] and mass Δ = Pr[DIS(V)]. The analysis of [663] asks for relative error 1/(8θ) on the positives (about dθ positives) and pays 1/(pω) ≤ 4θ/ω queries for each; but only an absolute missed mass Δ/(8θ) is needed, i.e. relative error 1/(8θp), which takes about dθp positives, and the factor p cancels: dθp · 1/(pω) = dθ/ω. The tree used for the lower bound has non-root nodes with cells of masses (1/(4k))(2k)^(−(j−1)) at depth j, so that locating the target needs a positive answer at every level and each level costs k/ω queries.

## Proof

See [proof.md](proof.md).

## Status and checks

Proof.paper: complete written proof (Theorems 1 to 4). No part is formalized in Lean. Exact-arithmetic tests found no violation in about 127,000 random small classes for the deterministic part of the round lemma and its consequences, exact optimal play on small trees stayed below the claimed success bounds, and a simulation of the algorithm on the tree class grew linearly in θ.
