# Optimal stopping from expected maxima, four offers: a second mean strictly helps

Posted 2026-12-27.

## Result

| Question | Result | Status |
|---|---|---|
| Four i.i.d. offers from an unknown law; the gambler knows μ₄ (the expected maximum of the four offers); does knowing also μ₂ strictly improve the worst-case ratio? (the question left open in [1] for even horizons) | yes: with μ₄ = 1, P₄({4}) ≤ 0.80112612 < 0.80113 ≤ P₄({2,4}); the value with full information is about 0.80121 | upper bound: exact rational certificate; lower bound: computer-assisted certificate (stored dual multipliers, integer coefficients, floating-point grid minima with a priori rounding bounds) |

Scope. Horizon n = 4 only; the question for all even n is not settled. The gap between the two certified values is 3.9 · 10⁻⁶ and the exact value of P₄({2,4}) lies between 0.80113 and about 0.80121.
As of v1 of the source, with Hexagon listings and the web searched; coverage of other preprint servers is pending.

## Model

Offers X₁, ..., X₄ are i.i.d. nonnegative from an unknown law F. Write μ_j = E max(X₁, ..., X_j). The gambler observes the offers one at a time and stops at one of them (rules may be randomized and adaptive); the last offer is taken
if no earlier one was. For a set S of known means, P₄(S) is the largest guarantee, over rules, of the worst ratio E[X_τ]/μ₄ over all laws with the given means; we scale μ₄ = 1.
For n = 2 the value is (2 + √2)/4 = 0.85355 with both means known [1]; the one-mean value there is at most 332/389 = 0.85347 in [1], and a prior on 11 laws gives 0.85278, so the value in [1] is not tight (not part of the checks below).

## Upper bound for one mean: 0.80112612

Choose a prior on 15 laws on 16 common support points (file `sim/ub4.json`). Each law has a base part with expected maximum M_i ≤ 1 and, with probability q → 0 per offer, a huge value that raises the expected maximum of four offers to exactly 1
(value (1 − M_i)/4 per draw seen in the limit, as in the corresponding device of [1]); for finite q the laws are genuine distributions with μ₄ = 1. For every rule the worst-case ratio is at most its expected ratio under the prior,
so the best worst-case ratio is at most the Bayes value of the prior. The Bayes-optimal adaptive rule conditions on the posterior over the 15 laws; exact backward induction over the multisets of rejected offers gives 0.8011261136...
(`python sim/cert_ub.py check sim/ub4.json`; an independent exact computation over ordered histories, also with finite q = 10⁻⁹, gives 0.801126114369 < 0.80112612: `sim/exact_upper_bound.py`).

## Lower bound for two means: 0.80113

Scale μ₄ = 1 and put ρ = μ₂. For ρ ≤ 0.505 take the first offer larger than 1: the guarantee is at least (1 − √(2ρ − 1))² ≥ 0.81, and for ρ ≥ 0.91 a cost recursion gives at least 0.8059 (these are the bounds of [1]). For 0.505 ≤ ρ ≤ 0.91 use the rule with independent random thresholds C₁ > C₂ > C₃ that depend on ρ only:
accept the first offer above the current threshold, and always accept the fourth. With a_t = P(X < C_t) and S_t = Π_{i<t} a_i the reward is Σ_t S_t E[X; X ≥ C_t] (C₄ = 0), which is linear in 1 − F for fixed a.
The constraints on F are ∫(1 − F²) = ρ, ∫(1 − F⁴) = 1, E(1 − F(C_t −)) = 1 − a_t and monotonicity (used through the moments 1, 2, 4 between neighbouring cells). The Lagrange multipliers are multi-affine in a (the multiplier of step t does not depend on a_t, the one of the
four-offer constraint does not depend on a₁), so for fixed values of F the Lagrangian is multi-affine in (a, ρ) and its minimum over a box is attained at the corners. A branch and bound over (a, ρ)-boxes closes 133 contiguous ρ-intervals covering [0.505, 0.91] with 2,828 leaf boxes, each with a stored dual certificate (multipliers rounded to multiples of 2⁻⁴⁰).

## Checks

- `sim/verify.py 0 133` (after `tar xzf sim/leaf.tar.gz` in `sim/`; about 2 seconds) checks all 133 interval certificates with exact integer coefficients; floating point is used only for the grid minima of the quartics, with an a priori rounding bound, and the cover of the ρ-range and of each box is checked exactly.
  The minimum certified bound is 0.80113006 ≥ 0.80113. Corrupted thresholds or multipliers lower the bound to about 0.796 to 0.798, and a removed leaf is detected.
- `sim/gen.py` regenerates the certificates by rerunning the branch and bound (`sim/bb2.py`, `sim/cover.jsonl`).
- Random laws and a local search over laws against the rule found no law below 0.8011664 (the worst reward found, at ρ = 0.6129, lies above the certified 0.80113).

## References

[1] Optimal stopping from expected maxima, Hexagon 2612.02574, 2026.
