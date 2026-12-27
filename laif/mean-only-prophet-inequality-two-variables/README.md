# Mean-only prophet inequality with two i.i.d. offers: the best ratio is between 0.8526 and 0.8526984

_27 December 2026_

Limits: n = 2 only. The two offers are independent, nonnegative and have the same unknown distribution. The player knows only n and the expected maximum, and may randomize. The benchmark is the expected maximum. The best randomized ratio is enclosed in an interval of width below 0.0001, not given in closed form. Nothing is claimed for n ≥ 3, and the asymptotic constant is not changed. This is a minor result.

In the i.i.d. prophet inequality a player sees n independent offers from the same distribution one by one, may accept one of them at the moment it arrives, and compares the expected accepted value with the expected maximum. In the mean-only model of [739] the player knows n and the expected maximum, but not the distribution. The source [739] guarantees the ratio 0.7419 for every n. It also shows that for all n from some n₀ on, every randomized, history-dependent rule stays below β* = 0.7454403..., the optimal constant for a known distribution, by a fixed positive amount (Theorem C.2 there). For finite n and a known distribution the sharp ratios are classical [740]; for n = 2 the value is (2 + √2)/4 = 0.85355... ([701], Theorem 6). This page treats the smallest case, n = 2, of the mean-only model.

## Result

Let V₂ be the best ratio that a randomized rule can guarantee for n = 2 when it knows only n and the expected maximum.

| Quantity | Value |
|---|---|
| Previous best bound on V₂ | 0.7419 ≤ V₂ ≤ (2 + √2)/4 = 0.85355... (lower bound: the guarantee of [739] for every n; upper bound: the value for a known distribution [701, 740]) |
| This folder | 0.8526 ≤ V₂ ≤ 0.8526984 |
| This folder, deterministic rules | exactly 5/6 = 0.83333... |

**Theorem 1.** 0.8526 ≤ V₂ ≤ 0.8526984. In particular V₂ < (2 + √2)/4: with two offers, knowing only the expected maximum instead of the distribution costs between 0.00085 and 0.00096.

**Theorem 2.** The best ratio that a deterministic rule can guarantee for n = 2 is exactly 5/6. It is attained by accepting the first offer when it is at least 2/3 of the expected maximum, and also by the strict version of this rule.

Theorem 2 covers all deterministic rules, not only thresholds. The two theorems together show that randomization gains more than 0.019 here. To our knowledge the bounds of Theorem 1 are new. Theorem 2 has a short elementary proof, and its value may be known informally.

The rule behind the lower bound accepts the first offer x with a probability a(x/E[max]), where a is an explicit continuous, nondecreasing, piecewise linear function that reaches 1 at 0.828. The upper bound uses 66 explicit distributions with rational probabilities, completed by a rare large value as in Lemma C.1 of [739], such that every rule falls to the bound, up to an arbitrarily small error, on at least one of them.

For large n the picture is the one of [739]: the best ratio of history-dependent mean-only rules is at least 0.7419 and, for all n ≥ n₀, below β* = 0.7454403....

## Proof

See [proof.md](proof.md).

## Certificates

The folder [certificates](certificates) contains all data used by Theorem 1, about 100 KB in total.

- [cert_n2_lower.json](certificates/cert_n2_lower.json): the rule a (146 rational nodes `t` and values `a`), the target 0.8526, and 27 intervals that cover all values in [0, 1] of the parameter α of the proof, each with its rational multipliers `lam` and `u`.
- [cert_n2_upper.json](certificates/cert_n2_upper.json): 122 rational support points `x`, 66 distributions `laws` (integer numerators over the common denominator `den`) and their rational `weights`.
- [verify_n2.py](certificates/verify_n2.py): checks both files with exact fractions and the Python standard library only. It runs in about a second and prints the least certified value 0.852605... for the lower bound and U = 0.85269830... for the upper bound. It also confirms 5/6 < 0.8526 and U < (2 + √2)/4.

Run in the folder `certificates`:

```
python verify_n2.py cert_n2_lower.json cert_n2_upper.json
```

## Status and checks

Proof.paper: complete written proof (Theorems 1 and 2). Theorem 1 uses two exact rational certificates, which the script above verifies without floating-point arithmetic. Theorem 2 is proved by hand. No part is formalized in Lean.
