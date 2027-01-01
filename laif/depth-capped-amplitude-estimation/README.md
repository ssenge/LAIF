# Amplitude estimation with a depth cap: the sharp rms constant

_1 January 2027_

Amplitude estimation with a bounded circuit depth trades the number of oracle queries Q against the maximum number M of consecutive Grover iterations in one run. For estimation error ε the tradeoff Q·M = Θ(ε⁻² log(1/δ)) is known [1], and a lower bound Ω(log(1/δ)/(M ε²)) holds in the cosine-measurement model of [1] without an explicit constant. Reported constants for practical schedules are empirical [2]. This folder fixes the constant for the root-mean-square error.

## Result

Model. The amplitude is a = sin²θ with θ in a fixed interior range [t₀, π/2 − t₀]. A run applies n ≤ M Grover iterations and returns one bit with success probability sin²((2n+1)θ). A run of depth n ≥ 1 costs n queries and a run of depth 0 costs 1, the convention of [2]. Algorithms may be adaptive and randomized.

| | Statement | Status |
|---|---|---|
| A1 | Every algorithm satisfies M·Q·ε_rms² ≥ M²/(4(2M+1)²) − o(1), which tends to 1/16 | Proof.paper (van Trees inequality [3]) |
| B1 | An explicit two-stage adaptive protocol satisfies M·Q·ε_rms² ≤ (1/16)(1 + o(1)) as M → ∞ | Proof.paper |
| A2 | For confidence 1 − δ and 2ε < π/2 − 2t₀: M·Q·ε² ≥ (M/(16M+16+4/M))·α_δ², α_δ = π/2 − 2 arcsin √δ (at most π²/64) | Proof.paper |
| B2 | Same protocol: confidence 1 − δ at M·Q·ε² ≤ (z_δ²/16)(1 + o(1)), z_δ = Φ⁻¹(1 − δ/2) | Proof.paper (Berry–Esseen) |

For the rms error the lower and upper constants meet: the constant is 1/16 as M → ∞. For a quantile guarantee the proved lower constant α_δ²/16 and the proved upper constant z_δ²/16 differ by the factor z_δ²/α_δ² (3.06 at δ = 0.05); the sharp constant at fixed confidence is open, and so is a lower bound that grows like ln(1/δ) with an explicit constant.

The protocol first localizes θ to a window of width about 1/M with a coarse stage, then spends almost all queries at a depth near M chosen so that the window avoids the extrema of the fringe, where the estimator is linearized with explicit error terms.

## Scope and limits

- The lower bounds hold for every algorithm in the one-bit-per-run Grover-power model above. Schemes with extra ancillas, controlled operations or phase-estimation-type circuits are outside this model.
- The cost convention (depth n costs n) changes the constant by a fixed factor under the alternative convention of 2n+1 oracle calls per run; the statement above is for the first.
- The constant is sharp for the rms error and for M → ∞. For fixed small M and for θ within about 1/(2M+1) of 0 or π/2 only the stated non-asymptotic bounds hold.
- The localization stage of the protocol has large but explicit constants, so the (1 + o(1)) is asymptotic in ε → 0 at fixed M, M → ∞.

The full proofs are in `PROOF.md`. `sim/check_proof.py` checks the constants, the placement lemma by brute force, and simulates the estimator against the proved bound.

## Related work

The parallel-layers model of [4] measures depth as the number of layers of simultaneous queries and gives tight orders with absolute but unspecified constants; the setting here is sequential, with a cap M on the Grover depth of every run and explicit constants.

## References

[1] Optimal and Practical Amplitude Estimation at Any Depth, arXiv:2608.24434.
[2] Quantum amplitude estimation beyond power-of-two schedules, arXiv:2609.02715.
[3] R. D. Gill and B. Y. Levit, Applications of the van Trees inequality: a Bayesian Cramér–Rao bound, Bernoulli 1 (1995), 59–79.
[4] J. R. Higuchi, Two query layers for amplitude estimation and sharp parallel bounds for low-error quantum search. Zenodo, record 25154360, 2026.
