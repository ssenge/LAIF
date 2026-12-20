# A sharp density threshold for Gaussian NTRU keys over power-of-two cyclotomic rings

1 December 2026

## Result

Let n ≥ 2 be a power of two, K = Q[x]/(x^n + 1) and R = Z[x]/(x^n + 1). For h ∈ R/qR the NTRU lattice of h is M_h = {(u, v) ∈ R² : v ≡ uh mod q}. By [1, Corollary 13.8], a quantum algorithm of [1] computes the saturated rank-one submodule of M_h that contains a key (f, g) ∈ M_h whenever

  GM(f, g) := Nm(f f̄ + g ḡ)^{1/n} < q,     (★)

the geometric mean of the n complex embeddings of f f̄ + g ḡ. In [1] it is noted that (★) holds when ‖(f, g)‖ < √q (coefficient norm). The theorem below gives the exact range of Gaussian key widths for which (★) holds.

**Theorem 1.** Let f, g ∈ R[x]/(x^n + 1) have independent N(0, σ²) coefficients, with σ = c·√(q/(2n)) for a constant c > 0. Then for every ε > 0

  P( |ln(GM(f, g)/q) − ln(c² e^{1−γ}/2)| ≥ ε ) ≤ (π²/3 − 2)/(n ε²),

where γ is the Euler-Mascheroni constant. Hence, as n → ∞, (★) holds with probability tending to 1 if c < c* and tending to 0 if c > c*, where

  c* = √(2 e^{γ−1}) = 1.14474…

Keys of width c have ‖(f, g)‖² / q → c² in probability, so Theorem 1 covers Gaussian keys up to norm about 1.1447·√q, beyond the norm √q at which (★) follows from the norm bound.

**Corollary 2 (Falcon parameters).** The key generation of Falcon [2] samples f and g with discrete Gaussian coefficients of width σ_{f,g} = 1.17·√(q/(2n)), q = 12289, n ∈ {512, 1024}, so c = 1.17 and GM/q → 1.17² e^{1−γ}/2 = 1.0446 for continuous Gaussians. In samples of rounded Gaussian keys, (★) holds for these fractions:

| n | all sampled keys | keys passing the test ‖B‖_GS ≤ 1.17·√q of [2] |
|---|---|---|
| 512 | 481 / 3000 | 7 / 301 |
| 1024 | 185 / 3000 | 1 / 163 |

The table is a numerical illustration. In the continuous Gaussian model with c = 117/100 and q = 12289 the success probability is bounded in Lean: for n a power of two, n ≥ 2, the probability of (★) is at most 1500/n (`falcon_success_le`) and at most exp(−n/3000) (`falcon_success_chernoff`), which gives 0.843 at n = 512 and 0.711 at n = 1024 (see the Lean section).

## Proof of Theorem 1

For the power-of-two cyclotomic field K, the map f ↦ (Re σ_j(f), Im σ_j(f))_{j = 1, …, n/2}, over one embedding σ_j from each pair of complex conjugate embeddings, is √(n/2) times an orthogonal map of R^n. Hence the 2n numbers Re σ_j(f), Im σ_j(f), Re σ_j(g), Im σ_j(g) are independent N(0, nσ²/2), and

  X_j := σ_j(f f̄ + g ḡ) = |σ_j(f)|² + |σ_j(g)|² = nσ² Γ_j,

with Γ_j independent Gamma(2, 1) variables (a χ² variable with 4 degrees of freedom is 2·Gamma(2, 1)). Each X_j appears twice among the n embeddings, so

  ln GM = ln(nσ²) + (2/n) Σ_{j ≤ n/2} ln Γ_j.

For Γ ~ Gamma(2, 1), E ln Γ = ψ(2) = 1 − γ and Var ln Γ = ψ′(2) = π²/6 − 1, where ψ is the digamma function. With nσ² = c²q/2, the mean of ln(GM/q) is ln(c² e^{1−γ}/2) and its variance is 2ψ′(2)/n = (π²/3 − 2)/n; the bound follows from Chebyshev's inequality. For c < c* the centre ln(c² e^{1−γ}/2) is negative, so (★) holds outside an event of probability O(1/n); for c > c* the centre is positive and (★) fails outside such an event. ∎

Modules `lean/U06X_Main` and `U06X_Generic`: Theorem 1 (a) and (b) in the form `theorem_one_a` (the probability bound for every ε > 0, from `GammaLogMoments`) and `theorem_one_b` (the limit statement for a key sequence, from `GammaLogMoments` and a key-sequence hypothesis), with the bound GM ≤ ‖(f, g)‖² for even n (`GM_le_pairSq`) and the limit of a bound of order 1/nᵢ (`U06X_Generic`).

Modules `lean/U06Z_Trigamma`, `U06Z_Second`, `U06Z_Bridge`, `U06Z_Main`, `U06Z_Final`, `U06Z_FinalT1` and `U06ZAxioms`, `U06ZAxiomsT1` (standard axioms only): `GammaLogMoments_proved : NtruThreshold.GammaLogMoments`, that is E ln Γ = 1 − γ and Var ln Γ = π²/6 − 1 for the density x e^{−x} on (0, ∞), proved from Mathlib. The first two moments come from the Mellin transform of the Gamma function (`U06Z_Second`, `U06Z_Bridge`: `deriv_Gamma_eq_mellin`, `I1_val`, `I2_val`); the second needs the trigamma function, defined in `U06Z_Trigamma` as `deriv digamma`, with trigamma(1/2) = π²/2 (`trigamma_half`), trigamma(1) = π²/6 (`trigamma_one`) and trigamma(2) = π²/6 − 1 (`trigamma_two`). `U06Z_Final` restates the theorems with no `GammaLogMoments` argument: `ntru_density_threshold_of_proved`, `ntru_nonvacuous_of_proved`, `U06X.theorem_one_a_of_proved` and `U06X.theorem_one_b_of_proved`; `U06Z_FinalT1` gives `ntru_threshold_below_of_proved` and `ntru_threshold_above_of_proved` for the two sides of c*. Instance and failing-case lemmas: `ntru_nonvacuous_of_proved` (the bound on the product space of 2n independent Gaussian coordinates), `first_moment_ne_euler` (the first moment 1 − γ differs from γ) and `second_moment_pos` (the variance value is positive).


## Numerical checks

`sim/threshold_check.py` asserts the closed form of c* and the limit 1.0446, samples continuous Gaussian keys for c ∈ {1.10, 1.13, 1.16, 1.20} and n up to 16384 (output in `sim/out_threshold_check.txt`; at n = 16384 the fractions are 1, 1, 0, 0), and samples rounded Gaussian keys with the parameters of Corollary 2.

## Status

Theorem 1: Lean, with the log-moments of the Gamma(2, 1) law proved (`GammaLogMoments_proved`, E ln Γ = 1 − γ and Var ln Γ = π²/6 − 1, the values ψ(2) and ψ′(2) of the digamma and trigamma functions); checked by script. Corollary 2: the bounds P((★)) ≤ 1500/n and P((★)) ≤ exp(−n/3000) for continuous Gaussian keys with c = 117/100 are Lean theorems (`falcon_success_le`, `falcon_success_chernoff`); the table of rounded Gaussian keys is numerical. The samples use rounded Gaussians, not the exact discrete Gaussian sampler of [2], and do not check the invertibility of f modulo q or the existence of the completion of the key basis.

## Lean

`lean/` (Lean 4.36.0-rc1, Mathlib revision pinned in `lean/lakefile.toml`; only `propext`, `Classical.choice` and `Quot.sound`, listed in `lean/axioms.txt`). Here `GM n f g` is the n-th root of the product over the n embeddings of |σ_j(f)|² + |σ_j(g)|².

- `ntru_density_threshold` (Theorem 1): for n ≥ 2 a power of two, independent N(0, c² q/(2n)) coefficients of f and g, and every ε > 0, P(|ln(GM/q) − ln(c² e^{1−γ}/2)| ≥ ε) ≤ (π²/3 − 2)/(n ε²). `ntru_density_threshold_of_proved` states it with no `GammaLogMoments` argument. The statements without that hypothesis are the `_of_proved` forms: `ntru_density_threshold_of_proved`, `ntru_threshold_below_of_proved`, `ntru_threshold_above_of_proved`, `U06X.theorem_one_a_of_proved`, `U06X.theorem_one_b_of_proved` and `ntru_nonvacuous_of_proved`. The forms with the argument `hΓ : GammaLogMoments` (`ntru_density_threshold`, `ntru_nonvacuous`, `theorem_one_a`, `theorem_one_b`, `ntru_threshold_below`, `ntru_threshold_above`, `ntru_fail_prob_below`, `ntru_success_prob_above` and the limit statements `ntru_log_gm_tendsto`, `ntru_limit_one`, `ntru_limit_zero`, `ntru_limit_iff`, `ntru_limit_one_instance`, `ntru_limit_wrong_side`) are the same statements with the two log-moments as an argument; `GammaLogMoments_proved` supplies it in every case.
- `embedding_parseval`: for even n, the embeddings of the odd roots of x^n + 1 give n/2 times the coefficient inner product (the orthogonality used in the proof), with `embedding_parseval_odd_false` showing that evenness is needed.
- `chebyshev_step`: Chebyshev's inequality for the average of m independent log-Gamma terms with the stated mean and variance.
- `threshold_algebra`: c² e^{1−γ}/2 < 1 exactly when c < √(2 e^{γ−1}).
- Instances: `ntru_hyp_satisfiable` (the probability space with independent N(0, c² q/(2n)) coordinates exists), `ntru_nonvacuous` (the theorem applied to it) and `ntru_bound_content` (the bound is positive and below 1 for ε = 1).

**Model assumption:** the key model, stated in the hypotheses of Theorem 1 (`hind`, `hlaw`) and of the limit statements (`KeySeqHyp`): the 2n coefficients of f and g are independent N(0, c² q/(2n)). This is a Gaussian key model, not the ternary or discrete Gaussian key distribution of a deployed scheme; instances are `gaussKey_exists` and `ntru_hyp_satisfiable`.
 The Lean statement covers the probability bound of Theorem 1 (`NtruMain`) and, in `NtruLimits`, the limit statements for sequences of Gaussian key models: `ntru_log_gm_tendsto` (the log of GM/q converges in law to the stated limit), `ntru_limit_one`, `ntru_limit_zero` and the equivalence with c < c* (`ntru_limit_iff`), with the instance `ntru_limit_one_instance` and the failure on the wrong side of the threshold (`ntru_limit_wrong_side`). The table of rounded Gaussian keys in Corollary 2 and the script are not formalized. `GammaLogMoments` (ψ(2) = 1 − γ and ψ′(2) = π²/6 − 1) is a theorem, `GammaLogMoments_proved`. The limit statements of `NtruLimits` take it as the argument `hΓ`; the `_of_proved` forms of the modules `U06M2_*` have no such argument.

Module `U06T1_Limit`: the threshold constant c* = √(2 e^{γ−1}) of Theorem 1 as a standalone definition with its algebraic characterisation.

Modules `U06R_Moment`, `U06R_Chebyshev`, `U06R_Main` (`normSq_mean_var`, `norm_sq_concentration`, `norm_concentration`, `norm_ge_threshold`): the remark after Theorem 1 on the norm of a Gaussian key. For 2n independent N(0, c²q/(2n)) coefficients (n ≥ 1), the squared norm ‖(f,g)‖² has mean c²q and variance 2c⁴q²/(2n) (from the fourth Gaussian moment 3v², proved from the derivatives of the Gaussian density), Chebyshev's inequality gives concentration of ‖(f,g)‖²/q around c² and of ‖(f,g)‖/√q around c, and hence the probability that the norm exceeds a threshold below c√q tends to 1. The decimal value of c* is bounded in `U06M1_Numerics` (`cStar_bounds`).

Modules `U06M1_Gamma`, `U06M1_Numerics`, `U06M1_Main` and `U06M1Axioms` (standard axioms only): Corollary 2 for the Falcon parameters in the continuous Gaussian model. `U06M1_Gamma` and `U06M1_Numerics` prove the numerical constants from Mathlib: `eulerGamma_bounds` (0.572 < γ < 0.583), `exp_one_sub_gamma_bounds` (bounds for e^{1−γ}), `cStar_bounds` (1.14 < c* < 1.15), `falcon_centre_bounds` (0.03 < ln(c² e^{1−γ}/2) < 0.1 at c = 117/100) and `falcon_ratio_bounds` (1.03 < GM/q limit < 1.06). `falcon_success_le`: for every probability space, n ≥ 2 a power of two, q > 0 and independent N(0, (117/100)² q/(2n)) coefficients of f and g, P(GM < q) ≤ 1500/n; it applies `ntru_density_threshold` with `GammaLogMoments_proved`, and the case GM = 0 (where ln 0 = 0 in Lean) is treated separately. The constant 1500 lies above the Chebyshev value of about 677 from the centre bound. `falcon_limit_zero`: P(GM < q) tends to 0 along key sequences with c = 117/100. Instance: `falcon_success_le_nonvacuous` (n = 2048 on the product Gaussian space). Failing case: `falcon_bound_fails_c_one` (at c = 1 the probability eventually exceeds 1500/n along a key sequence). The statement is for continuous Gaussian keys; discrete Gaussian sampling and the key test of [2] are not covered.

Modules `U06W1_Gamma`, `U06W1_Mgf`, `U06W1_Main` and `U06W1Axioms` (standard axioms only): an exponential bound for Corollary 2. `falcon_success_chernoff`: for n ≥ 2 a power of two, q > 0 and independent N(0, (117/100)² q/(2n)) coefficients of f and g on any probability space (the hypotheses of `falcon_success_le`), P(GM < q) ≤ exp(−n/3000). The proof is the Chernoff method for the average of the log-Gamma terms: `chernoff_general` bounds the probability by exp(s m b) Γ(2−s)^m for s in (0, 2), with Markov's inequality and the moment generating function E Γ^{−s} = Γ(2−s) of the Gamma(2, 1) law, and is taken at s = 1/25. The constants are `log_gamma_two_sub_le` (ln Γ(2−s) ≤ −s(1−γ) + 7s²/20 for s ≤ 1/25), `centre_log_le` (−ln(117²/(2·100²)) ≤ 0.38) and `exponent_le` (the exponent is at most −1/1500). It adds no hypothesis and replaces the bound 1500/n by an exponentially small one. Numerical values: exp(−512/3000) < 0.85 (`falcon_chernoff_512`) and exp(−1024/3000) < 0.72 (`falcon_chernoff_1024`). Instances: `falcon_success_chernoff_nonvacuous` (n = 2048 on the product Gaussian space) and the two degree lemmas. Failing case: `falcon_chernoff_fails_c_one` (at c = 1 the bound exp(−n/3000) is false for large n along a key sequence) and `log_two_gt_psi_two` (1 − γ < ln 2). The statement is for continuous Gaussian keys; discrete Gaussian sampling and the key test of [2] are not covered.

Modules `U06M2_Limits`, `U06M2_T1`, `U06M2Axioms` and `U06M2AxiomsT1` (standard axioms only): the limit theorems restated without the `GammaLogMoments` argument, with no moment argument in the statements: `ntru_log_gm_tendsto_of_proved`, `ntru_limit_one_of_proved`, `ntru_limit_zero_of_proved`, `ntru_limit_iff_of_proved` (on `NtruLimits`), `ntru_fail_prob_below_of_proved` and `ntru_success_prob_above_of_proved` (on `U06T1_Limit`). Instances: `ntru_limit_one_instance_of_proved` and `ntru_limit_iff_of_proved_instance`; failing case: `ntru_limit_wrong_side_of_proved` (for c = 2 > c* the limit is 0 and not 1). `NtruLimits` and `U06T1_Limit` both define `NtruThreshold.cStar` (with the same text), so they cannot be imported into one file; the axiom listing is therefore split into `U06M2Axioms` and `U06M2AxiomsT1`.

## References

1. Anthropic. Galactic quasi-polynomial quantum algorithms for integral and module lattices. November 2026. https://github.com/anthropics/formal-math/tree/main/lattices (commit 487d559), papers/01-quasi-polynomial-quantum-algorithms.pdf.
2. P.-A. Fouque, J. Hoffstein, P. Kirchner, V. Lyubashevsky, T. Pornin, T. Prest, T. Ricosset, G. Seiler, W. Whyte, Z. Zhang. Falcon: Fast-Fourier lattice-based compact signatures over NTRU. Specification v1.2 (2020).

## Use of AI

Claude Opus 5.5 (Anthropic) was used to derive the threshold, write the scripts and draft the text.
