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

Theorem 1: Lean, with the log-moments of the Gamma(2, 1) law proved (`GammaLogMoments_proved`, E ln Γ = 1 − γ and Var ln Γ = π²/6 − 1, the values ψ(2) and ψ′(2) of the digamma and trigamma functions); checked by script. Corollary 2: numerical. The samples use rounded Gaussians, not the exact discrete Gaussian sampler of [2], and do not check the invertibility of f modulo q or the existence of the completion of the key basis.

## Lean

`lean/` (Lean 4.36.0-rc1, Mathlib revision pinned in `lean/lakefile.toml`; only `propext`, `Classical.choice` and `Quot.sound`, listed in `lean/axioms.txt`). Here `GM n f g` is the n-th root of the product over the n embeddings of |σ_j(f)|² + |σ_j(g)|².

- `ntru_density_threshold` (Theorem 1): for n ≥ 2 a power of two, independent N(0, c² q/(2n)) coefficients of f and g, and every ε > 0, P(|ln(GM/q) − ln(c² e^{1−γ}/2)| ≥ ε) ≤ (π²/3 − 2)/(n ε²). `ntru_density_threshold_of_proved` states it with no `GammaLogMoments` argument. The statements without that hypothesis are the `_of_proved` forms: `ntru_density_threshold_of_proved`, `ntru_threshold_below_of_proved`, `ntru_threshold_above_of_proved`, `U06X.theorem_one_a_of_proved`, `U06X.theorem_one_b_of_proved` and `ntru_nonvacuous_of_proved`. The forms with the argument `hΓ : GammaLogMoments` (`ntru_density_threshold`, `ntru_nonvacuous`, `theorem_one_a`, `theorem_one_b`, `ntru_threshold_below`, `ntru_threshold_above`, `ntru_fail_prob_below`, `ntru_success_prob_above` and the limit statements `ntru_log_gm_tendsto`, `ntru_limit_one`, `ntru_limit_zero`, `ntru_limit_iff`, `ntru_limit_one_instance`, `ntru_limit_wrong_side`) are the same statements with the two log-moments as an argument; `GammaLogMoments_proved` supplies it in every case.
- `embedding_parseval`: for even n, the embeddings of the odd roots of x^n + 1 give n/2 times the coefficient inner product (the orthogonality used in the proof), with `embedding_parseval_odd_false` showing that evenness is needed.
- `chebyshev_step`: Chebyshev's inequality for the average of m independent log-Gamma terms with the stated mean and variance.
- `threshold_algebra`: c² e^{1−γ}/2 < 1 exactly when c < √(2 e^{γ−1}).
- Instances: `ntru_hyp_satisfiable` (the probability space with independent N(0, c² q/(2n)) coordinates exists), `ntru_nonvacuous` (the theorem applied to it) and `ntru_bound_content` (the bound is positive and below 1 for ε = 1).

**Model assumption:** the key model, stated in the hypotheses of Theorem 1 (`hind`, `hlaw`) and of the limit statements (`KeySeqHyp`): the 2n coefficients of f and g are independent N(0, c² q/(2n)). This is a Gaussian key model, not the ternary or discrete Gaussian key distribution of a deployed scheme; instances are `gaussKey_exists` and `ntru_hyp_satisfiable`.
 The Lean statement covers the probability bound of Theorem 1 (`NtruMain`) and, in `NtruLimits`, the limit statements for sequences of Gaussian key models: `ntru_log_gm_tendsto` (the log of GM/q converges in law to the stated limit), `ntru_limit_one`, `ntru_limit_zero` and the equivalence with c < c* (`ntru_limit_iff`), with the instance `ntru_limit_one_instance` and the failure on the wrong side of the threshold (`ntru_limit_wrong_side`). The numerical Corollary 2 and the script are not formalized. `GammaLogMoments` (ψ(2) = 1 − γ and ψ′(2) = π²/6 − 1) is a theorem, `GammaLogMoments_proved`. The limit statements of `NtruLimits` still take it as the argument `hΓ`; applying them to `GammaLogMoments_proved` gives them with no hypothesis.

Module `U06T1_Limit`: the threshold constant c* = √(2 e^{γ−1}) of Theorem 1 as a standalone definition with its algebraic characterisation.

Modules `U06R_Moment`, `U06R_Chebyshev`, `U06R_Main` (`normSq_mean_var`, `norm_sq_concentration`, `norm_concentration`, `norm_ge_threshold`): the remark after Theorem 1 on the norm of a Gaussian key. For 2n independent N(0, c²q/(2n)) coefficients (n ≥ 1), the squared norm ‖(f,g)‖² has mean c²q and variance 2c⁴q²/(2n) (from the fourth Gaussian moment 3v², proved from the derivatives of the Gaussian density), Chebyshev's inequality gives concentration of ‖(f,g)‖²/q around c² and of ‖(f,g)‖/√q around c, and hence the probability that the norm exceeds a threshold below c√q tends to 1. The decimal value c* = 1.1447… is not computed in Lean: only the definition c* = √(2e^{γ−1}) is used.

## References

1. Anthropic. Galactic quasi-polynomial quantum algorithms for integral and module lattices. November 2026. https://github.com/anthropics/formal-math/tree/main/lattices (commit 487d559), papers/01-quasi-polynomial-quantum-algorithms.pdf.
2. P.-A. Fouque, J. Hoffstein, P. Kirchner, V. Lyubashevsky, T. Pornin, T. Prest, T. Ricosset, G. Seiler, W. Whyte, Z. Zhang. Falcon: Fast-Fourier lattice-based compact signatures over NTRU. Specification v1.2 (2020).

## Use of AI

Claude Opus 5.5 (Anthropic) was used to derive the threshold, write the scripts and draft the text.
