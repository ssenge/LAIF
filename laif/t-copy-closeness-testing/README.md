# Closeness testing of quantum states with t-copy measurements

1 December 2026

**Problem.** Given copies of two unknown d-dimensional states ρ and σ, decide whether ρ = σ or ‖ρ − σ‖_1 ≥ ε. Each measurement acts on at most t copies at a time. For certification, where σ is known, [1] proves the upper bound Õ(max(d²/(√t ε²), d/ε²)) with fixed t-copy measurements, and shows that it is optimal for mixedness testing with fixed or private t-copy measurements when ε is small. Its algorithm sorts the eigenvalues of σ into dyadic buckets, so it needs the description of σ. [1, Section 1.3] asks whether the information needed for bucketing can be obtained from copies of σ alone, which would lift the upper bound to closeness testing.

**Result.**

| | Previous best bound | This folder |
|---|---|---|
| Closeness testing, measurements on at most t copies (previous bounds: fixed measurements; Theorem 1: one adaptive step) | O(max(d²/√t, d^{3/2})/ε² + d/ε) (from [1, Theorem 4.3]), O(d/ε² + d²/(t ε⁴)) (batched tester of [2], [1, Proposition A.1]), O(d/ε²) when t ≥ d/ε² [2] | Õ(max(d²/(√t ε²), d/ε²)) for all d, t, ε (Theorem 1) |

For d < t < min(d², d/ε²) the gain over the best previous bound is a factor min(√(t/d), 1/(√t ε²)), which tends to √d as t approaches d² when ε ≤ d^{−3/4}. In the small-ε range of the lower bound of [1] (ε ≤ 1/(d² t^{3/2})) the gain is √(t/d). Since closeness testing is at least as hard as mixedness testing, Theorem 1 matches the best known bound for mixedness testing, up to logarithmic factors.

**Status.** Claim (written proof below). The scalar and counting steps are checked in Lean (`lean/`), and the script in `sim/` checks the deterministic inequalities of the proof on random instances.

## Theorem 1

For all d ≥ 2, t ≥ 1 and 0 < ε ≤ 2 there is a tester that uses measurements on at most t copies at a time, with one adaptive step, and decides ρ = σ against ‖ρ − σ‖_1 ≥ ε with success probability at least 2/3 from

n = O( max(d²/(√t ε²), d/ε²) · log⁶(2d) · log log(4d) )

copies of each state. The adaptive step is a single measurement on min(t, d²) copies of σ; every later measurement is fixed by its outcome.

## Proof

**Lemma A (Frobenius closeness, only the purity of σ).** Let D be the dimension. With fixed t-copy measurements one can test ρ = σ against ‖ρ − σ‖_2 ≥ η with nt = C(1/η² + D/(√t η²) + √D ‖σ‖_2/η² + √D/η) copies.

This is [1, Theorem 4.3] with tr(ρσ) replaced by ‖σ‖_2². In the proof of [1, Theorem 4.3] the term with tr(ρσ) enters the error probability as D tr(ρσ)/(n² t² η⁴) under the null and as D tr(ρσ)/(n² t² F⁴) under the alternative, with F = ‖ρ − σ‖_2 ≥ η. Under the null tr(ρσ) = ‖σ‖_2². Under the alternative tr(ρσ) ≤ ‖σ‖_2 (‖σ‖_2 + F) by Cauchy-Schwarz, and the extra term needs nt ≳ (D ‖σ‖_2/η³)^{1/2}, which is at most the larger of √D ‖σ‖_2/η² and √D/η.

**Step 1 (learning the buckets).** Measure n₀ = min(t, d²) copies of σ with the estimator of [3]. Its output σ̂ is a state with E‖σ̂ − σ‖_2² ≤ (4d − 3)/n₀ [3, Theorem 1.2], so with probability 0.9 the error e = ‖σ̂ − σ‖_2 satisfies e² ≤ 40 d/n₀, that is, e ≤ √40 · max(√(d/t), 1/√d). Let J = ⌈log₂ √n₀⌉. For a < J let B_a be the span of the eigenvectors of σ̂ with eigenvalue in (2^{−a−1}, 2^{−a}], and let B_J be the span of the remaining ones. Write P_a for the projector onto B_a, D_a = dim B_a and m_a = tr(P_a σ̂), so that D_a 2^{−a} ≤ 2 m_a for a < J.

**Step 2 (pairs of buckets).** By the triangle inequality ‖ρ − σ‖_1 ≤ Σ_{a,b} ‖P_a (ρ − σ) P_b‖_1, so some pair (a, b) has δ = ‖P_a (ρ − σ) P_b‖_1 ≥ ε/(J + 1)². For each of the (J + 1)² pairs, let U = B_a ⊕ B_b, D_U = dim U, r = min(D_a, D_b) (r = D_a when a = b), and run the two tests below on fresh copies. Both tests are run for every pair, so the measurements of Step 2 depend only on σ̂. Step 2 uses measurements on at most t₁ = min(t, d²) copies; since max(d²/√t₁, d) = max(d²/√t, d), this costs nothing. Let δ₀ = ε/(J + 1)².

1. *Weights.* Measure {P_U, I − P_U} on single copies of both states. With O(1/δ₀²) copies this estimates w_ρ = tr(P_U ρ) and w_σ = tr(P_U σ) to within ±δ₀/16 each, so it detects |w_ρ − w_σ| ≥ δ₀/4, and it gives an estimate ŵ of w_σ. If ŵ < δ₀/4 the pair is skipped: for the pair that carries δ ≥ δ₀ one has δ ≤ w_ρ + w_σ, so if the weights pass the first check then w_σ ≥ 3δ/8 and that pair is never skipped. On the pairs that are not skipped, w_ρ and w_σ agree up to a constant factor.
2. *Conditional states.* Measure {P_U, I − P_U} on every copy of a batch of t₁ copies and run Lemma A on the copies that land in U, which are copies of ρ_U = P_U ρ P_U/w_ρ and σ_U = P_U σ P_U/w_σ in dimension D_U. Each batch keeps t₀ = max(1, ⌊t₁ ŵ/4⌋) of them if it has that many. By a Chernoff bound a constant fraction of the batches qualifies when t₁ ŵ ≥ 8, and a fraction of order t₁ ŵ otherwise, so the cost of the truncation is a constant factor. The threshold of Lemma A is set with δ₀ and ŵ in place of δ and w. Since ‖P_a σ P_b‖_1 ≤ √(tr(P_a σ) tr(P_b σ)) ≤ w_σ, the off-diagonal block satisfies ‖P_a (ρ_U − σ_U) P_b‖_1 ≥ (δ − |w_ρ − w_σ|)/w_ρ ≥ 3δ/(4 w_ρ). Its rank is at most r, so ‖ρ_U − σ_U‖_2² ≥ c δ²/(r w²) with w = w_ρ.

Divided by w to count copies of the original states, the four terms of Lemma A become r w/δ² ≤ d/δ², D_U r √w/(√t δ²) ≤ d²/(√t δ²), √(D_U r)/δ ≤ d/δ, and the purity term √D_U · r · ‖P_U σ P_U‖_2/δ².

**Step 3 (the purity term).** For every pair,

√D_U · r · ‖P_U σ P_U‖_2 ≤ 2√2 d + d² 2^{−J} + d^{3/2} e.

Indeed ‖P_U σ P_U‖_2 ≤ ‖P_U σ̂ P_U‖_2 + e. Since σ̂ commutes with every P_a, ‖P_U σ̂ P_U‖_2 ≤ ‖P_a σ̂ P_a‖_2 + ‖P_b σ̂ P_b‖_2. For a < J, r ‖P_a σ̂ P_a‖_2 ≤ D_a^{3/2} 2^{−a} ≤ 2 √D_a m_a, and for a = J, r ‖P_J σ̂ P_J‖_2 ≤ D_J^{3/2} 2^{−J}. With 2^{−J} ≤ 1/√n₀ and the bound on e, the purity term is O(max(d²/√t, d)/δ²) copies.

So each pair costs O(max(d²/√t, d)/δ²) copies, and with δ ≥ ε/(J + 1)² and O(log J) repetitions per pair the total is the bound of Theorem 1, plus the n₀ copies of Step 1. Under ρ = σ the conditional states and the weights agree, so every test accepts with high probability. The (J + 1)² pairs, each with 1/δ₀² = (J + 1)⁴/ε² and O(log J) repetitions, give the factor log⁶(2d) log log(4d).

**Remaining cases.** For t ≤ d, Lemma A on the whole space already gives O(d²/(√t ε²)), since ‖σ‖_2 ≤ 1. Step 1 costs n₀ copies, which is at most the bound of Theorem 1 unless t > (d/ε)^{4/3} and t < d², or t ≥ d² and ε > d^{−1/2}. In both of these cases t ≥ d/ε². Let C d/ε² be the number of copies the tester of [2] needs. If t ≥ C d/ε², one measurement on C d/ε² copies with that tester suffices. Otherwise n₀ ≤ t < C d/ε², so Step 1 costs O(d/ε²), which is within the bound of Theorem 1.

## Scope

- The bound is worst case. [1] also asks for instance-optimal bounds for closeness testing, which this folder does not give.
- The tester has one adaptive step: the bucket projectors depend on the outcome of the first measurement. The previous bounds in the table are for fixed measurements, and the lower bounds of [1] are for fixed or private t-copy measurements, so they show optimality only within that model.
- Logarithmic factors and constants are not optimized.

## Lean

`lean/` (Lean 4 v4.36.0-rc1, Mathlib revision d875a8de) checks the following steps with only the standard axioms (`lean/axioms.txt`), in the module `CloseTest.Basic`.

- `bucket_card`, `bucket_sq`, `bucket_frob`: a bucket of level λ with mass m has D λ ≤ 2m, and r ‖σ̂_aa‖_2 ≤ 2 √D m for r ≤ D (with the eigenvalues of σ̂ as input). `last_bucket_frob`: the last bucket gives D_J^{3/2} λ_J.
- `pair_bound`, `pair_bound_final`: the inequality of Step 3 and its final form √D_U r ‖P_U σ P_U‖_2 ≤ (3 + √C) d²/s, with s = √n₀, from e² n₀ ≤ C d, λ_J ≤ 1/s and s ≤ d.
- `rank_frob`: ‖X‖_1² ≤ r ‖X‖_2² for r singular values. `inner_le_purity`: ⟨ρ, σ⟩ ≤ ‖σ‖ (‖σ‖ + ‖ρ − σ‖) in any real inner product space. `geo_mean_le_max`: the extra term of Lemma A.
- `weights_witness`, `weights_ratio`, `not_skipped`: the weight test of Step 2.
- `regimes`, `small_t`: the case split of the remaining cases.
- Non-vacuity: `pair_bound_final_sat` gives numbers that satisfy all hypotheses of `pair_bound_final` with the left side at least 1/8 of the right side, `regimes_both` shows that both cases of `regimes` occur, and `weights_sat` that the weight conditions hold together.

Not formalized: Lemma A itself (the variance bound of [1, Lemma 4.8] and Chebyshev's inequality), the error bound of [3, Theorem 1.2], the operator steps (projections, conditional states, trace norms of blocks) and the probability bookkeeping.

## Simulations

- `sim/c2_buckets.py`: on 400 random pairs of states (flat, heavy directions over a flat bulk, power-law and low-rank spectra, d up to 64) with an estimate at Frobenius distance e, it checks the purity inequality of Step 3 for every pair of buckets, the off-diagonal bound of Step 2 for the conditional states, and tr(ρσ) ≤ ‖σ‖_2 (‖σ‖_2 + ‖ρ − σ‖_2). It also checks estimates that move eigenvalues across bucket edges with Frobenius error √(d/t), and a flat estimate of a state with one heavy direction, on which the inequality of Step 3 fails without its last term.

## References

1. C. Wadhwa, S. Chen. Optimal quantum state testing even with limited entanglement. arXiv:2604.07460 (2026).
2. C. Bădescu, R. O'Donnell, J. Wright. Quantum state certification. STOC 2019, arXiv:1708.06002.
3. R. O'Donnell, J. Wright. Efficient quantum tomography. STOC 2016, arXiv:1508.01907.

## Use of AI

The results, proofs and scripts in this folder were produced with Claude Opus 5.5 (Anthropic) and checked with machine and AI checks.
