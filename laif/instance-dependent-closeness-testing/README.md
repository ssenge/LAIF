# Instance-dependent closeness testing of quantum states

1 December 2026, Theorems 2 to 6 added 8 December 2026

**Problem.** Given copies of two unknown d-dimensional states ρ and σ, decide whether ρ = σ or ‖ρ − σ‖_1 ≥ ε. The measurements may act jointly on all copies. In the worst case Θ(d/ε²) copies are necessary and sufficient [3]. For certification, where σ is known, the copy complexity depends on σ: for ε < 1/12 it lies between Ω̃(‖σ_low‖_{1/2}/ε²) and Õ(‖σ*‖_{1/2}/ε²) [2]. Here ‖x‖_{1/2} = (tr √x)² = d F(x, I/d), σ* is σ with its smallest eigenvalues of total mass ε²/20 removed, and σ_low is σ with suitably chosen eigenvalues of total mass at most 12ε removed. [1, Section 1.3] asks whether instance-optimal bounds also hold for closeness testing, where only copies of σ are available.

**Results.**

| | Previous best bound | This folder |
|---|---|---|
| Closeness testing, general measurements | O(min(d, r_ε(σ))/ε²), implied by [3] | Õ(min(d/ε², ‖σ*‖_{1/2}/ε² + d^{4/3}/ε^{4/3})) (Theorem 1) |
| Closeness testing, σ with K eigenvalues (1 − μ)/K and D = d − K eigenvalues μ/D | O(D/ε²), implied by [3] | O((K + Dμ)/ε² + DK√μ/ε + lower-order terms), tight up to logarithmic factors in the range of Corollary 7, also with σ completely unknown (Theorems 2, 4, 6, Corollaries 3, 7) |
| Closeness testing, σ unknown with a spectral gap at some K | O(min(d, r_ε(σ))/ε²), implied by [3] | O(min{min(d, r_ε(σ))/ε², log d · min_K n_2(σ, K)}) with σ unknown, n_2 the bound of Theorem 2 and K over the cuts with g > 0 and d − K ≥ log n (Theorem 5) |

Here r_ε(σ) is the smallest r such that the eigenvalues of σ outside its r largest ones sum to at most ε/(8√r). The previous bound follows from the Hilbert-Schmidt test of [3]: if σ_r keeps the r largest eigenvalues and τ = tr(σ − σ_r), then ρ − σ_r has a negative part of rank at most r and trace norm at least (ε − 2τ)/2, so ‖ρ − σ‖_2 ≥ (ε − 2τ)/(2√r) − τ ≥ ε/(4√r) when τ ≤ ε/(8√r).

The copy complexity of closeness testing is at least that of certifying σ, so it is Ω̃(‖σ_low‖_{1/2}/ε²) by [2] for ε < 1/12. Theorem 1 therefore matches the certification bounds of [2], with the same gap between σ* and σ_low, for every σ with ‖σ*‖_{1/2} ≥ d^{4/3} ε^{2/3}. Below this threshold the second term of Theorem 1 is the price of learning the eigenspaces of σ from its copies. Theorem 1 improves on the previous bound for states with a few heavy directions and a light part spread over many dimensions. For the spectrum (1 − ε, ε/(d − 1), …, ε/(d − 1)), for example, r_ε(σ) ≥ d/2 and ‖σ*‖_{1/2} ≤ 2(1 + εd), so for d^{−2} ≤ ε ≤ d^{−1/2} the bound is Õ(d^{4/3}/ε^{4/3}), a factor of order (d ε²)^{−1/3} below the previous bound up to logarithmic factors.

For states with a spectral gap, Theorem 2 removes the learning term. Its tester never estimates the eigenvectors of σ: it applies weak Schur sampling to the copies and keeps only the rows of the Young diagram below the K heavy rows. On two-level spectra in the range of Corollary 7 it matches the certification lower bound of [2], so there closeness testing costs no more than certification, up to logarithmic factors. Theorem 5 runs the tail test at every cut at once, so the tester needs no knowledge of σ, at the price of a factor log d.

Theorem 6 subtracts from the statistic its value for a flat light part with the same number of boxes. This removes the part of the noise of the random number of light letters that a flat light part would produce. On two-level spectra the bound becomes Θ̃((K + Dμ)/ε²) for all ε down to e^{−Ω(D)}, instead of ε ≥ μ/√D (Corollary 7).

**Status.** Claim (written proofs below). The scalar steps are checked in Lean (`lean/`), and the scripts in `sim/` check the deterministic inequalities of Theorems 1 and 2 on random instances, the tableau facts and moment formulas of Theorem 2, the test statistic of Theorems 2 and 6 on two-level spectra, the signal inequality of Theorem 6 on random matrices, and the cut estimate and self-normalized test of Theorem 4.

## Theorem 1

For all d ≥ 2 and 0 < ε ≤ 1 there is a tester that decides ρ = σ against ‖ρ − σ‖_1 ≥ ε with success probability at least 2/3 from

n = O( min{ d/ε², (‖σ*‖_{1/2}/ε² + d^{4/3}/ε^{4/3}) · L⁵ log L } )

copies of each state, where L = log(d/ε).

## Proof

The tester works in stages, and each stage measures fresh copies. It uses three tools.

- *Learning* [4, Theorem 1.2]. From C copies of σ, the estimator of [4] returns a state σ̂ with E‖σ̂ − σ‖_2² ≤ 4d/C.
- *Hilbert-Schmidt test* [3, Theorem 1.4], [2, Lemma 6.2]. O(log(1/β)/η²) copies of each of two unknown states decide, with error probability β, between equality and Hilbert-Schmidt distance above η.
- *Blocks of a state* [5, Lemma 3.15]. For a state ρ and orthogonal projectors P, Q with PQ = 0, ‖PρQ‖_1 ≤ √(tr(Pρ) tr(Qρ)).

**Step 1 (buckets).** Take C = ⌈d^{4/3}/ε^{4/3}⌉ copies of σ and compute σ̂. By Markov's inequality, e = ‖σ̂ − σ‖_2 satisfies e² ≤ 40d/C with probability 0.9. Let J = ⌈log₂(d²/ε²)⌉ and m = J + 1. For a < J let B_a be the span of the eigenvectors of σ̂ with eigenvalue in (2^{−a−1}, 2^{−a}], and let B_J be the span of the remaining ones. Write P_a for the projector onto B_a, D_a = dim B_a, w_a = tr(P_a σ), and for a pair (a, b) let U = B_a ⊕ B_b and r = min(D_a, D_b) (r = D_a when a = b). By the triangle inequality ‖ρ − σ‖_1 ≤ Σ_{a,b} ‖P_a (ρ − σ) P_b‖_1, so under the alternative some pair has δ = ‖P_a (ρ − σ) P_b‖_1 ≥ δ₀ := ε/m². Every later step is correct for any orthogonal decomposition; the learning error only enters the cost.

**Step 2 (one test per pair).** For each unordered pair {a, b} (with a = b allowed) such that D_a, D_b ≥ 1:

1. Estimate w_ρ = tr(P_U ρ) and w_σ = tr(P_U σ) to within δ₀/16, for all pairs together with probability 0.95. This takes O(log m/δ₀²) copies of each state in total, measured with the projective measurement {P_0, …, P_J}. Reject if the estimates differ by more than δ₀/8.
2. If the estimate ŵ_σ is below δ₀/4, skip the pair.
3. Otherwise let W = ŵ_σ + δ₀/16 and η = 3δ₀/(8W√r). Measure {P_U, I − P_U} on M = O(r W log m/δ₀²) further copies of each state. If fewer than N = O(r W² log m/δ₀²) copies of either state land in U, reject. Otherwise run the Hilbert-Schmidt test with gap η and error probability 1/(20 m²) on the conditional states ρ_U = P_U ρ P_U/w_ρ and σ_U = P_U σ P_U/w_σ.

The tester rejects if some pair rejects.

*Null hypothesis.* The weight estimates differ by at most δ₀/8, w_σ ≥ 3δ₀/16 and W ≤ w_σ + δ₀/8 ≤ 5w_σ/3 for every pair that is not skipped. So enough copies land in U, by Chernoff's inequality, and ρ_U = σ_U. All pairs accept with probability at least 0.8.

*Alternative.* Take the pair with δ ≥ δ₀. If the weight test passes, then |w_ρ − w_σ| ≤ δ₀/4. By [5, Lemma 3.15], δ ≤ ‖P_a ρ P_b‖_1 + ‖P_a σ P_b‖_1 ≤ w_ρ + w_σ. Skipping would give w_σ < 5δ₀/16 and w_ρ < 9δ₀/16, so δ < δ₀; hence the pair is tested. From P_a (ρ − σ) P_b = w_ρ P_a (ρ_U − σ_U) P_b + (w_ρ − w_σ) P_a σ_U P_b,

‖P_a (ρ_U − σ_U) P_b‖_1 ≥ (δ − |w_ρ − w_σ|)/w_ρ ≥ 3δ₀/(4 w_ρ) ≥ 3δ₀/(8W),

since w_ρ ≤ w_σ + δ₀/4 ≤ 2W. The block has rank at most r, so ‖ρ_U − σ_U‖_2 ≥ η, and the Hilbert-Schmidt test rejects with probability at least 1 − 1/(20m²), unless the pair was already rejected for too few copies.

**Step 3 (cost per pair).** A tested pair has w_σ(U) ≥ 3δ₀/16 and uses O(r W log m/δ₀²) copies with W ≤ 5 w_σ(U)/3. Since r ≤ min(D_a, D_b),

r (w_a + w_b) ≤ 2 D_c w_c,

where c is the bucket of the pair with the larger mass, so w_c ≥ 3δ₀/32. Call such buckets relevant and let R be their set. Each relevant bucket is charged by at most m unordered pairs, so all pair tests together use O(m log m · Σ_{a∈R} D_a w_a/δ₀²) copies.

**Step 4 (learning error).** For a < J, w_a ≤ tr(P_a σ̂) + |tr(P_a (σ − σ̂))| ≤ D_a 2^{−a} + √D_a e, and D_a² 2^{−a} ≤ 2(Σ_{i∈B_a} √μ_i)², where μ_1 ≥ μ_2 ≥ … are the eigenvalues of σ̂. For a = J, D_J w_J ≤ d² 2^{−J} + D_J^{3/2} e. Let S be the set of indices of the eigenvalues of σ̂ in relevant buckets below level J, and let λ_1 ≥ λ_2 ≥ … be the eigenvalues of σ. The Hoffman-Wielandt inequality gives Σ_i (μ_i − λ_i)² ≤ e², so by Hölder's inequality

Σ_{i∈S} √μ_i ≤ Σ_{i∈S} √λ_i + Σ_{i∈S} |μ_i − λ_i|^{1/2} ≤ Σ_{i∈S} √λ_i + d^{3/4} e^{1/2}.

Let T be the set of indices of the eigenvalues removed in σ*. Then Σ_{i∈S∩T} √λ_i ≤ (|T| ε²/20)^{1/2} by Cauchy-Schwarz, so Σ_{i∈S} √λ_i ≤ tr √σ* + (d ε²/20)^{1/2}. With Σ_a D_a^{3/2} ≤ d^{3/2} this gives

Σ_{a∈R} D_a w_a ≤ 6 ‖σ*‖_{1/2} + d ε²/3 + 7 d^{3/2} e + d² 2^{−J}.

Here d² 2^{−J} ≤ ε², and 7 d^{3/2} e ≤ 7√40 d²/√C ≤ 45 d^{4/3} ε^{2/3}. Dividing by δ₀² = ε²/m⁴ and adding C ≤ 2 d^{4/3}/ε^{4/3} copies for learning gives the second bound of Theorem 1, with probability at least 0.9 over the learning step.

**Step 5 (budget).** As usual for instance-dependent bounds, the tester receives a number n of copies, and the claim is that it succeeds once n is at least the bound of Theorem 1 for the unknown σ. If n ≥ K d/ε² for a suitable constant K, the tester runs the closeness test of [3]. Otherwise it runs Steps 1 and 2 and accepts if their planned cost exceeds n. Under the null hypothesis this only lowers the rejection probability. Under the alternative, an overflow requires a failure of the learning step (probability 0.1) or of the weight estimates (probability 0.05), so the error probabilities add up to less than 1/3.

## Theorem 2 (states with a spectral gap)

Let σ have eigenvalues λ_1 ≥ … ≥ λ_d, and let K < d, D = d − K, g = λ_K − λ_{K+1} > 0, l = λ_{K+1} and μ = λ_{K+1} + … + λ_d. There is a tester that knows K, g, l and μ, accepts ρ = σ and rejects ‖ρ − σ‖_1 ≥ ε, each with probability at least 2/3, from

n = O( K/ε² + Dμ̄/ε² + 1/g² + (Dl/g)(1 + Kμ̄)/ε² + √D/(gε) + D √(Kμ̄/g)/ε + K(μ̄√D + lD)/(gε) + K√D/g + (lD)² μ̄/ε⁴ )

copies of each state, where μ̄ = μ + ε and D ≥ log n. Upper bounds on l and μ and a lower bound on g suffice.

**Corollary 3.** Let σ have K eigenvalues (1 − μ)/K and D eigenvalues μ/D, with D ≥ 2K, ε ≤ μ ≤ 1/2 and D ≥ log n. The tester is given K and μ, that is the spectrum of σ but not its eigenvectors. Then 1/g ≤ 4K and lD = μ, and Theorem 2 gives

n = O( (K + Dμ)/ε² + DK√μ/ε + K²√D (1 + μ/ε) + K²μ²/ε² + μ³/ε⁴ ).

If moreover Kε ≤ √μ, μ ≤ √D ε and K²μ ≤ D, every term is O((K + Dμ)/ε²). For ε ≤ 1/48 and μ ≥ 24ε the certification lower bound of [2] is Ω̃((K + Dμ)/ε²) for this σ, so in this range closeness testing has copy complexity Θ̃((K + Dμ)/ε²). Here r_ε(σ) ≥ D/2, so the previous bound O(min(d, r_ε(σ))/ε²) is O(D/ε²), and Corollary 3 is below it by a factor of order min(1/μ, D/K). Compared with Theorem 1, the term d^{4/3}/ε^{4/3} is gone.

## Proof of Theorem 2

Let H be the span of the K top eigenvectors of σ and L its orthogonal complement. Write Δ = ρ − σ and X_HL = P_H X P_L for the blocks. The tester has two parts.

**Part A (Hilbert-Schmidt test).** Run the test of [3, Theorem 1.4] with error probability 1/6 at

η = min{ ε/(6√K), g/8, ε (3g/(256 Dl))^{1/2}, (3gε/(128√D))^{1/2} },

which uses O(1/η²) copies; this gives the first terms of n. If ‖Δ‖_2 ≥ η it rejects with probability at least 5/6. From now on ‖Δ‖_2 < η. The blocks Δ_HH and Δ_HL have rank at most K, and ‖Δ_HH‖_2 + 2‖Δ_HL‖_2 ≤ √3 ‖Δ‖_2, so ‖Δ_LL‖_1 ≥ ε − √3 ε/6 ≥ ε/2 and t := ‖Δ_LL‖_2 ≥ ε/(2√D).

**Part B (tail statistic).** Measure three groups of M slots each with weak Schur sampling: M copies of ρ, M copies of σ, and M slots that each receive a copy of ρ or of σ by a fair coin. The third group is in the state τ^{⊗M} with τ = (ρ + σ)/2. For a Young diagram Λ let Y(Λ) be the content sum of the diagram formed by its rows below row K, that is Σ_{j≥1} [C(Λ_{K+j}, 2) − (j − 1) Λ_{K+j}]. The tester rejects if

Z = Y(Λ^ρ) + Y(Λ^σ) − 2 Y(Λ^τ) > θ := C(M, 2) ε²/(32 D).

*Null hypothesis.* All three groups are M copies of σ, so E Z = 0 exactly.

*The statistic for one state.* For a state x, the diagram obtained by weak Schur sampling of x^{⊗M} has the law of the RSK shape of M independent letters drawn from the eigenvalues of x [4]. Order the letters so that the K heavy ones (largest eigenvalues) are the smallest. Restricted to the heavy letters, the insertion tableau is the insertion tableau of the heavy subword. The light letters form a skew tableau whose rows below row K form a straight tableau T₂; the rest, T₁, lies in the first K rows. Its reading word is that of T₂ followed by that of T₁, so its rectification is T₂ with the letters of T₁ inserted, of shape ℓ, the RSK shape of the light subword [7]. Hence the rows of Λ below row K form a diagram contained in ℓ, with

|ℓ| − (Λ_{K+1} + Λ_{K+2} + …) = A := Λ_1 + … + Λ_K − N_H ≥ 0,

where N_H is the number of heavy letters. Each box of ℓ has content of absolute value at most max(ℓ_1, ℓ'_1) ≤ D + ℓ_1, so |Y(Λ) − c(ℓ)| ≤ A (D + ℓ_1). By [6, Theorem 1.13], E[Λ_1 + … + Λ_K] ≤ M(λ_1(x) + … + λ_K(x)) + Σ_{i≤K<j} λ_j(x)/(λ_i(x) − λ_j(x)) for every sorted spectrum and every M, so E A ≤ K μ_x/g_x with μ_x and g_x the light mass and the gap of x at K. The first moment of the number of weakly increasing light subsequences of length B gives P(ℓ_1 ≥ B) ≤ 4^{−B} for B = O(M l_x + √(M l_x D) + log M), where l_x = λ_{K+1}(x). Given the number N_L of light letters, c(ℓ) has the law of the eigenvalue of Σ_{i<j} SWAP_ij on N copies of the normalized light part, so E c(ℓ) = C(M, 2) Φ(x) with Φ(x) = Σ_{j>K} λ_j(x)², and

Var(c(ℓ) | N_L) = C(N_L, 2) (1 − p₂² + 2(N_L − 2)(p₃ − p₂²)),

with p_k the power sums of the normalized light spectrum, while N_L is binomial.

*Signal.* Write Z = Z₀ + Z₁ with Z₀ the same combination of the light contents c(ℓ) of the three groups. Then E Z₀ = C(M, 2) Γ with Γ = Φ(ρ) + Φ(σ) − 2Φ(τ). For a state x, Φ(x) is the minimum of ‖QxQ‖_2² over projectors Q of rank D, by eigenvalue interlacing, and Φ(σ) = ‖σ_LL‖_2². With the parallelogram identity this gives

Γ ≥ ‖Δ_LL‖_2²/2 − (‖ρ_LL‖_2² − Φ(ρ)).

Interlacing also gives λ_{K+j}(ρ) ≤ λ_j(ρ_LL), so ‖ρ_LL‖_2² − Φ(ρ) ≤ 2λ_max(ρ_LL) (λ_1(ρ) + … + λ_K(ρ) − tr ρ_HH). For a Hermitian block matrix with gap g' = λ_min(ρ_HH) − λ_max(ρ_LL) > 0, the K top eigenvalues exceed tr ρ_HH by at most ‖ρ_HL‖_2²/g': if s is the squared Frobenius norm of the L-part of the top K eigenvectors, the excess is at most −g's + 2‖ρ_HL‖_2 √s. Here ρ_HL = Δ_HL, g' ≥ 3g/4 and λ_max(ρ_LL) ≤ l + t, and the choice of η makes 2(l + t)‖Δ_HL‖_2²/g' ≤ t²/4. So Γ ≥ t²/4 ≥ ε²/(16 D), and E Z₀ ≥ C(M, 2) t²/4 ≥ 2θ.

*Errors.* Weyl's inequality and the Ky Fan principle give g_x ≥ 3g/4, μ_x ≤ μ + √D t, and interlacing gives l_x ≤ l + t for x ∈ {ρ, τ}. Let t₀² = ε²/(4D) under the null hypothesis and t₀ = t under the alternative, so t₀² ≥ ε²/(4D) in both cases. With these bounds, E|Z₁| ≤ 4 max_x E[A(D + ℓ_1)] is at most C(M, 2) t₀²/400 once M is at least a constant times each of the terms D√(Kμ̄/g)/ε, KμlD/(gε²), K(μ̄√D + lD)/(gε) and K√D/g of n. The variance formula bounds the standard deviation of Z₀ by C(M, 2) t₀²/100 once M is at least a constant times Dμ̄/ε² and (lD)²μ̄/ε⁴. Under the null hypothesis θ/2 = C(M, 2) t₀²/16. Under the alternative the margin E Z₀ − θ is at least C(M, 2) t₀²/8. Chebyshev's inequality for Z₀ and Markov's inequality for Z₁ then give error probability at most (16/100)² + 16/400 < 0.07 for Part B under both hypotheses, and with Part A the total error stays below 1/3.

The bounds of Corollary 3 follow by inserting g ≥ (1 − μ)/K − μ/D ≥ 1/(4K), l = μ/D and μ̄ ≤ 2μ. For the lower bound, σ_low removes eigenvalues of total mass at most 12ε ≤ min(μ, 1 − μ)/2, so it keeps at least K/2 heavy and D/2 light eigenvalues and ‖σ_low‖_{1/2} ≥ (√K/(2√2) + √(Dμ)/2)² = Ω(K + Dμ). Closeness testing is at least as hard as certification. For the previous bound, the tail of σ after r eigenvalues stays above ε/(8√r) until r ≥ D/2, since μ ≥ 24ε.

## Theorem 4 (no knowledge of σ)

The tester of Corollary 3 can be made oblivious to σ. It receives only d, ε and a budget n. For every pair of states it accepts ρ = σ with probability at least 2/3. Let σ be in the class of Corollary 3 with D ≥ c₀Kμ for an absolute constant c₀. Then it rejects every ρ with ‖ρ − σ‖_1 ≥ ε with probability at least 2/3 whenever

C ( n_3(σ) + K² + K³μ ) ≤ n ≤ e^D,

where n_3(σ) is the bound of Corollary 3 and C is an absolute constant (the upper limit is the condition D ≥ log n of Corollary 3). When Kε ≤ √μ, μ ≤ √D ε and K²μ ≤ D, the extra terms are O(K/ε²), since K² ≤ K/ε² and K³μ ≤ K/ε². So in the range where Corollary 3 is tight (with also 24ε ≤ μ and ε ≤ 1/48), closeness testing on these states has copy complexity Θ̃((K + Dμ)/ε²) also when σ is unknown.

**Proof.** The tester splits the budget into three parts.

1. *Cut.* Weak Schur sampling of n/10 copies of σ gives a diagram Λ. Let r be the number of nonzero rows, set Λ_{r+1} = 0, and let K̂ be the smallest index i ∈ {1, …, r} that maximizes Λ_i − Λ_{i+1}.
2. *Part A* of Theorem 2, at η = (C'/n)^{1/2} with n/10 copies.
3. *Part B* of Theorem 2 with the cut K̂, repeated R times with fresh copies, where R is an absolute constant and each group has M = n/(40R) slots. This gives values Y^ρ_r, Y^σ_r, Y^τ_r for r = 1, …, R. Two self-normalized tests follow. Let S = Σ_r (Y^ρ_r + Y^σ_r − 2Y^τ_r), and let V be (6R/(3R − 1)) times the sum of squared deviations of the 3R values from their mean. The first test rejects if S > (12V)^{1/2}. The second uses S₂ = Σ_r (Y^ρ_r − Y^σ_r) and V₂, which is (2R/(2R − 1)) times the sum of squared deviations of the 2R values of the ρ and σ groups from their mean, and rejects if |S₂| > (12V₂)^{1/2}.

*Null hypothesis.* The cut is computed from copies that the groups do not use. Given the cut, all 3R values are independent and identically distributed, hence exchangeable. Conditioned on their multiset, S is the weighted sum under a uniformly random assignment of the weights (1, …, 1, −2, …, −2). Its conditional mean is 0 and its conditional variance is exactly V, because the weights sum to 0: for N values and weights w with Σw = 0 this variance is (Σw²/(N − 1)) times the sum of squared deviations. The same holds for S₂ with the weights (1, …, 1, −1, …, −1). Ties and V = 0 are allowed; then S = 0 and the test accepts. Chebyshev's inequality gives probability at most 1/12 for each test, for every σ and every K̂. Part A errs with probability at most 1/6.

*Alternative, the cut.* Let ν be the shape of the heavy subword. Then Λ_i ≥ ν_i for i ≤ K, and Σ_{i≤K} (Λ_i − ν_i) = A, so Λ_i ∈ [ν_i, ν_i + A]. Moreover Λ_{K+1} ≤ ℓ_1, and ν has the law of the Schur-Weyl distribution of N_H letters with the uniform distribution on K letters. By [6, Theorems 4.3 and 4.4], E ν_1 ≤ N_H/K + 2√N_H and E ν_K ≥ N_H/K − 2√N_H. Here ν_1 and ν_1 + … + ν_{K−1} change by at most 1 when one letter changes, so both concentrate within O((N_H log 40)^{1/2}). With E A ≤ 4K²μ and the bound on ℓ_1 from Theorem 2, each row gap above row K is at most ν_1 − ν_K + A, and each gap below it is at most ℓ_1. Both are smaller than ν_K − ℓ_1, the gap at K, with probability at least 0.95 once n ≥ C(K² + K³μ) and D ≥ c₀Kμ. The term K² makes N_H/K exceed a large multiple of √N_H, the term K³μ makes it exceed a large multiple of A by Markov's inequality, and D ≥ c₀Kμ makes it exceed a large multiple of ℓ_1, whose mean is O(nμ/D). This last condition is needed: at D = 2K and μ = 1/2 the gap at K and the last row have the same order. So K̂ = K.

*Alternative, the tests.* If ‖Δ‖_2 ≥ η, Part A rejects with probability at least 5/6. Otherwise n ≥ C n_3(σ) gives η below the threshold of Theorem 2 and M above its requirements. So each group satisfies the bounds of the proof of Theorem 2, with larger constants: s := E(Y^ρ + Y^σ − 2Y^τ) ≥ C(M, 2) t²/8, the light contents have standard deviation at most s/12, and E|Y − c(ℓ)| ≤ s/(2·10⁴) for each group; the smaller constant only changes the constant in M. Let δ be the difference of the means of Y^ρ and Y^σ. If |δ| ≤ 3s, the means m_i of all 3R values lie within 2s of the mean m_τ of the τ groups, since m_τ is the average of the other two means minus s/2. Write each value as x_i = m_i + c_i + e_i, where c_i is the centred light content and e_i is the centred error Y − c(ℓ), so E|e_i| ≤ s/10⁴. Then

Σ(x_i − x̄)² ≤ Σ(x_i − m_τ)² ≤ 3Σc_i² + 3(Σ|e_i|)² + 3Σ(m_i − m_τ)².

The last sum is at most 8Rs². By Markov's inequality, Σc_i² ≤ 20 · 3Rs²/144 except with probability 1/20, and Σ|e_i| ≤ Rs/40 except with probability 0.036. Since 6R/(3R − 1) ≤ 3, this gives V ≤ 76Rs² + R²s²/100. The light parts of S have variance at most Rs²/9 and its error parts are at most 4Σ|e_i| ≤ Rs/10, so S ≥ Rs/2 except with probability 7/R by Chebyshev's inequality. Hence, with probability at least 0.9, S ≥ Rs/2 and V ≤ c₁Rs² + R²s²/100 with c₁ = 76, and the first test rejects once R ≥ 100c₁. If |δ| > 3s, the same argument applies to the second test, with |E S₂| = R|δ| and all fluctuations of order s < |δ|/3.

## Theorem 5 (any spectral gap, no knowledge of σ)

There is a tester that receives only d, ε and a budget n. For every pair of states it accepts ρ = σ with probability at least 2/3. It rejects every ρ with ‖ρ − σ‖_1 ≥ ε with probability at least 2/3 whenever n ≥ C min(d, r_ε(σ))/ε², and also whenever, for some K < d with g > 0 at K,

C n_2(σ, K) log d ≤ n ≤ e^{d − K},

where n_2(σ, K) is the bound of Theorem 2 at the cut K and C is an absolute constant (the upper limit is the condition D ≥ log n of Theorem 2). So the copy complexity is O(min{min(d, r_ε(σ))/ε², log d · min_K n_2(σ, K)}), with K over the cuts for which this window is not empty, and with no knowledge of the cut, the gap, the light mass or the spectrum of σ.

**Proof.** Part A of Theorem 2 runs once, at η_A = (C'/n)^{1/2} with error probability 1/6, on n/4 copies of each state. The rest of the budget is split into B = ⌈18 ln(12d)⌉ batches of R runs of the three groups with M = n/(4RB) slots each; a τ group may draw all its slots from one state, so a batch uses at most 2RM copies of each state. Each batch runs the three groups of Part B, R times each, as in Theorem 4, and keeps the 3R diagrams. For every cut K' ∈ {1, …, d − 1} the batch evaluates the tail statistic at K' on the same diagrams and runs the two self-normalized tests of Theorem 4. Cut K' fires if its tests reject in at least B/3 batches, and the tester rejects if Part A rejects or some cut fires.

*Null hypothesis.* For a fixed cut the values of one batch are independent and identically distributed, so by Theorem 4 the batch rejects with probability at most 1/6, whatever σ is. The batches use disjoint copies, so by Hoeffding's inequality the cut fires with probability at most exp(−2B(1/3 − 1/6)²) = exp(−B/18) ≤ 1/(12d). A union bound over the d − 1 cuts and Part A gives error at most 1/6 + 1/12 = 1/4.

*Alternative.* If ‖Δ‖_2 ≥ η_A, Part A rejects with probability at least 5/6. Since ‖Δ‖_2 ≥ ε/√d and ‖Δ‖_2 ≥ ε/(4√r_ε(σ)) (see the remark after the table), this covers n ≥ C min(d, r_ε(σ))/ε². Otherwise ‖Δ‖_2 < η_A, and for the cut K of the statement η_A is below the η of Theorem 2 at K once n ≥ C n_2(σ, K) log d, since each term of 1/η² appears in n_2. Each group has M = n/(4RB) slots, which meets the requirements of the proof of Theorem 2 at K, and n ≤ e^{d−K} gives its condition D ≥ log M. By the power argument of Theorem 4, which uses only the bounds of Theorem 2 at a fixed cut, each batch rejects at the cut K with probability at least 0.9. By Hoeffding's inequality, fewer than B/3 of the B batches reject with probability at most exp(−2B(0.9 − 1/3)²) < 0.01. The total error under the alternative is at most 1/6.

Theorem 5 covers Corollary 3 with σ unknown, at the price of a factor log d instead of the terms K² + K³μ and the condition D ≥ c₀Kμ of Theorem 4.

## Theorem 6 (count-corrected statistic)

Replace the statistic Y of Part B of Theorem 2 by

Ỹ(Λ) = Y(Λ) − C(R, 2)/D,  R = Λ_{K+1} + Λ_{K+2} + …,

the content sum of the rows below row K minus its value for a flat light part with the same number of boxes. Then Theorem 2 holds, with other absolute constants, when its term (lD)²μ̄/ε⁴ is replaced by

D² l ϖ/ε⁴ + D^{3/2} ϖ/ε³,  ϖ = λ_{K+1}² + … + λ_d² − μ²/D ≥ 0.

Here ϖ is the squared distance of the light eigenvalues of σ from their mean. Since ϖ ≤ lμ, the new terms are at most max((lD)²μ/ε⁴, Dμ/ε²), so the bound is never worse than that of Theorem 2.

**Corollary 7.** For the two-level spectra of Corollary 3, ϖ = 0 and the term μ³/ε⁴ disappears:

n = O( (K + Dμ)/ε² + DK√μ/ε + K²√D (1 + μ/ε) + K²μ²/ε² ).

This is O((K + Dμ)/ε²) whenever Kε ≤ √μ and K²μ ≤ D, so for ε ≤ 1/48 and 24ε ≤ μ ≤ 1/2 the copy complexity is Θ̃((K + Dμ)/ε²) without the condition μ ≤ √D ε of Corollary 3. With D ≥ log n and n ≥ (K + Dμ)/ε², the range of ε is from about √(K + Dμ) e^{−D/2} up to min(√μ/K, μ/24, 1/48); in Corollary 3 its lower end was μ/√D. Theorems 4 and 5 run Part B with Ỹ, so their statements hold with n_3 and n_2 replaced by the bounds of Corollary 7 and Theorem 6, and Theorem 4 no longer needs μ ≤ √D ε.

**Proof.** The null hypothesis is unchanged: the three groups are identically distributed, so E Z = 0. The changes concern one state x, its light count N_L and its light shape ℓ.

*Moments.* Given N_L, c(ℓ) has mean C(N_L, 2) p₂ and the variance of Theorem 2, so c(ℓ) − C(N_L, 2)/D has mean C(N_L, 2)(p₂ − 1/D) ≥ 0 and the same conditional variance. Averaging over N_L, its mean is C(M, 2)(Φ(x) − μ_x²/D). Its variance is at most a constant times M²μ_x² + M³ϑ(x), where, with u_j = λ_{K+j}(x) − μ_x/D,

ϑ(x) = Σ_j λ_{K+j}(x)³ − Φ(x)²/μ_x + (Φ(x) − μ_x²/D)²/μ_x = (μ_x/D) Σ_j u_j² + Σ_j u_j³ ≤ l_x ‖u‖².

In the first expression, Σ_j λ_{K+j}(x)³ − Φ(x)²/μ_x is the heterogeneity term of the conditional variance and (Φ(x) − μ_x²/D)²/μ_x comes from the fluctuation of N_L. For σ, ‖u‖² = ϖ.

*Errors.* The number of boxes below row K is R = N_L − A, so |C(R, 2) − C(N_L, 2)| ≤ A N_L, and N_L/D is at most the largest multiplicity of a light letter, hence at most ℓ_1. So |Ỹ(Λ) − c(ℓ) + C(N_L, 2)/D| ≤ A(D + 2ℓ_1), and the error terms of Theorem 2 change only by a constant factor.

*Signal.* Now E Z₀ = C(M, 2)(Γ − J/D) with J = μ_ρ² + μ_σ² − 2μ_τ². By the block lemma, μ_x = tr x_LL − e_x with 0 ≤ e_x ≤ ‖x_HL‖²/g'. Expanding the squares gives J ≤ (tr Δ_LL)²/2 + e_ρ² + 2(tr ρ_LL + tr σ_LL) e_τ, and (tr ρ_LL + tr σ_LL)/D ≤ 2(l + t). With Δ̊_LL = Δ_LL − (tr Δ_LL/D) I this gives

Γ − J/D ≥ ‖Δ̊_LL‖_2²/2 − 3(l + t)‖Δ_HL‖_2²/g' − e_ρ²/D.

Part A gives ‖Δ_HH‖_2 < η ≤ ε/(6√K), so |tr Δ_LL| = |tr Δ_HH| ≤ ε/6, ‖Δ̊_LL‖_1 ≥ ε/2 − ε/6 = ε/3 and t̊ := ‖Δ̊_LL‖_2 ≥ ε/(3√D). With η smaller by an absolute constant factor than in Theorem 2, the penalties are at most t̊²/4, so E Z₀ ≥ C(M, 2) t̊²/4, and the threshold becomes θ = C(M, 2) ε²/(72D).

*Variance.* By the Hoffman-Wielandt inequality and interlacing, ‖u‖ for x ∈ {ρ, τ} is at most √ϖ + t + e_x ≤ √ϖ + 3t̊, using t² = t̊² + (tr Δ_LL)²/D ≤ 1.25 t̊² and e_x ≤ t̊/8. Also l_x ≤ l + t. So ϑ(x) ≤ 2(l + t)(ϖ + 9t̊²), and the standard deviation of Z₀ is at most C(M, 2) t̊²/100 once M is at least a constant times Dμ̄/ε², D²lϖ/ε⁴, D^{3/2}ϖ/ε³, lD/ε² and √D/ε. The third-to-last of these is at most Dμ̄/ε², since l ≤ μ, and the last at most √D/(gε). Under the null hypothesis ϑ(σ) ≤ lϖ, with the same requirement. The rest of the proof of Theorem 2 is unchanged.

## Scope

- The second term d^{4/3}/ε^{4/3} comes from learning σ in Frobenius norm and does not depend on σ. The bound matches the certification bounds of [2] when ‖σ*‖_{1/2} ≥ d^{4/3} ε^{2/3}, which needs ε ≤ d^{−1/2}. For smaller ‖σ*‖_{1/2} the exact instance-dependent complexity of closeness testing is open.
- The tester is adaptive across its stages, and the measurements within a stage are entangled across copies.
- Step 4 does not use the relevance of the buckets; it bounds Σ_a D_a w_a over all buckets.
- Theorem 2 is non-adaptive, and its measurements are weak Schur sampling and the test of [3]. Its tester needs K and bounds on g, l and μ. Theorem 4 removes this for the two-level spectra of Corollary 3, at the price of the terms K² + K³μ and the condition D ≥ c₀Kμ. Theorem 5 removes it for every spectrum with a gap, at the price of a factor log d, and never needs more than the previous bound. The extra term DK√μ/ε comes from the light boxes that stay in the K heavy rows.
- Constants and logarithmic factors are not optimized.

## Lean

`lean/` (Lean 4 v4.36.0-rc1, Mathlib revision d875a8de) checks the following steps with only the standard axioms (`lean/axioms.txt`), in the module `InstClose.Basic`.

- `skip_sound`: the skip rule of Step 2 (estimates within δ₀/16, estimates within δ₀/8 of each other, ŵ_σ < δ₀/4 and δ ≤ w_ρ + w_σ give δ < δ₀). `witness_gap`: the conditional gap 3δ₀/(8W) of Step 2.
- `pair_cost`: r (w_a + w_b) ≤ 2 D_a w_a for r ≤ D_a and w_b ≤ w_a.
- `sqrt_perturb`: Σ_{i∈S} √μ_i ≤ Σ_{i∈S} √λ_i + |S|^{3/4} (Σ_{i∈S} (μ_i − λ_i)²)^{1/4} for non-negative μ, λ. `sum_sqrt_le`: Σ_{i∈T} √λ_i ≤ (|T| Σ_{i∈T} λ_i)^{1/2}. `sum_three_halves`: Σ D_a^{3/2} ≤ (Σ D_a)^{3/2}. `three_sq`: (x + y + z)² ≤ 3(x² + y² + z²).
- `bucket_sq`: D² λ ≤ 2 (Σ √μ_i)² for D eigenvalues in (λ/2, λ]. `learning_balance`: with u³ = d²/ε² and √C ≥ u, d²/(√C ε²) ≤ u².
- Non-vacuity: `skip_sound_sat` and `witness_gap_sat` give numbers that satisfy all hypotheses, `pair_cost_tight` gives numbers that satisfy the hypotheses of `pair_cost` with equality, and `sqrt_perturb_content` shows that the perturbation term is needed.

Not formalized: the operator steps (the triangle inequality over blocks, the block inequality of [5], the Hoffman-Wielandt inequality, the rank bound), the learning bound of [4], the Hilbert-Schmidt test of [3] and the probability bookkeeping.

Module `InstClose.Tail` (Theorem 2):

- `block_scalar`: −g s + 2b√s ≤ b²/g, the scalar step of the block lemma, with equality case `block_scalar_tight`.
- `parallelogram_half`: ‖x‖² + ‖y‖² − 2‖(x + y)/2‖² = ‖x − y‖²/2 in any real inner product space, with `parallelogram_content`.
- `cs_three`, `trace_budget`: a + 2b ≤ √3 (a² + 2b²)^{1/2} and ε − √3 ε/6 ≥ ε/2.
- `jensen_absorb`: g' ≥ 3g/4, ‖Δ_HL‖² ≤ η² and the two conditions on η give 2(l + t)‖Δ_HL‖²/g' ≤ t²/4; `jensen_absorb_sat` gives numbers with t > 0 that satisfy all hypotheses with equality.
- `lis_ratio`: the ratio of the first-moment bound for increasing subsequences is at most 1/4, attained in `lis_ratio_sat`.
- `binom_var`: the variance of N(N − 1) for binomial N is at most 4m³p³ + 2m²p².
- `gap_argmax`: for non-increasing non-negative rows with Λ_1 ≤ ν_1 + A, Λ_K ≥ ν_K, ν_1 − ν_K ≤ F, Λ_{K+1} ≤ B and ν_K − B > max(F + A, B), the largest gap between consecutive rows is at K (Theorem 4); `gap_argmax_sat` gives rows that satisfy all hypotheses. `self_norm_power`: S ≥ Rs/2, V ≤ c₁Rs² + R²s²/100 and R ≥ 100c₁ give S² > 12V; `self_norm_power_sat`.
- `batch_union`: d·exp(−B/18) ≤ 1/12 for B ≥ 18 ln(12d), the arithmetic of the union bound over the cuts in Theorem 5; `batch_union_tight`: equality at B = 18 ln(12d), and the Hoeffding exponent 2(1/3 − 1/6)² equals 1/18.
- `flat_defect`: Σλ³ − Φ²/μ + (Φ − μ²/D)²/μ = (μ/D)Σu² + Σu³ with u = λ − μ/D, the variance identity of Theorem 6; `flat_defect_zero` (both sides vanish for a flat light part) and `flat_defect_nonflat` (value 1/250 for the light eigenvalues 3/10, 1/10). `choose_shift`: C(N, 2) − C(N − A, 2) ≤ AN for A ≥ 0, the count error of Theorem 6; `choose_shift_tight` (the change is N − 1 for A = 1).
- `flat_extra`, `gap_regime`: the term D√(Kμ̄/g)/ε is at most 2√2 DK√μ/ε in Corollary 3, and at most Dμ/ε² when Kε ≤ √μ, both with equality cases.

Not formalized for Theorems 2, 4, 5 and 6: the tableau facts, the bounds of [6], the moment formulas, the interlacing and block steps for matrices, the permutation variance identity, the concentration of the rows, the test of [3], Hoeffding's inequality and the probability bookkeeping.

## Simulations

- `sim/learned_buckets.py`: on 600 random instances (flat, low-rank, power-law, a pure state with weak noise, and K heavy directions over a light flat part, d up to 64, ε from 10⁻³ to 0.5), with estimates from random Frobenius errors and from rotations of the eigenbasis, it checks the inequality of Step 4, the pair inequality of Step 3 and the perturbation bound for the square roots of the spectra.

- `sim/schur_tail_checks.py`: the tableau facts of Theorem 2 on 3000 random words, the bound E a ≤ Σ λ_j/(λ_i − λ_j) on 60 random gapped spectra (for some of them within 10 percent of equality), the block lemma and the lower bound on the Jensen gap Γ on random matrices, and the mean and variance of the content sum.
- `sim/tail_test_demo.py`: the statistic Z of Theorem 2 on two-level spectra with diagonal alternatives: mean zero under the null hypothesis and mean close to C(M, 2) Γ under the alternative.
- `sim/corrected_tail_demo.py`: the plain and the count-corrected statistic on a two-level spectrum with μ > √D ε: the correction lowers the null standard deviation by a factor of about 2.7, and the corrected mean under the alternative is close to C(M, 2) ε²/(2D).
- `sim/corrected_signal_check.py`: Γ − J/D ≥ ‖Δ̊_LL‖²/2 − 3(l + t)‖Δ_HL‖²/g' − e_ρ²/D on random matrices, the identity for ϑ and 0 ≤ ϑ ≤ l‖u‖².
- `sim/param_free_checks.py`: the largest row gap of the diagram sits at K for two-level spectra (200 samples), and the self-normalized test has level at most α on heavy-tailed exchangeable data, with the permutation variance identity checked exactly.
- `sim/explore_schur_light.py`: the tail content against the content of the light subword and against the full content sum, on two-level spectra.

## References

1. C. Wadhwa, S. Chen. Optimal quantum state testing even with limited entanglement. arXiv:2604.07460 (2026).
2. R. O'Donnell, C. Wadhwa. Instance-optimal quantum state certification with entangled measurements. STOC 2026, arXiv:2507.06010.
3. C. Bădescu, R. O'Donnell, J. Wright. Quantum state certification. STOC 2019, arXiv:1708.06002.
4. R. O'Donnell, J. Wright. Efficient quantum tomography. STOC 2016, arXiv:1508.01907.
5. S. Chen, J. Li, R. O'Donnell. Toward instance-optimal state certification with incoherent measurements. COLT 2022, arXiv:2102.13098.
6. R. O'Donnell, J. Wright. Efficient quantum tomography II. STOC 2017, arXiv:1612.00034.
7. W. Fulton. Young Tableaux. Cambridge University Press, 1997.

## Use of AI

The results, proofs and scripts in this folder were produced with Claude Opus 5.5 (Anthropic) and checked with machine and AI checks.
