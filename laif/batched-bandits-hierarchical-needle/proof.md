# Proof of the lower bound with L hidden levels and a prelude of thin batches

Setting, notation and the source [645] (arXiv:2611.17500): N Bernoulli arms; batch lengths b = (c_1, …, c_k, b_1, …, b_{L+2}) fixed and known; in each batch the learner commits to one allocation (a vector of pull counts with the batch length as its sum) that depends only on the feedback of the earlier batches and on internal randomness w; feedback (all rewards) is revealed after the batch. t_j is the number of pulls up to and including batch j, t_0 = 1; the hardness of a batch structure is α = max_j (length of batch j)/t_{j−1}. Σ(ν) = Σ_{Δᵢ>0} 1/Δᵢ.

## 1. The theorem

Let L ≥ 2 be an integer and θ ∈ (0, 1/2] rational. For l = 0, …, L put

  δ_l = l − 1 + 2^(−l) − θ (1 − 2^(−l)),  σ = δ_L,  ν_l = σ − δ_l  (so ν_L = 0),  β_1 = σ − θ,  β_j = β_1 + j − 1.

Let q be a positive integer with qδ_l, qν_l, qβ_1, qθ ∈ ℤ (q = 2^L times the denominator of θ works). For an integer m put α = m^q.

*Batches.* k = ⌊β_1⌋ prelude batches c_i = m^(q i) (i = 1..k), then b_j = m^(q β_j) (j = 1..L+2).

*Arms.* N = n_0 = m^(qν_0), n_l = m^(qν_l) (1 ≤ l ≤ L−1), n_L = 2. A uniformly random chain [N] = K_0 ⊃ K_1 ⊃ … ⊃ K_L with |K_l| = n_l, a uniformly random ordered pair (u, v) of K_L, a sign S ∈ {±1} uniform and independent. Level l = K_l ∖ K_{l+1} (0 ≤ l ≤ L−1). Rewards: level 0 arms are 0; level l arms (1 ≤ l ≤ L−1) are Bernoulli(1/2 − κ_l) with κ_l = ε m^(−q δ_l)/√(ln m), ε = 1/4; u is Bernoulli(1/2 + Sδ) and v is Bernoulli(1/2 − Sδ), δ = c m^(−qσ), c > 0 a constant fixed in Section 8.

**Theorem.** There are m_0, c_*, C_0 > 0, depending on L and θ only, such that for every integer m ≥ m_0:
(a) the hardness of the batch structure is exactly α = m^q;
(b) Σ(ν) ≤ C_0 m^(qσ) √(ln m) for every instance of the family;
(c) every randomized algorithm has expected regret at least c_* m^(q (L + 1 − θ)) on the random instance.
Hence some instance of the family has regret at least c_** α^(e) Σ/√(ln α) with e = 2 − 2^(−L)(1 + θ).

*Remarks.* For L = 2, θ = 1/16: e = 111/64 (q = 64, α = m^64; batches c_1 = m^64, b_1 = m^73, b_2 = m^137, b_3 = m^201, b_4 = m^265; n_0 = m^77, n_1 = m^47). For any η > 0, choosing L with 2^(−L)(1 + θ) ≤ η gives, for all large α of the form m^q, regret ≥ c α^(2−η) Σ/√(ln α), against the upper bound O(α² log(NT) Σ) of [645].

## 2. Numbers (parts (a) and (b))

(C2) For 2 ≤ j ≤ L+1: b_j / n_{j−2} = m^(2qδ_{j−1}). Indeed β_j − ν_{j−2} = j − 1 − θ + δ_{j−2} = 2δ_{j−1} by the definition of δ.
δ_l is increasing, δ_{l+1} − δ_l = 1 − (1 + θ)2^(−l−1) ≥ 1/4 for l ≥ 0 (θ ≤ 1/2), hence ν_l − ν_{l+1} ≥ 1/4 and n_{l+1} ≤ n_l / 4 for large m; δ_1 = 1/2 − θ/2 > 0; κ_{L−1} ≥ δ for large m since δ_{L−1} < δ_L.
Hardness. k = ⌊β_1⌋ ≤ β_1. c_1/t_0 = m^q; c_{i+1}/(c_1 + … + c_i) ≤ m^q; b_1/(c_1 + … + c_k) ≤ m^(q(β_1−k)) ≤ m^q (or, if k = 0, b_1/t_0 = m^(qβ_1) ≤ m^q); b_{j+1}/t_j < b_{j+1}/b_j = m^q. If k = 0 then t_1 = b_1 and b_2/t_1 = m^q. So the hardness is exactly α = m^q in all cases.
Σ. Level 0 arms have gap 1/2 + δ: total ≤ 2 n_0 = 2 m^(qσ). A level l arm (1 ≤ l ≤ L−1) has gap κ_l + δ ≥ κ_l: total n_l/κ_l ≤ m^(q(ν_l+δ_l)) √(ln m)/ε = m^(qσ) √(ln m)/ε. The other arm of the pair has gap 2δ: 1/(2δ) = m^(qσ)/(2c). So Σ ≤ C_0 m^(qσ) √(ln m).
Regret scale. δ b_{L+2} = c m^(q(β_1 + L + 1 − σ)) = c m^(q(L+1−θ)); e = (L + 1 − θ) − σ = 2 − 2^(−L)(1 + θ). The total number of pulls before the first level batch is P_0 = c_1 + … + c_k + b_1 ≤ 3 b_1 = 3 m^(q(ν_0 − θ)) = 3 N m^(−qθ).

## 3. Reduction and likelihoods

By Yao's principle it suffices to treat deterministic algorithms (the randomness of the draws inside a batch is part of w). Let h_r denote the feedback of the first r batches, where batch 1 means "prelude and seed together" (allocation adaptive within; we only use that it has at most P_0 pulls). The allocation q^(j) of batch j is a function of h_{j−1}.
For an instance I = (chain, (u, v), S) the probability of a history h is P_I(h) = ∏_{arms a} ℓ_a(h; role_I(a)), where ℓ_a(h; role) = p^k (1−p)^(s−k) with s the number of pulls of a, k the number of ones, and p the mean of the role (the allocations cancel in ratios, since they are functions of h). The prior is invariant under every permutation of the arm names.
Write P(·, h) for the joint probability of an event and the history h.

## 4. Touched arms (first batch)

An arm is touched if it is pulled in the prelude or seed batches. Untouched arms are exchangeable given h_1: exchanging the names of two untouched arms preserves the prior and the likelihood (no data). Hence for any arm pulled "fresh" the posterior probability to lie in a given role is at most (number of arms of the role)/(N − P_0). Summing over at most P_0 pulls, for x = m^(−qθ):
 E|touched ∩ level l| ≤ P_0 n_l/(N − P_0) ≤ 4x n_l,  P(U or V touched) ≤ 2 P_0/(N − P_0) ≤ 8x. (This holds against adaptive prelude strategies: re-pulls concern already touched arms.)

## 5. The swap lemma

Fix a batch index j, an arm i, a role set A (a level l ≥ J := j − 2 or the pair), a history h, and call an arm *good* by a rule depending on h only. Let I be an instance and i ∈ A(I), w ∈ level J(I) arms; I' is I with the roles of i and w exchanged (w takes the role of i, including the sign position; i takes level J). The prior probabilities of I and I' are equal, (I, w) ↦ (I', i) is injective up to a multiplicity at most |A| (given (I', i), the arm w is one of the arms of A(I')), and

 P_I(h)/P_{I'}(h) = [ℓ_i(h; A)/ℓ_i(h; J)] · [ℓ_w(h; J)/ℓ_w(h; A)],

only two factors. If both i and w are good and the log-likelihood ratios of good arms between the roles A and J are bounded by Λ_0 in absolute value, the ratio is at most Λ := e^(2Λ_0). Let X = X(I) be the number of good arms of level J in I. Summing over (I, w) with i ∈ A(I) good, w good, X ≥ n_J/4:

 (S) (n_J/4) P(i ∈ A, i good, X ≥ n_J/4, h) ≤ Λ |A| P(i ∈ level J, h).

## 6. Good arms and the likelihood ratio bound

For 3 ≤ j ≤ L+1 let J = j − 2 and S_j = (ln m) m^(2qδ_J) (= (ln m) b_{j−1}/n_{j−3} by (C2)). An arm is *good_j* if its number of pulls s before batch j satisfies s ≤ S_j and its number of ones k satisfies |k − s/2| ≤ Y_j := S_j κ_J + √(S_j ln(2/ρ')/2), where ρ' ∈ (0, 1) is a constant fixed in Section 7. Good_2 means untouched.
(i) For a good_j arm and two roles of the set {pair, level l ≥ J} the means lie in [1/4, 3/4] and differ by d ≤ 2κ_J; writing k = s/2 + y, a Taylor expansion of ln p at 1/2 gives |log(ℓ(p_1)/ℓ(p_2))| ≤ C(s κ_J² + κ_J |y|) ≤ C(S_j κ_J² + κ_J Y_j). Since S_j κ_J² = ε² and κ_J √S_j = ε, this is at most Λ_0 := C(2ε² + ε√(ln(2/ρ')/2)), a constant depending on ρ' only. At stage 2 the ratio is exactly 1 (untouched arms carry no data).
(ii) An arm of level ≥ J (or of the pair) is irregular (it fails the condition on k although s ≤ S_j) with probability at most ρ': by Hoeffding's maximal inequality applied to its own i.i.d. reward sequence (revealed in order, whatever the allocation), the probability that max_{s ≤ S_j}|k_s − E k_s| exceeds √(S_j ln(2/ρ')/2) is at most ρ', and |E k_s − s/2| ≤ S_j κ_J.

## 7. Few bad arms

Let B_j be the set of arms that are not good_j. Claim C_j (2 ≤ j ≤ L+1): for every level l ≥ j − 2, E|B_j ∩ level l| ≤ ρ_j n_l, and P(U or V ∈ B_j) ≤ ρ_j.
j = 2: B_2 = touched arms, ρ_2 = 8x by Section 4.
Step j−1 → j (j ≥ 3). An arm of level l ≥ j − 2 (or a pair arm) in B_j ∖ B_{j−1} is irregular for j (probability ≤ ρ') or heavy: F_i(h_{j−2}) = 1{s_i^{<j−1} + q_i^{(j−1)} > S_j}, a function of h_{j−2}. Σ_i F_i ≤ t_{j−1}/S_j ≤ 2 b_{j−1}/S_j = 2 n_{j−3}/ln m. Apply (S) at stage j − 1 (partners: level j − 3; roles differ by at most 2κ_{j−3}; Λ constant by Section 6) with A = level l and the good arms of stage j − 1: for each fixed h_{j−2}, Σ_i F_i(h) P(i ∈ level l, i good_{j−1}, X ≥ n_{j−3}/4, h) ≤ (4Λ n_l/n_{j−3}) Σ_i F_i(h) P(h) ≤ (8Λ n_l/ln m) P(h), so E[#heavy ∩ level l; X_{j−1} ≥ n_{j−3}/4] ≤ 8Λ n_l/ln m; for the pair (|A| = 2) the same gives 16Λ/ln m. Moreover level j−3 has at least n_{j−3} − n_{j−2} ≥ 3n_{j−3}/4 arms, so X_{j−1} ≥ 3n_{j−3}/4 − |B_{j−1} ∩ level j−3| and, by C_{j−1} and Markov's inequality, P(X_{j−1} < n_{j−3}/4) ≤ 2ρ_{j−1}. Hence

 ρ_j ≤ ρ_{j−1} + 2ρ' + 16Λ/ln m + 2ρ_{j−1} = 3ρ_{j−1} + 2ρ' + 16Λ/ln m.

Choose ρ' = 3^(−L−2)/(100 L) (so Λ is a constant depending on L; Section 9 makes this dependence explicit) and m_0 large; then ρ_j ≤ 1/(100 L) for all j ≤ L + 1.

## 8. Pulls on the pair and the final step

Pulls on the pair. Let 2 ≤ j ≤ L+1, J = j − 2. By (S) with A = pair: P(i ∈ pair, i good_j, X_j ≥ n_J/4, h) ≤ (8Λ/n_J) P(h) for each arm i, so E[(q_U^(j) + q_V^(j)) 1{U, V good_j, X_j ≥ n_J/4}] ≤ 8Λ b_j/n_J. With C_j this gives, for M ≥ 1,
 P(q_U^(j) + q_V^(j) > M b_j/n_{j−2}) ≤ 8Λ/M + 3ρ_j. Let T be the number of pulls on {U, V} in batches 2..L+1 and T_0 = M Σ_j b_j/n_{j−2} ≤ 2M m^(2qσ) (the terms grow by a factor at least m^(q/2)). Fix M = 200 Λ L. Then P(T > T_0) ≤ L(8Λ/M + 3ρ_j) + 8x ≤ 0.04 + 0.03 + 8x ≤ 0.1 for large m (the pulls of batch 1 on the pair occur only if the pair is touched, an event of probability at most 8x; in the Kullback-Leibler bound below they add at most 9δ² P_0, which is negligible, so T_0 is increased by P_0 there).

Final batch. Let c = (32 M)^(−1/2) (so that 32 c² M = 1) and δ = c m^(−qσ). Let Z be the history stopped before the first batch whose allocation would push the cumulative number of pulls on the pair above T_0 (a stopping time once the chain and (U, V) are fixed), and B = {no stop through batch L + 1} = {T ≤ T_0}. Fix the chain and (U, V), and let P^± be the laws of Z given S = ±. The chain rule gives KL(P^+ ‖ P^−) ≤ T_0 · 2δ ln((1+2δ)/(1−2δ)) ≤ 9δ² T_0 ≤ 18 M c² ≤ 1.
Test: φ = + iff the allocation c^(L+2) of the last batch satisfies c_u ≥ c_v (a function of h_{L+1}, hence of Z on B); put φ̃ = φ on B and φ̃ = + off B. By the Bretagnolle-Huber inequality, P^+(φ̃ = −) + P^−(φ̃ = +) ≥ (1/2) e^(−KL) ≥ (1/2e), so P^+(B, φ = −) + P^−(B, φ = +) ≥ 1/(2e) − P^−(B^c). The law of the instance conditional on S = + and on S = − gives the same probability to B^c (relabelling (u, v) ↔ (v, u)), so averaging over the chain and the pair, P(φ wrong, B) ≥ 1/(4e) − P(B^c)/2 ≥ 0.04.
If φ is wrong, the best arm receives at most half of the last batch (S = −, φ = +: c_v ≤ c_u and c_u + c_v ≤ b_{L+2}), and every other arm has gap at least 2δ (the other pair arm 2δ, level arms κ_l + δ ≥ 2δ, level 0 arms 1/2); so the regret of the last batch is at least (b_{L+2}/2)(2δ) = δ b_{L+2}. Since the regret of the earlier batches is non-negative,

 E[Regret] ≥ 0.04 δ b_{L+2} = 0.04 c m^(q(L+1−θ)). ∎

*Constants.* m_0 depends on L, θ (through ρ', Λ and the conditions n_{l+1} ≤ n_l/4, κ_{L−1} ≥ δ, x small); c_* = 0.04 c; C_0 = 2 + (L − 1)/ε + 1/(2c).

## 9. L growing with α

Take θ = 1/2, so that δ_l = l − 3/2 + (3/2)·2^(−l), σ = L − 3/2 + (3/2)·2^(−L), β_1 = L − 2 + (3/2)·2^(−L), k = L − 2, and q = 2^(L+1) (then qδ_l, qν_l, qβ_1 and qθ = 2^L are integers). Take ε = L^(−1/2) in the definition of κ_l and keep all other definitions. No other change is made to the proof; the dependence on L is as follows.

1. Λ₀ in Section 6 (i) is C(2ε² + ε √(ln(2/ρ′)/2)), where C is the absolute constant of the Taylor expansion at p ∈ [1/4, 3/4]. Since ln(2/ρ′) = (L+2) ln 3 + ln(200L) ≤ 7L, we get Λ₀ ≤ C(2/L + √(7/2)), so Λ = e^(2Λ₀) is bounded by an absolute constant. Hoeffding's maximal inequality in (ii) holds for every ε and involves no union over arms or levels, so L enters only through ρ′.
2. Section 7: iterating ρ_j ≤ 3ρ_{j−1} + 2ρ′ + 16Λ/ln m from ρ₂ = 8x, x = m^(−qθ) = m^(−2^L), gives for j ≤ L + 1
 ρ_j ≤ 3^(L−1) (8x + ρ′ + 8Λ/ln m).
 With ρ′ = 3^(−L−2)/(100 L) the middle term is 1/(2700 L); the last is at most 1/(300 L) as soon as ln m ≥ 800 Λ L 3^L; the first is below 1/(300 L) since x ≤ m^(−2^L). The sum is at most 19/(2700 L) < 1/(100 L), as required in Section 7. Put C₁ = 800 Λ.
3. Section 8: M = 200 Λ L and c = (32 M)^(−1/2) = Θ(L^(−1/2)); the arithmetic there (P(T > T₀) ≤ 0.1, KL ≤ 1, 1/(4e) − 0.05 > 0.04) does not depend on L otherwise. The regret bound is 0.04 c m^(q(L + 1 − θ)) = 0.04 c m^(q(L + 1/2)).
4. Section 2: Σ ≤ C₀ m^(qσ) √(ln m) with C₀ = 2 + (L − 1)/ε + 1/(2c) = O(L^(3/2)). The batch lengths give N = m^(qσ) ≤ α^L and T = Θ(m^(q(2L − 1 + (3/2)2^(−L)))) ≤ 2α^(2L), so ln(NT) ≤ 3L ln α + 1.
5. The conditions "m large" used in Sections 2, 4, 7 and 8 (n_{l+1} ≤ n_l/4, κ_{L−1} ≥ δ, 8x ≤ 0.03, δ ≤ 0.1, n_{L−1} ≥ 8, m^q ≥ 3) all follow from ln m ≥ C₁ L 3^L, since each has the form m^(q/4) ≥ poly(L, ln m) with q ≥ 2^(L+1) and the exponent gaps of Section 2.

**Theorem 2.** There are absolute constants C₁, c₁, C₂ > 0 such that for every integer L ≥ 2 and every integer m with ln m ≥ C₁ L 3^L, with q = 2^(L+1) and α = m^q: the batch structure has hardness exactly α, N ≤ α^L, T ≤ 2α^(2L); the random instance is supported on instances with Σ ≤ C₂ L^(3/2) m^(qσ) √(ln m); and every randomized algorithm has expected regret at least c₁ L^(−1/2) m^(q(L+1/2)) on it. Hence some instance has regret at least c₁′ L^(−2) α^(2 − (3/2)2^(−L)) Σ / √(ln α).

**Corollary 2.** Let α be large and let L be the largest integer with 2^(L+2) C₁ L 3^L ≤ ln α. Put q = 2^(L+1) and m = ⌊α^(1/q)⌋, so ln m ≥ C₁ L 3^L and α′ = m^q ∈ [α/2, α]. Then L ≤ log₆ ln α and 2^(−L) < (24 C₁ (L+1)/ln α)^(log₆ 2), with log₆ 2 = 0.3869… (maximality of L: 2^(L+3) C₁ (L+1) 3^(L+1) = 24·6^L C₁ (L+1) > ln α). Since L + 1 ≤ log₆ ln α + 1 and 0.3869 > 1/3, we get (3/2)·2^(−L) ≤ (ln α)^(−1/3) for α ≥ α₀. Moreover α′ = m^q ≥ α/2: with x = α^(1/q) ≥ e^(2 C₁ L 3^L) ≫ q we have (⌊x⌋/x)^q ≥ (1 − 1/x)^q ≥ 1 − q/x ≥ 1/2. Applying Theorem 2 at α′ and using α′^e ≥ α^e/4, the structure has hardness at most α and every randomized algorithm has, on some instance of the family, regret at least c α^(2 − (ln α)^(−1/3)) Σ / (L² √(ln α)); moreover N ≤ α^L and T ≤ 2α^(2L), so N, T ≤ α^(O(log log α)).
