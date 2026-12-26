# Proof of the lower bound with L hidden levels and a prelude of thin batches

Setting, notation and the source [645] (arXiv:2611.17500): N Bernoulli arms; batch lengths b = (c_1, …, c_k, b_1, …, b_{L+2}) fixed and known; in each batch the learner commits to one allocation (a vector of pull counts with the batch length as its sum) that depends only on the feedback of the earlier batches and on internal randomness w; feedback (all rewards) is revealed after the batch. t_j is the number of pulls up to and including batch j, t_0 = 1; the hardness of a batch structure is α = max_j (length of batch j)/t_{j−1}. Σ(ν) = Σ_{Δᵢ>0} 1/Δᵢ.

## 1. The theorem

Let L ≥ 2 be an integer and θ ∈ (0, 1/2] rational. For l = 0, …, L put

  δ_l = l − 1 + 2^(−l) − θ (1 − 2^(−l)),  σ = δ_L,  ν_l = σ − δ_l  (so ν_L = 0),  β_1 = σ − θ,  β_j = β_1 + j − 1.

Let q be a positive integer with qδ_l, qν_l, qβ_1, qθ ∈ ℤ (q = 2^L times the denominator of θ works). For an integer m put α = m^q. Let Γ ≥ 1 be a real *threshold constant* (it does not depend on m); it is fixed in Section 7 (Γ = 4000 Λ L², with Λ from Section 6).

*Batches.* k = ⌊β_1⌋ prelude batches c_i = m^(q i) (i = 1..k), then b_j = m^(q β_j) (j = 1..L+2).

*Arms.* N = n_0 = m^(qν_0), n_l = m^(qν_l) (1 ≤ l ≤ L−1), n_L = 2. A uniformly random chain [N] = K_0 ⊃ K_1 ⊃ … ⊃ K_L with |K_l| = n_l, a uniformly random ordered pair (u, v) of K_L, a sign S ∈ {±1} uniform and independent. Level l = K_l ∖ K_{l+1} (0 ≤ l ≤ L−1). Rewards: level 0 arms are 0; level l arms (1 ≤ l ≤ L−1) are Bernoulli(1/2 − κ_l) with κ_l = ε m^(−q δ_l)/√Γ, ε = 1/4; u is Bernoulli(1/2 + Sδ) and v is Bernoulli(1/2 − Sδ), δ = c m^(−qσ), c > 0 a constant fixed in Section 8.

**Theorem 1.** There are m_0, c_*, C_0 > 0, depending on L and θ only, such that for every integer m ≥ m_0:
(a) the hardness of the batch structure is exactly α = m^q;
(b) Σ(ν) ≤ C_0 m^(qσ) for every instance of the family;
(c) every randomized algorithm has expected regret at least c_* m^(q (L + 1 − θ)) on the random instance.
Hence some instance of the family has regret at least c_** α^(e) Σ with e = 2 − 2^(−L)(1 + θ) (no logarithmic factor).

*Remarks.* For L = 2, θ = 1/16: e = 111/64 (q = 64, α = m^64; batches c_1 = m^64, b_1 = m^73, b_2 = m^137, b_3 = m^201, b_4 = m^265; n_0 = m^77, n_1 = m^47).

**Corollary 1.** For every η > 0 take an integer L ≥ 2 with (3/2)·2^(−L) ≤ η and θ = 1/2. With q, m_0, c_*, C_0 from Theorem 1, for every integer m ≥ m_0 and α = m^q, every randomized algorithm has regret at least (c_*/C_0) α^(2−η) Σ on some instance of the family. *Proof.* Theorem 1 gives e = 2 − (3/2)2^(−L) ≥ 2 − η and α ≥ 1. ∎ The upper bound O(α² log(NT) Σ) of [645] has exponent 2.

*Size.* N = α^σ ≤ α^L and the horizon is at most T ≤ 2α^(2L+1) (the batch lengths grow by the factor m^q ≥ 3 and the largest is α^(σ−θ+L+1), with σ − θ + L + 1 = 2L + 2^(−L) − θ(2 − 2^(−L)) < 2L + 1; for θ = 1/2 the exponent is below 2L, so T ≤ 2α^(2L) there, as used in Section 9).

## 2. Numbers (parts (a) and (b))

(C2) For 2 ≤ j ≤ L+1: b_j / n_{j−2} = m^(2qδ_{j−1}). Indeed β_j − ν_{j−2} = j − 1 − θ + δ_{j−2} = 2δ_{j−1} by the definition of δ.
δ_l is increasing, δ_{l+1} − δ_l = 1 − (1 + θ)2^(−l−1) ≥ 1/4 for l ≥ 0 (θ ≤ 1/2), hence ν_l − ν_{l+1} ≥ 1/4 and n_{l+1} ≤ n_l / 4 for large m; δ_1 = 1/2 − θ/2 > 0; κ_{L−1} ≥ δ for large m since δ_{L−1} < δ_L.
Hardness. k = ⌊β_1⌋ ≤ β_1. c_1/t_0 = m^q; c_{i+1}/(c_1 + … + c_i) ≤ m^q; b_1/(c_1 + … + c_k) ≤ m^(q(β_1−k)) ≤ m^q (or, if k = 0, b_1/t_0 = m^(qβ_1) ≤ m^q); b_{j+1}/t_j < b_{j+1}/b_j = m^q. If k = 0 then t_1 = b_1 and b_2/t_1 = m^q. So the hardness is exactly α = m^q in all cases.
Σ. Level 0 arms have gap 1/2 + δ: total ≤ 2 n_0 = 2 m^(qσ). A level l arm (1 ≤ l ≤ L−1) has gap κ_l + δ ≥ κ_l: total n_l/κ_l ≤ m^(q(ν_l+δ_l)) √Γ/ε = m^(qσ) √Γ/ε. The other arm of the pair has gap 2δ: 1/(2δ) = m^(qσ)/(2c). So Σ ≤ C_0 m^(qσ) with C_0 = 2 + (L − 1)√Γ/ε + 1/(2c).
Regret scale. δ b_{L+2} = c m^(q(β_1 + L + 1 − σ)) = c m^(q(L+1−θ)); e = (L + 1 − θ) − σ = 2 − 2^(−L)(1 + θ). The total number of pulls before the first level batch is P_0 = c_1 + … + c_k + b_1 ≤ 3 b_1 = 3 m^(q(ν_0 − θ)) = 3 N m^(−qθ).

## 3. Reduction and likelihoods

By Yao's principle it suffices to treat deterministic algorithms (the randomness of the draws inside a batch is part of w). Let h_r denote the feedback of the first r batches, where batch 1 means "prelude and seed together" (allocation adaptive within; we only use that it has at most P_0 pulls and that its choices depend only on its own earlier feedback, see Section 4). The allocation q^(j) of batch j is a function of h_{j−1}.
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

For 3 ≤ j ≤ L+1 let J = j − 2 and S_j = Γ m^(2qδ_J) (= Γ b_{j−1}/n_{j−3} by (C2)). An arm is *good_j* if its number of pulls s before batch j satisfies s ≤ S_j and its number of ones k satisfies |k − s/2| ≤ Y_j := S_j κ_J + √(S_j ln(2/ρ')/2), where ρ' ∈ (0, 1) is a constant fixed in Section 7. Good_2 means untouched.
(i) Let a good_j arm and two roles of the set {pair, level l ≥ J} have means 1/2 − a and 1/2 − b with |a|, |b| ≤ κ_J ≤ 1/4 (level means 1/2 − κ_l with κ_l ≤ κ_J; pair means 1/2 ± δ with δ ≤ κ_J). Write the number of ones as k = s/2 + y. Then ln(ℓ(p_1)/ℓ(p_2)) = (s/2) ln[(1/4 − a²)/(1/4 − b²)] + y [ln((1/2 − a)/(1/2 − b)) − ln((1/2 + a)/(1/2 + b))]. The first term is at most (s/2)(16/3)κ_J² = (8/3) s κ_J² in absolute value, since 1/4 − a² ≥ 3/16; each logarithm in the second is at most 4|a − b| ≤ 8κ_J, so the second term is at most 16 κ_J |y|. With s ≤ S_j, |y| ≤ Y_j, S_j κ_J² = ε² and κ_J √S_j = ε, the absolute value of the log-likelihood ratio is at most Λ_0 := (8/3)ε² + 16(ε² + ε√(ln(2/ρ')/2)). Put Λ = e^(2Λ_0). At stage 2 the ratio is exactly 1 (untouched arms carry no data).
(ii) An arm of level ≥ J (or of the pair) is irregular (it fails the condition on k although s ≤ S_j) with probability at most ρ': by Hoeffding's maximal inequality applied to its own i.i.d. reward sequence (revealed in order, whatever the allocation), the probability that max_{s ≤ S_j}|k_s − E k_s| exceeds √(S_j ln(2/ρ')/2) is at most ρ', and |E k_s − s/2| ≤ S_j κ_J.


## 7. Few bad arms (no recursion)

Stage notation. For 2 ≤ r ≤ L+1 let X_r = X_r(I, h_{r−1}) be the number of good_r arms of level r − 2 (a function of the instance and of h_{r−1}); level r − 2 has at least n_{r−2} − n_{r−1} ≥ 3n_{r−2}/4 arms. Let D_j = ∩_{2 ≤ r < j} {X_r ≥ n_{r−2}/4} (D_2 is the whole space). Let x = m^(−qθ) and ρ' = 1/(500 L²). For 3 ≤ i ≤ L+1 call an arm *heavy_i* if its number of pulls before batch i exceeds S_i, and *irregular_i* if it fails the condition on k although s ≤ S_i. Let bad_r be the set of arms that are not good_r.

**Lemma H (heavy arms).** For 3 ≤ i ≤ L+1 and every level l ≥ i − 2,
 E[ #{a ∈ level l: a heavy_i and good_{i−1}} ; X_{i−1} ≥ n_{i−3}/4 ] ≤ 8Λ n_l/Γ,
and for the pair E[ #{a ∈ {U, V}: a heavy_i and good_{i−1}} ; X_{i−1} ≥ n_{i−3}/4 ] ≤ 16Λ/Γ.
*Proof.* The indicator F_a = 1{a heavy_i} is a function of h_{i−2} (the pulls before batch i − 1 and the allocation of batch i − 1), and Σ_a F_a ≤ t_{i−1}/S_i ≤ 2b_{i−1}/S_i = 2n_{i−3}/Γ by (C2); here t_{i−1} = P_0 + b_2 + … + b_{i−1} counts the pulls up to batch i − 1 in the merged indexing of Section 3, and t_{i−1} ≤ 2b_{i−1} because P_0 ≤ 3b_1 ≤ b_2 (as b_2/b_1 = m^q ≥ 3) and the later batches grow by the factor m^q ≥ 3. Apply (S) at stage i − 1 (J = i − 3, A = level l or the pair, h = h_{i−2}, good = good_{i−1}, Λ from Section 6 (i); the roles involved lie in {level ≥ i − 3, pair}): for each arm a and each h, P(a ∈ A, a good, X_{i−1} ≥ n_J/4, h) ≤ (4Λ|A|/n_J) P(a ∈ level J, h) ≤ (4Λ|A|/n_J) P(h). Multiply by F_a(h) and sum over a and h: the sum is at most (4Λ|A|/n_J)(2n_J/Γ) = 8Λ|A|/Γ. For i = 3 (stage 2) good_2 means untouched and the likelihood ratio is exactly 1. ∎

**Lemma I (irregular arms).** Let a be an arm of level ≥ i − 2 or of the pair. If a is irregular_i (that is, s ≤ S_i and |k − s/2| > Y_i) then a lies in the event that max_{s ≤ S_i}|k_s − E k_s| > √(S_i ln(2/ρ')/2) for its own reward sequence (because |E k_s − s/2| ≤ S_i κ_{i−2} for these roles), which has probability at most ρ' by Hoeffding's maximal inequality (Section 6 (ii)). So E[#irregular_i in level l] ≤ ρ' n_l and P(U or V irregular_i) ≤ 2ρ'.

**Lemma B (bad arms).** An arm that is good_i is not heavy_i and not irregular_i, so an arm that is bad_i is either bad_{i−1}, or good_{i−1} and (heavy_i or irregular_i): bad_i ⊂ bad_{i−1} ∪ irregular_i ∪ (heavy_i ∩ good_{i−1}). Hence, by induction from bad_2 = touched,
 bad_r ⊂ touched ∪ ∪_{i=3}^{r} (irregular_i ∪ (heavy_i ∩ good_{i−1})).
Put ε_r = 8x + 2(r − 2)(ρ' + 8Λ/Γ). Then for every level l ≥ r − 2, E[#(bad_r ∩ level l) ; D_r] ≤ ε_r n_l, and P(U or V ∈ bad_r ; D_r) ≤ ε_r.
*Proof.* Touched arms: Section 4 (at most 4x n_l, and 8x for the pair). Irregular: Lemma I for r − 2 stages. Heavy: Lemma H for i = 3, …, r; the event {X_{i−1} ≥ n_{i−3}/4} contains D_r because 2 ≤ i − 1 ≤ r − 1, and enlarging the event only enlarges the expectation of a nonnegative variable. No information on earlier bad sets enters. ∎

**Lemma F (first hit).** For 2 ≤ r ≤ L+1, P(D_r ∩ {X_r < n_{r−2}/4}) ≤ 2ε_r. Hence P(D_{L+2}^c) ≤ π := 2 Σ_{r=2}^{L+1} ε_r ≤ 2L ε_{L+1}.
*Proof.* X_r < n_{r−2}/4 forces |bad_r ∩ level r − 2| > n_{r−2}/2, so by Markov's inequality and Lemma B with l = r − 2 the probability is at most 2ε_r. Finally D_r ∖ D_{r+1} = D_r ∩ {X_r < n_{r−2}/4}, and D_{L+2}^c is the union of these events for r = 2, …, L+1. ∎

Since bad_j ⊂ bad_{L+1}-type unions for every j ≤ L + 1, Lemma B also gives: P(U or V ∈ bad_j for some 2 ≤ j ≤ L+1 ; D_{L+2}) ≤ ε_{L+1}.

*Conditions on m.* x ≤ 1/(4800 L) and Γ ≥ 4000 Λ L² (this fixes Γ; it does not involve m); besides these, as in Section 2: n_{l+1} ≤ n_l/4 for l ≤ L − 2, n_{L−1} ≥ 8 (n_L = 2), κ_{L−1} ≥ δ, δ ≤ 1/4, m^q ≥ 3. Then (2L+1)ε_{L+1} ≤ 3L(8x + 2L(ρ' + 8Λ/Γ)) = 24Lx + 6L²ρ' + 48L²Λ/Γ ≤ 0.005 + 0.012 + 0.012 ≤ 0.03.

## 8. Pulls on the pair and the final step

Pulls on the pair. Let 2 ≤ j ≤ L+1, J = j − 2. By (S) with A = pair: P(i ∈ pair, i good_j, X_j ≥ n_J/4, h) ≤ (8Λ/n_J) P(h) for each arm i, so E[(q_U^(j) + q_V^(j)) 1{U, V good_j, X_j ≥ n_J/4}] ≤ 8Λ b_j/n_J, and for M ≥ 1, P(q_U^(j) + q_V^(j) > M b_j/n_J, U and V good_j, X_j ≥ n_J/4) ≤ 8Λ/M. Let T be the number of pulls on {U, V} in batches 1..L+1 (batch 1 is the prelude together with the first batch; its pair pulls are at most P_0) and T_0 = M Σ_j b_j/n_{j−2} ≤ 2M m^(2qσ) (consecutive terms have ratio m^(2q(δ_j − δ_{j−1})) ≥ m^(q/2) ≥ 2, taking m_0 ≥ 4 in Theorem 1 and using q ≥ 32 in Theorem 2, so the sum is at most twice its last term). Fix M = 200 Λ L. On D_{L+2} ∩ {U, V good_j for all 2 ≤ j ≤ L+1} (in particular the pair is untouched, so batch 1 contains no pull of the pair) with q_U^(j) + q_V^(j) ≤ M b_j/n_{j−2} for all j we have T ≤ T_0. Hence, by Lemma F, the last statement of Section 7 and the display above,
 P(T > T_0) ≤ π + ε_{L+1} + L · 8Λ/M ≤ (2L+1)ε_{L+1} + 0.04 ≤ 0.07.

Final batch. Let c = (32 M)^(−1/2) (so that 32 c² M = 1) and δ = c m^(−qσ). Let Z be the history stopped before the first batch whose allocation would push the cumulative number of pulls on the pair above T_0' := T_0 + P_0 (a stopping time once the chain and (U, V) are fixed, since the allocation of a batch is a function of the history before it; batch 1 has at most P_0 pulls of the pair, so it never triggers a stop, and on B the total number of pulls of the pair through batch L + 1 is at most T_0 + P_0), and B = {no stop through batch L + 1} = {T ≤ T_0'} ⊃ {T ≤ T_0}. Fix the chain and (U, V), and let P^± be the laws of Z given S = ±. The chain rule gives KL(P^+ ‖ P^−) ≤ T_0' · 2δ ln((1+2δ)/(1−2δ)) ≤ 9δ² (T_0 + P_0) ≤ 18 M c² + 27 δ² b_1 ≤ 1 (δ² b_1 = c² m^(−2qσ + q(σ−θ)) is negligible).
Test: φ = + iff the allocation c^(L+2) of the last batch satisfies c_u ≥ c_v (a function of h_{L+1}, hence of Z on B); put φ̃ = φ on B and φ̃ = + off B. By the Bretagnolle-Huber inequality, P^+(φ̃ = −) + P^−(φ̃ = +) ≥ (1/2) e^(−KL) ≥ (1/2e), so P^+(B, φ = −) + P^−(B, φ = +) ≥ 1/(2e) − P^−(B^c). The instances (chain, (u, v), +) and (chain, (v, u), −) coincide, so the law of the instance conditional on S = + and on S = − gives the same probability to B^c (relabelling (u, v) ↔ (v, u)), so averaging over the chain and the pair, P(φ wrong, B) ≥ 1/(4e) − P(B^c)/2 ≥ 0.04.
If φ is wrong, the best arm receives at most half of the last batch (S = −, φ = +: c_v ≤ c_u and c_u + c_v ≤ b_{L+2}), and every other arm has gap at least 2δ (the other pair arm 2δ, level arms κ_l + δ ≥ 2δ, level 0 arms 1/2); so the regret of the last batch is at least (b_{L+2}/2)(2δ) = δ b_{L+2}. Since the regret of the earlier batches is non-negative,

 E[Regret] ≥ 0.04 δ b_{L+2} = 0.04 c m^(q(L+1−θ)). ∎

*Constants.* m_0 depends on L, θ (through Γ, ρ', Λ and the conditions n_{l+1} ≤ n_l/4, κ_{L−1} ≥ δ, x small); c_* = 0.04 c; C_0 = 2 + (L − 1)√Γ/ε + 1/(2c) (Γ = 4000ΛL² is a constant for fixed L, θ).

## 9. L growing with α

Take θ = 1/2, so that δ_l = l − 3/2 + (3/2)·2^(−l), σ = L − 3/2 + (3/2)·2^(−L), β_1 = L − 2 + (3/2)·2^(−L), k = L − 2, and q = 2^(L+1) (then qδ_l, qν_l, qβ_1 and qθ = 2^L are integers). Take ε = L^(−1/2) in the definition of κ_l and ρ' = 1/(500 L²); keep all other definitions. The dependence on L is as follows.

1. Put Λ := e^66 (any upper bound on e^(2Λ₀) may be used for Λ, since Λ occurs only in upper bounds). Λ₀ = (8/3)ε² + 16(ε² + ε√(ln(1000 L²)/2)) ≤ 33 for every L ≥ 2 (the square root term is at most √(ln 4000 / 4) at L = 2 and decreases), so e^(2Λ₀) ≤ e^66 = Λ is an absolute constant.
2. Put Γ := C₁ L² with C₁ := 4000 Λ. Section 7 needs x = m^(−2^L) ≤ 1/(4800 L) and Γ ≥ 4000 Λ L². The first holds for L ≥ 4 and m ≥ 3, since 3^(2^L) ≥ 4800 L for L ≥ 4. Nothing else requires m to be large in terms of L; in particular m is not tied to A.
3. With M = 200 Λ L and c = (32M)^(−1/2) = Θ(L^(−1/2)) the arithmetic of Section 8 does not depend on L otherwise. Σ ≤ C₀ m^(qσ) with C₀ = 2 + (L − 1)√Γ/ε + 1/(2c) = O(L^(5/2)) (√Γ = √C₁ L, 1/ε = L^(1/2), 1/(2c) = O(L^(1/2))); N = m^(qσ) ≤ α^L; T ≤ 2α^(2L) (T is about α^(2L − 1 + (3/2)2^(−L))), so ln(NT) ≤ 3L ln α + 1.
4. The other conditions on m (n_{l+1} ≤ n_l/4, n_{L−1} ≥ 8, κ_{L−1} ≥ δ, δ ≤ 1/4, κ_1 ≤ 1/4, m^q ≥ 3) hold for L ≥ 4 and m ≥ 3: ν_l − ν_{l+1} = δ_{l+1} − δ_l ≥ 1/4 and ν_{L−1} = δ_L − δ_{L−1} ≥ 0.9 (L ≥ 4), so n_{l+1}/n_l ≤ m^(−q/4) ≤ 3^(−2^(L−1)) ≤ 1/4 and n_{L−1} ≥ 3^(0.9·2^(L+1)) ≥ 8; κ_{L−1}/δ = (ε/(c√Γ)) m^(q(δ_L − δ_{L−1})) ≥ (1/(2L)) 3^(0.9 · 2^(L+1)) ≥ 1 because ε/(c√Γ) = L^(−1/2)·√(32M)/(√C₁ L) = (80√(ΛL)/√(4000Λ))·L^(−3/2) ≥ 1/(2L); δ ≤ c ≤ 1/4; κ_l ≤ ε/√Γ ≤ 1/4; m^q ≥ 3.

**Theorem 2.** There are absolute constants C₁, c₁, C₂ > 0 such that for every integer L ≥ 4 and every integer m ≥ 3, with q = 2^(L+1), α = m^q and Γ = C₁L²: the batch structure has hardness exactly α, N ≤ α^L and T ≤ 2α^(2L); the random instance is supported on instances with Σ ≤ C₂ L^(5/2) m^(qσ); and every randomized algorithm has expected regret at least c₁ L^(−1/2) m^(q(L+1/2)) on it. Hence some instance has regret at least c₁′ L^(−3) α^(2 − (3/2)2^(−L)) Σ.

*Real base.* Theorem 2 is stated for integer m only so that the batch lengths c_i = m^(qi), b_j = m^(qβ_j) and the arm counts n_l = m^(qν_l) are integers; all exponents qi, qβ_j, qν_l are integers, so these expressions are defined for every real m ≥ 3, and one rounds them down: c_i = ⌊m^(qi)⌋, b_j = ⌊m^(qβ_j)⌋, n_l = ⌊m^(qν_l)⌋ (0 ≤ l ≤ L−1, so N = n_0 is rounded down too), n_L = 2, with the real definitions κ_l = ε m^(−qδ_l)/√Γ, S_j = Γ m^(2qδ_J) and δ = c m^(−qσ) kept. Since qν_(L−1) = q − 3, n_(L−1) ≥ ⌊3^(q−3)⌋ ≥ 5·10^13; put η_L = 2/⌊3^(q−3)⌋ ≤ 10^(−13). Integrality of m is used in the proof of Theorem 2 only to make these numbers integers. Every exact identity is used in one direction only and tolerates the factor 1 + O(η_L): (C2) b_j/n_(j−2) = m^(2qδ_(j−1)) is used in the inequalities of Lemma H and in T_0 (the factor 1 + 3η_L is absorbed into the slack of the budget 0.012 + 0.012 + 0.005 ≤ 0.03); the swap lemma uses only the sizes n_l and n_(l+1) ≤ n_l/4 (which holds with floors); P_0 ≤ 3b_1, t_(i−1) ≤ 2b_(i−1), P_0/(N − P_0) ≤ 4x, κ_(L−1) ≥ δ and x ≤ 1/(4800 L) are monotone in m and hold for m ≥ 3 (checked with exact rational arithmetic for L = 4, …, 9 and several real m ∈ [3, 9)). The hardness lies in [m^q − 1, m^q (1 + 2η_L)]. The conclusions of Theorem 2 hold for real m ≥ 3 with hardness h ∈ [m^q − 1, m^q(1 + 2η_L)], N ≤ m^(qσ) and T ≤ 2 (m^q)^(2L), with the same absolute constants up to a factor 2 in c₁.

**Corollary 2.** There is an absolute constant α₀ such that for every real α ≥ α₀ there are L ≤ log₂ ln α and a batch structure of hardness in [α/2, α] with N ≤ α^L and T ≤ 2α^(2L), such that every randomized algorithm has regret at least c α² Σ L^(−3) ≥ c α² Σ (log₂ ln α)^(−3) on some instance of the family (c > 0 absolute). *Proof.* Let L ≥ 4 be maximal with 3^(2^(L+1)) (1 + 2η_L) ≤ α, put q = 2^(L+1) and m = (α/(1 + 2η_L))^(1/q) ≥ 3. By maximality, α < 9^q (1 + 2η_(L+1)) ≤ 9^q (1 + 2η_L), so m < 9 and m^(−3) > 1/729. The hardness h satisfies h ≤ m^q (1 + 2η_L) = α and h ≥ m^q − 1 ≥ α/2. Since q(L + 1/2) − qσ = 2q − 3, Theorem 2 for the real base m gives, for every randomized algorithm and some instance of the family,
 regret ≥ c₁′ L^(−3) (m^q)² m^(−3) Σ ≥ c α² Σ L^(−3),
and ln α ≥ q ln 3 gives L ≤ log₂ ln α. The structure has N ≤ α^L, T ≤ 2α^(2L), and the upper bound of [645] on it is O(α² log(NT) Σ) with log(NT) ≤ 3L ln α + 1. So on the family the worst-case regret is α² Σ up to a factor of order (ln α)(log₂ ln α)^(O(1)). In particular no upper bound of the form α^(2−c) Σ · polylog(N, T) with c > 0 can hold for every batch structure. As before this is a statement about the family and not about the minimax regret over all instances; the constant α₀ is very large.

## 10. A bottom level of M near-tied arms: a factor √(ln M)

Setting of Section 9 (θ = 1/2, q = 2^(L+1), α = m^q, σ = L − 3/2 + (3/2)2^(−L), D := m^(−qσ)) with the following changes. Put ε = (ln(1000 L²))^(−1/2), so that Λ₀ = (8/3)ε² + 16(ε² + ε√(ln(1000 L²)/2)) ≤ 13.3 and Λ := e^27 ≥ e^(2Λ₀) is an absolute constant; put Γ = 4000 Λ L², ρ′ = 1/(500 L²), G = 800 Λ and c = 0.08/√G. Let M ≥ 10⁴ be an integer.

*Batches and arms.* n_l = M m^(qν_l) (0 ≤ l ≤ L − 1), and the last set K_L has n_L = M arms (instead of two); batch lengths b_j = M m^(qβ_j) (1 ≤ j ≤ L + 2); prelude c_i = α^i for every i ≥ 1 with α^i ≤ b_1. A uniformly random arm u of K_L has mean 1/2 + δ′, the other M − 1 arms of K_L have mean 1/2, where δ′ = c √(ln M) D. Levels 1 ≤ l ≤ L − 1 and κ_l = ε m^(−qδ_l)/√Γ are as before. Assume δ′ ≤ κ_(L−1), that is

 ln M ≤ c′ α² m^(−6) / (L² ln L), c′ = 31.25 ln L/ln(1000 L²) ≥ 4.4,

(note κ_(L−1)/D = (ε/√Γ) α m^(−3) because δ_L − δ_(L−1) = 1 − (3/2)2^(−L)). Then every κ_l ≤ 1/8.

**Theorem 3.** There are absolute constants c₃, c′ > 0 such that for every integer L ≥ 4, every integer m ≥ 3, α = m^(2^(L+1)) and every integer M ≥ 10⁴ with ln M ≤ c′ α² m^(−6)/(L² ln L) there is a batch structure of hardness exactly α, with N ≤ M α^L arms and T ≤ 2 M α^(2L), such that every randomized algorithm has, on some instance of the family,

 expected regret ≥ c₃ m^(−3) L^(−2) (ln L)^(−1/2) α² √(ln M) Σ.

For every real α ≥ α₀ the same holds with hardness in [⌊α⌋, α], a real m ∈ [3, 9) and L ≤ log₂ ln α (batch lengths and arm counts rounded down as in Section 9, and the prelude c_i = ⌊α⌋^i).

*Proof.*

*Numbers.* The ratios b_j/n_(j−2) = m^(2qδ_(j−1)) do not depend on M, so Γ, S_j and the identities S_j κ_J² = ε² are unchanged. The ratios of consecutive batches are α, c₁/t₀ = α, b₁/c_k < α, so the hardness is exactly α; P₀ ≤ 3b₁ and b₁/N = m^(−q/2) = x as before. Σ ≤ 2n₀ + Σ_l n_l/κ_l + M/δ′ ≤ C₀ M D^(−1) with C₀ = 2 + (L − 1)√Γ/ε + 1/(c√(ln M)) = O(L² √(ln L)); and δ′ b_(L+2) = c √(ln M) M m^(q(L+1/2)), whose ratio to M D^(−1) is c √(ln M) α² m^(−3). (The factor M of Σ and of the last batch cancel; what remains is the gain √(ln M) in the gap.)

*Ladder lemmas.* Sections 4 to 7 use the last set only through (i) |mean − 1/2| ≤ κ_J, true because δ′ ≤ κ_(L−1), and (ii) its size |A| in the swap bound (S). Apply them to the two role sets A = {u} and A = K_L ∖ {u}. The result: P(some D_r fails) ≤ π, and on D := D_(L+2) the probability that u is bad at some stage is at most ε_(L+1), and E[number of bad arms in K_L ∖ {u}] ≤ ε_(L+1)(M − 1), with (2L + 1)ε_(L+1) ≤ 0.03. Level L − 1 keeps at least 3/4 of its arms since n_(L−1) ≥ 8M.

*Few pulls per final arm.* By (S) with A = {u}, E[pulls of u in batch j; u good_j, X_j ≥ n_(j−2)/4] ≤ 4Λ b_j/n_(j−2); summed over 2 ≤ j ≤ L + 1 this is at most 8Λ D^(−2); likewise at most 8Λ(M − 1)D^(−2) in total for K_L ∖ {u}. Put T₀ = G D^(−2). By Markov's inequality u (while good) receives more than T₀ pulls with probability at most 0.01, and in expectation at most 0.01(M − 1) good arms of K_L ∖ {u} do.

*Fine arms.* For an arm with s pulls and k successes before the last batch let λ = k ln(1 + 2δ′) + (s − k) ln(1 − 2δ′) (the log-likelihood ratio of "best" against "other"). Call the arm fine if s ≤ T₀ and |λ| ≤ (1/4) ln M; this depends on the history only. With g = c√G = 0.08 we have δ′² T₀ = g² ln M, and by Hoeffding's maximal inequality, with probability at least 0.99, for either role and all s ≤ T₀, |k − s/2| ≤ sδ′ + √(T₀ ln 200 / 2), so |λ| ≤ 6.4 g² ln M + 6.9 g √(ln M) ≤ (1/4) ln M for M ≥ 10⁴ (δ′ ≤ 1/8). Let Y be the number of fine arms of K_L ∖ {u}. Then P(u not fine, D) ≤ ε_(L+1) + 0.02, E[number of arms of K_L ∖ {u} that are not fine; D] ≤ (ε_(L+1) + 0.02)(M − 1), and P(Y < M/4, D) ≤ 2.1(ε_(L+1) + 0.02).

*Swap inside K_L.* Fix a history h and an arm i. For an instance I with u(I) = i fine and a fine arm w of K_L ∖ {i}, let I′ exchange the roles of i and w. The prior is the same, I is determined by (I′, i) since w = u(I′), and P_I(h)/P_(I′)(h) = e^(λ_i − λ_w) ≤ M^(1/2). Summing over the at least M/4 choices of w,

 (M/4) P(u = i, i fine, Y ≥ M/4, h) ≤ M^(1/2) P(h), so P(u = i, i fine, Y ≥ M/4 | h) ≤ 4 M^(−1/2) ≤ 0.04

for every history h.

*End.* Given the history h and the internal randomness, at most one arm i*(h) receives more than half of the last batch, and P(u = i*) ≤ 0.04 + π + (ε_(L+1) + 0.02) + 2.1(ε_(L+1) + 0.02) ≤ 0.16. Otherwise at least b_(L+2)/2 pulls go to arms with gap at least δ′, so E[regret] ≥ 0.4 δ′ b_(L+2). Dividing by Σ ≤ C₀ M D^(−1) gives the claim for integer m; some instance of the support has regret at least this multiple of its own Σ. For real α one replaces the prelude by ⌊α⌋^i and the other batch lengths and arm counts by their integer parts, which changes the ratios b_j/n_(j−2) by factors 1 + O(10⁻¹⁰). ∎

**Corollary 3.** Take ln M = c′ α² m^(−6)/(L² ln L) (an integer M ≥ 10⁴). Then log(NT) = O(α²) and every randomized algorithm has regret at least c m^(−6) α³ Σ/(L³ ln L) (so c α³ Σ/(L³ ln L) for m < 9, the range of the real-α version) on some instance, for L ≥ 4, α = m^(2^(L+1)); in particular no bound of the form O(α² Σ + Σ log(NT)) holds uniformly over N, T and batch structures. More generally, for L ln α ≤ ln M ≤ c′ α² m^(−6)/(L² ln L) one has ln M = Θ(log(NT)) on the structure of Theorem 3, so the regret is at least m^(−3) α² √(log(NT)) Σ divided by a power of log log α (for m < 9 an absolute constant replaces m^(−3)), against the upper bound O(α² log(NT) Σ) of [645]. The statement concerns structures with N ≥ M α^(L−3/2) arms; it says nothing for a fixed number of arms.

## 11. Two arms: regret of order (α + ln T)/Δ

**Theorem 4.** Let N = 2, rewards in [0, 1], T ≥ 2 known, the batches fixed and known, α = max_j b_j/t_(j−1) with t_0 = 1 (so α ≥ b_1), and Δ the gap. There are an algorithm F and an absolute constant C such that for every gap Δ ∈ (0, 1] its expected regret is at most min{Δ T, C (α + ln T)/Δ}. The upper bound of [645] for two arms is of order α ln T/Δ (its Proposition 3 with N = 2); the bound here has the sum α + ln T in place of the product.

*Algorithm F.* Merge consecutive batches until b_1 ≥ 2 and b_j ≥ 2 b_(j−1) for all j ≥ 2 as in [645]; then t_(j−1) ≤ 2 b_(j−1) ≤ b_j for all j except possibly the last, and the hardness of the merged structure is at most 4α + 2. Batch 1: split evenly. Before batch j ≥ 2: let n_j be the smaller of the two pull counts, d_j the difference of the empirical means of the first n_j samples of each arm, x_j = n_j d_j². The leader is the arm with the larger empirical mean on these samples (sign of d_j). With K = 2048 the other arm gets

 min{ b_j/2, max{ ⌈(b_j/2) e^(−x_j/64)⌉, 1[x_j ≥ 1] (K ln T/d_j² − its pull count)⁺ } }

pulls, rounded up, and the leader gets the rest of the batch.

*Proof.* Let arm 1 be the best, t = t_(j−1), z = t Δ². Rewards in [0, 1] give a sub-Gaussian proxy variance of 1/2 for each centred term.

1. *Concentration.* For a dyadic block of values of n, the probability that some n in the block has √n |d(n) − Δ| > √λ is at most 2e^(−λ/4) (maximal inequality; the union over n in the block handles the random n_j, because d(n) is defined on the first n samples of each arm).
2. *Shortage.* Call batch j *done* if n_j Δ² ≥ (K/4) ln T. Let f_j(r) = P(j not done and n_j < t_(j−1)/(8r)), r ≥ 2. Both arms receive at least b_(j−1)/2 ≥ t_(j−1)/4 pulls from the even part (the leader gets at least b/2 and the quota of the other arm is at least (b/2)e^(−x/64)), hence n_j ≥ t_(j−1) e^(−x_(j−1)/64)/4, and n_j < t_(j−1)/(8r) forces x_(j−1) ≥ 64 ln r. If the deviation of d at n_(j−1) were at most √x_(j−1)/2, the sign of d would be right and d ≤ 2Δ, so the top-up would make j done or give each arm half of the batch, a contradiction. So the deviation exceeds √(16 ln r), which has probability at most 2r^(−4) per dyadic block; the blocks with n_(j−1) ≥ t_(j−2)/(8r²) number at most 2 log₂ r + 4. Hence f_j(r) ≤ (4 log₂ r + 8) r^(−4) + f_(j−1)(r²) with f_2 = 0, which gives f_j(r) ≤ C r^(−3) uniformly in j.
3. *Batches with z < 1.* The cost is at most Δ b_j ≤ α z/Δ; z at least doubles from batch to batch, so these batches cost O(α/Δ) in total (batch 1 costs at most Δ b_1 ≤ α Δ ≤ α/Δ, since b_1 ≤ α and Δ ≤ 1).
4. *Batches with z ≥ 1 that are not done.* On the event n_j ≈ t 2^(−i) the leader is wrong or d_j < Δ/2 with probability at most 2e^(−c z/2^i), and the cost is at most α z/Δ; otherwise x_j ≥ n_j Δ²/4 and the exponential quota costs at most (α z/Δ) e^(−c z/2^i). With step 2 the expected cost is at most (C α z/Δ) Σ_i min{2^(−3i), e^(−c z/2^i)} ≤ C α (ln z + 1)³/(z² Δ); since z at least doubles, the total over these batches is O(α/Δ).
5. *Done batches.* A wrong leader or d_j < Δ/2 has probability at most T^(−2) there (n_j Δ² ≥ 512 ln T), and otherwise x_j ≥ 128 ln T, so the quota e^(−x_j/64) is at most T^(−2): total O(1/Δ).
6. *Top-ups.* While d_j ≥ Δ/2 the target for the worse arm is at most 4K ln T/Δ² pulls in total (not per batch), so all top-ups together cost at most 4K ln T/Δ. Top-ups under the bad event are inside steps 4 and 5; rounding the quotas up costs at most Δ per merged batch, O(ln T) in total.

Adding the contributions, the regret is O((α + ln T)/Δ), and it is at most Δ T trivially. ∎

*Remark.* The α-part is paid only through b_j ≤ α t_(j−1) times the probability (or the quota) of a pull on the wrong arm, which sums over the doubling grid because the exploration rate decays like e^(−c x) from x = O(1) on; ln T is paid once, by a cap on the total pull count of the worse arm. Plain successive elimination keeps an even split until x ≈ ln T, so its last undecided batch can cost α ln T/Δ.

## 12. An upper bound below the product α² log(NT) Σ

**Setting.** Rewards in [0, 1], a unique best arm *, N ≥ 2, batch lengths and T known, hardness α (t_0 = 1). The learner knows a number H ≥ max{N, Σ} (the gaps are at most 1, so Σ ≥ N − 1 and H = 2Σ is allowed). Blocks: block 1 consists of the batches up to the first time t ≥ N; afterwards a block is closed as soon as it has at least twice the length of the previous block; b_1, …, b_B are the block lengths. Put a = 6α, a_j = b_j/b_(j−1), Ξ = 2 ln(NT) and

 s = min{ #{j ≥ 2 : a_j > √(2a)}, 1 + ln(16 Ξ H²)/ln(2a) } (the long jumps), ζ = (s + 2) ln(aΞ), G = 256 a² H² ζ,

J = the largest index with b_1, …, b_J ≤ G, and κ̄ = Σ_(2≤j≤J) a_j/a. If k is the number of batches longer than N, then s ≤ k and κ̄ ≤ k + (2 + log₂(G/N))/(2α).

**Theorem 5.** There are a batch-aware algorithm with input H and an absolute constant C such that for every instance with a unique best arm and Σ ≤ H the expected regret is at most C [ κ̄ α² √(ζ log(NT)) + α log(NT) ] H (explicitly [3α + 64aΞ + 182a² κ̄ √(ζΞ) + 620] H + 1). If T < N, or in the first block alone, the regret is at most 3αΣ.

*Consequences.* (i) For structures with κ̄ and s bounded (for instance, at most a constant number of batches longer than N and α ≥ log(G/N)), the regret is at most C [α² √(log(NT) log(α log(NT))) + α log(NT)] H; the product α² log(NT) of [645] is replaced by α² √(log(NT) log(α log(NT))), and the second term is absorbed when α ≥ √(log(NT)). (ii) On the structures of Section 10 (with m ∈ [3, 9), α ≥ α₀ and L ln α ≤ ln M ≤ c′ α² m^(−6)/(L² ln L)) the blocks are block 1 (ending with b_2) and the single batches b_3, …, b_(L+2), so κ̄, s ≤ L ≤ log₂ ln α, and every instance has N ≤ Σ ≤ C₀N with C₀ = O(L² √(ln L)); with H = C₀N the regret is at most C α² √(log(NT)) · √(ln α) · (log log α)^(O(1)) N, while Theorem 3 gives the lower bound c α² √(ln M) N/(L² √(ln L)) on the family with ln M = Θ(log(NT)). So on these structures the minimax regret over the instances with Σ ≤ H is α² √(log(NT)) H up to a factor √(ln α) (log log α)^(O(1)). (iii) Minimum with the bound of [645]: the coefficients X = κ̄ α² √(ζ log(NT)) + α log(NT) and α² log(NT) are computed from H, N, T and the batch lengths, so one may choose in advance between the algorithm of Theorem 5 and the algorithm of [645]; the chosen algorithm has regret at most C min{X, α² log(NT)} H.

*Algorithm.* Block 1 is an even split: c_1 = p_1 = ⌊b_1/N⌋, 𝒦_1 = 𝒜_1 = [N], m_1 = N. For j ≥ 2: m_j = min{m_(j−1), ⌈G/b_j⌉}. *Safe set* after block j: 𝒜_(j+1) = { i ∈ 𝒜_j : μ̂_i + √(Ξ/n_i) ≥ max_(k∈𝒜_j) (μ̂_k − √(Ξ/n_k)) }, with all samples so far (μ̂_i the empirical mean, n_i the pull count). *Block j ≥ 2.* (a) Safe pulls: top up every arm of 𝒜_j to c_j samples, c_j = max{ c_(j−1), ⌊min{b_j/(4|𝒜_j|), 4a c_(j−1)}⌋ }. (b) If j ≤ J: main pulls p_j = ⌊b_j/(2|𝒦_j|)⌋ for each arm of 𝒦_j, and the rest of the block goes evenly to 𝒦_j. If j > J: the rest goes to the leader ℓ, the best arm of 𝒦_J in the main samples of block J if ℓ ∈ 𝒜_j, else any arm of 𝒜_j. *Main sets.* x_i = mean of the main samples of block j only (block 1: the first p_1 samples). 𝒦′ = { i ∈ 𝒦_j ∩ 𝒜_(j+1) : x_i ≥ max_(k∈𝒦_j) x_k − 2√(Ξ/p_j) }; 𝒦_(j+1) = the m_(j+1) arms of 𝒦′ with the largest x_i (all if fewer; one arbitrary arm of 𝒜_(j+1) if 𝒦′ is empty). So |𝒦_j| ≤ m_j and 𝒦_j ⊂ 𝒜_j. The new element against [645] is the fixed size m_j ≈ α² H² ζ/b_j of the candidate set.

*Proof.* **Numbers.** b_1 ≤ 2αN (before its last batch t < N). For j ≥ 2, t_(j−1) ≤ 2b_(j−1), and before the last batch of block j at most 4b_(j−1) rounds have passed, so b_j ≤ 2b_(j−1) + 4αb_(j−1) ≤ a b_(j−1); for j < B, b_j ≥ 2b_(j−1); B ≤ 2 + log₂ T ≤ 2Ξ. N b_1 ≤ 2αN² ≤ G. For j ≤ J: m_j ≤ 2G/b_j, hence p_j ≥ b_j/(4m_j) ≥ b_j²/(8G) for j < B (for j = 1, p_1 ≥ b_1/(2N)). Safe pulls use at most b_j/4 and main pulls at most b_j/2 of block j.

**E1.** Means of windows of consecutive samples of length n of any arm are within √(Ξ/n) of the truth, with probability at least 1 − 2NT² e^(−2Ξ) ≥ 1 − 1/T. On E1, * ∈ 𝒜_j for all j, and every i ∈ 𝒜_(j+1) has Δ_i ≤ 4√(Ξ/c_j).

**E2.** Let U_j = { i ∈ 𝒦_j : |x_i − μ_i| > √(ζ/p_j) }. Given the past, 𝒦_j and p_j are fixed and the main samples are fresh, so each arm is in U_j with probability at most 2e^(−2ζ). Let E2 be the event that for j < J, * ∉ U_j, and |U_j| < m_(j+1)/2 if m_(j+1) < m_j, and that U_J is empty if J < B. Since m_j/m_(j+1) ≤ 2a when m_(j+1) < m_j, and m_J ≤ 2G/b_J ≤ 2a if J < B, Markov's inequality gives P(not E2) ≤ 20aΞ e^(−2ζ).

**Claim A.** On E1 and E2, * ∈ 𝒦_j for all j ≤ J, and ℓ = * if J < B. Let * ∈ 𝒦_j, j < J. By E1, * ∈ 𝒦′ and * ∈ 𝒜_(j+1). If m_(j+1) = m_j nothing is cut. Otherwise, if * were cut, then m_(j+1) arms i ≠ * of 𝒦_j would have x_i ≥ x_*. Those outside U_j have Δ_i ≤ 2√(ζ/p_j) =: h. At most Hh arms have 0 < Δ_i ≤ h (each adds at least 1/h to Σ), and Hh ≤ 2H√(8Gζ)/b_j ≤ 2√8 a H √(Gζ)/b_(j+1) ≤ (2√8/16) G/b_(j+1) < m_(j+1)/2. With |U_j| < m_(j+1)/2 this gives fewer than m_(j+1) arms, a contradiction. For j = J < B: b_J > G/a, so p_J ≥ G/(8a²) = 32H²ζ, and an arm beating * would have Δ_i ≤ 2√(ζ/p_J) < 1/H ≤ Δ_i, a contradiction.

**Regret on E1 and E2.** Block 1: each arm gets at most 3α pulls and Δ_i ≤ 1/Δ_i, so at most 3αH. Safe pulls: an arm i ∈ 𝒜_j (j ≥ 2) has c_(j−1) ≤ 16Ξ/Δ_i², so its last target is at most 64aΞ/Δ_i²; in total at most 64aΞ H. Other pulls in block j + 1 ≤ J go to arms of 𝒦_(j+1) with Δ_i ≤ 4√(Ξ/p_j) ≤ 4√(8GΞ)/b_j, at cost at most a_(j+1) · 4√(8GΞ) ≤ 182 a a_(j+1) √(ζΞ) H; the sum is at most 182a² κ̄ √(ζΞ) H. In blocks j > J all other pulls go to *.

**Regret on E1 without E2.** All pulls in block j ≥ 2 go to arms of 𝒜_j, so its cost is at most 4b_j √(Ξ/c_(j−1)), and 0 if 𝒜_j = {*}. Let y_j = b_j² Ξ/(H² c_j); the cost of block j is at most 4a_j H √(y_(j−1)), and y_1 ≤ 2Nb_1Ξ/H² ≤ 4αΞ ≤ aΞ. If 𝒜_j ≠ {*}, then 4H√(Ξ/c_(j−1)) ≥ 1 and |𝒜_j| ≤ 8H√(Ξ/c_(j−1)) = 8H²√(y_(j−1))/b_(j−1); always c_j ≥ min{b_j/(4|𝒜_j|), 4ac_(j−1)}/2. So either y_j ≤ 64aΞ √(y_(j−1)), or y_j ≤ (a_j²/(2a)) y_(j−1); the second case multiplies c by at least 2a, and c_(j−1) ≤ 16ΞH² as long as 𝒜_j ≠ {*}, so it happens at most 1 + ln(16ΞH²)/ln(2a) times. By induction y_j ≤ (64aΞ)² a^s; with at most 2Ξ blocks the cost is at most 512a²Ξ² a^(s/2) H. Multiplying by P(not E2) gives at most 10240 a³Ξ³ a^(s/2) (aΞ)^(−2s−4) H ≤ 10240H/(aΞ) ≤ 620H. Adding the contributions proves the theorem; E1 fails with probability at most 1/T and costs at most 1. ∎

*Why the square root.* Because Σ ≤ H bounds how many arms can be nearly tied with *, constant information ζ per level suffices for the size rule. log(NT) enters once, through the few lucky arms among those kept, which may be √(Ξ/p) worse; in [645] it also enters the set size, since every arm within √(Ξ/p) of the best is kept. *Limits.* The bound scales with the known H and not with the unknown Σ; with many long batches the factor κ̄ makes it no better than [645]; log T still sits under the square root.

## 13. The upper bound below the product without knowledge of Σ

Setting as in Section 12. Claims A, B, C and the numbers (N1) to (N8) below are numbered within this section. Stochastic bandits with N ≥ 2 arms, rewards in [0, 1], means fixed in advance (an oblivious instance), a unique best arm *, gaps Δ_i, Σ = Σ_(i ≠ *) 1/Δ_i. The batch lengths, N and T are known. Inside a batch the allocation depends only on the feedback of earlier batches. The hardness is α = max_j (length of batch j)/t_(j−1) with t_0 = 1, so α ≥ 1. Regret means expected pseudo-regret, that is, the expected sum of the gaps of the pulled arms. [645] is arXiv:2611.17500. Theorem 5 is the bound of Section 12, whose algorithm needs a number H ≥ max{N, Σ} as input.

### 13.1 Statement

*Blocks.* If T ≥ 2N, block 1 consists of the batches up to the first time t ≥ 2N; afterwards a block is closed as soon as it has at least twice the length of the previous block, and the last block may be unfinished. If T < 2N there is one block. Let b_1, …, b_B be the block lengths. Put

 a = 6α, a_j = b_j/b_(j−1), Ξ = 2 ln(NT), q = ⌈4aΞ⌉,
 s = #{2 ≤ j ≤ B : a_j > √(2a)}, ζ = (s + 2) ln(aΞ).

All these numbers are computed from N, T and the batch lengths. The next two occur in the bound only, not in the algorithm:

 G_Σ = 392 a² Σ² ζ, κ = Σ_(2 ≤ j ≤ B, b_(j−1) ≤ G_Σ) a_j/a.

**Theorem 6.** There is an algorithm with input N, T and the batch lengths only, such that for every N ≥ 2, every T ≥ N, every batch structure and every instance with rewards in [0, 1] and a unique best arm, its regret is at most

 [ 5α + 64aΞ + 317 a² κ √(ζΞ) + 2825 ] Σ + 1 ≤ C [ κ α² √(ζ log(NT)) + α log(NT) ] Σ

with an absolute constant C. If k is the number of batches longer than N, then s ≤ k and κ ≤ k + log₂(G_Σ/N)/(2α).

So the known H of Theorem 5 is replaced by the true Σ of the instance, with the same form of the bound and no extra power of α. The definitions of ζ and κ differ slightly from those of Theorem 5. Here s counts all long jumps between blocks, whereas in Theorem 5 their number is capped at 1 + ln(16ΞH²)/ln(2a); the two agree up to constants when the number of long jumps is below that cap, for example on the structures of Theorem 3, and for a fixed Σ and block ratios of order α with T → ∞ the value of ζ here can be larger by a factor of order ln T/(ln Σ + ln ln T + ln α). Also κ runs one block further and uses the threshold G_Σ = 392 a² Σ² ζ instead of G. A cap with Σ in place of T is not obtained without knowing Σ.

*Choice in advance.* Put κ_all = Σ_(2 ≤ j ≤ B) a_j/a ≥ κ. The numbers X = κ_all α² √(ζ log(NT)) + α log(NT) and α² log(NT) are computed from N, T and the batch lengths, so one may choose in advance between the algorithm above and the algorithm of [645]; the chosen algorithm has regret at most C min{ κ_all α² √(ζ log(NT)) + α log(NT), α² log(NT) } Σ.

**Corollary 4.** On the batch structures of Theorem 3 with m ∈ [3, 9), α ≥ α₀ and L ln α ≤ ln M ≤ c′ α² m^(−6)/(L² ln L), the algorithm of Theorem 6 has regret at most α² √(log(NT)) Σ · √(ln α) (log log α)^(O(1)) on every instance with a unique best arm, whatever its Σ. By Theorem 3 every randomized algorithm, also one that is told an upper bound of order Σ (log log α)^(O(1)) on Σ, has regret at least α² √(log(NT)) Σ (log log α)^(−O(1)) on some instance. Hence on these structures not knowing Σ costs at most a factor √(ln α) (log log α)^(O(1)).

*Proof of Corollary 4 from Theorem 6.* Block 1 ends with b_2, since b_1 < N and b_2 ≥ 2N, and b_3, …, b_(L+2) are single blocks. So κ ≤ L and s ≤ L, with L ≤ log₂ ln α. Since Ξ = O(α²), ln(aΞ) = O(ln α) and αΞ = O(α² √Ξ). The instances of Theorem 3 satisfy N ≤ 2Σ and Σ ≤ C₀N with C₀ = O(L² √(ln L)). ∎

### 13.2 Algorithm

*Block 1.* Even split. Put p_1 = c_1 = ⌊b_1/N⌋, 𝒦_1 = [N], v_i = mean of the first p_1 samples of arm i, 𝒜_1 = [N].

*Safe sets.* After block j, with all samples so far (empirical mean μ̂_i, pull count n_i),
 𝒜_(j+1) = { i ∈ 𝒜_j : μ̂_i + √(Ξ/n_i) ≥ max_(k ∈ 𝒜_j) (μ̂_k − √(Ξ/n_k)) }. It is never empty.

*Pruning after block j < B.* Given a set 𝒦_j with values v_i, each the mean of p_j samples, let r = ⌈|𝒦_j|/q⌉ and let y be the r-th largest value v_i in 𝒦_j. Put
 S_(j+1) = { i ∈ 𝒦_j : v_i ≥ y − 2√(ζ/p_j) } ∩ 𝒜_(j+1) (one arbitrary arm of 𝒜_(j+1) if this is empty).
If r = 1 put A_(j+1) = ∅. If r ≥ 2 let A_(j+1) = (the r arms of 𝒦_j with the largest v_i, ties broken arbitrarily) ∩ 𝒜_(j+1) and θ_(j+1) = y + 3√(ζ/p_j).

*Block j ≥ 2.* (a) Safe pulls: every arm of 𝒜_j is topped up to c_j samples, c_j = max{ c_(j−1), ⌊min{b_j/(4|𝒜_j|), 4a c_(j−1)}⌋ }. (b) Main pulls: ⌊b_j/(4|S_j|)⌋ for every arm of S_j; let x_i be their mean. (c) Extra pulls, if A_j ≠ ∅: ⌊b_j/(4|A_j|)⌋ further pulls for every arm of A_j; let z_i be their mean. (d) The rest of the block goes evenly to S_j.

*Resolution after block j, 2 ≤ j < B.* If A_j ≠ ∅ and max_(i ∈ A_j) z_i > θ_j, then 𝒦_j = A_j, v = z and p_j = ⌊b_j/(4|A_j|)⌋. Otherwise 𝒦_j = S_j, v = x and p_j = ⌊b_j/(4|S_j|)⌋. Then prune.

*Why two candidate sets.* The r-th largest value y is a reference level that a few unusually lucky arms cannot move. If the best arm lies far above y, then it is among the top r arms, and the crowd near y can be dropped. If it does not, the crowd near y is small, because Σ limits how many arms are nearly tied with the best. The data of one block do not tell these cases apart. The top r arms are so few that one further block estimates them all very precisely, and this decides. The number Σ is never needed.

### 13.3 Numbers

If Σ > T the theorem is trivial, since the regret is at most T. Let Σ ≤ T. Also Σ ≥ N − 1 ≥ N/2.

**(N1)** Ξ ≥ 2 ln 4 > 2.77, aΞ > 16.6, ζ ≥ 2 ln(16.6) > 5.6.

**(N2)** b_1 ≤ 4αN: before its last batch t < 2N, and that batch has length at most α · 2N; so b_1 ≤ 2N + 2αN.

**(N3)** Let j ≥ 2. The lengths of finished blocks at least double, so t_(j−1) ≤ 2b_(j−1) (here t_(j−1) is the time at the end of block j − 1). Before its last batch block j has length below 2b_(j−1), so that batch has length at most 4αb_(j−1). Hence b_j ≤ (2 + 4α)b_(j−1) ≤ a b_(j−1). For j < B we have b_j ≥ 2b_(j−1), so b_j ≥ 2^j N ≥ 4N.

**(N4)** B ≤ 2 + log₂ T ≤ 2Ξ.

**(N5)** For 2 ≤ j < B, p_j ≥ b_j/(8|𝒦_j|), because the argument of the floor is at least 1; and p_1 ≥ b_1/(2N).

**(N6)** Budget: (a) uses at most b_j/4, since c_j > c_(j−1) implies c_j ≤ b_j/(4|𝒜_j|); (b) and (c) use at most b_j/4 each. So (d) is feasible. All pulls of block j go to arms of 𝒜_j, and all pulls other than (a) go to arms of S_j, since A_j ⊂ S_j ⊂ 𝒜_j.

**(N7)** Let r = ⌈|𝒦_j|/q⌉ ≥ 2 and j + 1 < B, and let p′ = ⌊b_(j+1)/(4|A_(j+1)|)⌋. Then |A_(j+1)| ≤ r ≤ 2|𝒦_j|/q, so p′ ≥ b_(j+1) q/(16|𝒦_j|) ≥ b_j q/(8|𝒦_j|) ≥ (q/8) p_j ≥ 3Ξ p_j (as p_j ≤ b_j/|𝒦_j| and q ≥ 4aΞ ≥ 24Ξ). Hence √(Ξ/p′) ≤ √(1/(3p_j)) ≤ √(ζ/p_j).

**(N8)** The bounds on s and κ. A block j ≥ 2 without a batch longer than N has b_j < 2b_(j−1) + N ≤ 3b_(j−1). So a_j ≤ 3 < √(12α) = √(2a), and this block is not counted in s; and a_j/a ≤ 1/(2α). Every other block contributes at most 1 to κ. The indices in κ satisfy 2^(j−1) N ≤ b_(j−1) ≤ G_Σ, so there are at most log₂(G_Σ/N) of them.

### 13.4 Two events

**E1.** For every arm and every window of n ≥ 1 consecutive samples of that arm (among its first T), the window mean is within √(Ξ/n) of the true mean. By Hoeffding's inequality and a union bound over at most NT² windows, P(not E1) ≤ 2NT² e^(−2Ξ) = 2NT² (NT)^(−4) ≤ 1/T. On E1, * ∈ 𝒜_j for all j. If two arms i, * ∈ 𝒜_j have at least n samples each before the test and i passes it, then Δ_i ≤ 4√(Ξ/n).

**E2.** For j = 1 take the pair (𝒦, v) = ([N], v). For 2 ≤ j < B take the pairs (S_j, x) and, if A_j ≠ ∅, (A_j, z), each with its number p of samples per arm. For each pair let U = { i ∈ 𝒦 : |v_i − μ_i| > √(ζ/p) }. E2 is the event that for each of these pairs

 * ∉ U, and |U| < ⌈|𝒦|/q⌉.

Given the past, S_j, A_j and the sample numbers are fixed and the samples are fresh, so each arm is in U with probability at most 2e^(−2ζ). By Markov's inequality one pair fails with probability at most 2e^(−2ζ) + 2e^(−2ζ) q. There are at most 2B ≤ 4Ξ pairs, and 1 + q ≤ 4aΞ + 2 ≤ 4.13 aΞ, so

 P(not E2) ≤ 33.1 aΞ² e^(−2ζ) = 33.1 aΞ² (aΞ)^(−2s−4).

### 13.5 The best arm is kept and the sets have the right size

Let k_j = |𝒦_j|, for 1 ≤ j < B.

**Claim A.** On E1 ∩ E2, * ∈ 𝒦_j for 1 ≤ j < B, and * ∈ S_j for 2 ≤ j ≤ B.

*Proof.* * ∈ 𝒦_1. Let * ∈ 𝒦_j, j < B, and write e = √(ζ/p_j). Since |U| < r, one of the r arms with the largest values, say i, is not in U, so
 y ≤ v_i ≤ μ_i + e ≤ μ_* + e ≤ v_* + 2e.
With * ∈ 𝒜_(j+1) this gives * ∈ S_(j+1). Let j + 1 < B. If 𝒦_(j+1) = S_(j+1) we are done. Otherwise some i ∈ A_(j+1) has z_i > y + 3e. By E1 and (N7), μ_i ≥ z_i − e > y + 2e. So μ_* > y + 2e and v_* ≥ μ_* − e > y. Hence * is one of the r arms with the largest values, and * ∈ A_(j+1) = 𝒦_(j+1). ∎

**Claim B.** On E1 ∩ E2, for 1 ≤ j, j + 1 < B: if 𝒦_(j+1) ≠ {*}, then

 k_(j+1) ≤ 2k_j/q + 8Σ√(ζ/p_j).

If 𝒦_j = {*}, then S_(j+1) = {*} and, if j + 1 < B, 𝒦_(j+1) = {*}.

*Proof.* The last sentence is clear from S_(j+1) ⊂ 𝒦_j and Claim A. We use that at most hΣ arms have 0 < Δ_i ≤ h, since each of them contributes at least 1/h to Σ. Let e = √(ζ/p_j).

*r = 1.* Then U is empty and y = max v ≥ v_* ≥ μ_* − e. An arm i ∈ S_(j+1) has μ_i ≥ v_i − e ≥ y − 3e ≥ μ_* − 4e. So k_(j+1) = |S_(j+1)| ≤ 1 + 4Σe. As 𝒦_(j+1) contains an arm i ≠ *, 1/Σ ≤ Δ_i ≤ 4e, so 1 ≤ 4Σe and k_(j+1) ≤ 8Σe.

*r ≥ 2 and 𝒦_(j+1) = A_(j+1).* Then k_(j+1) ≤ r ≤ 2k_j/q.

*r ≥ 2 and 𝒦_(j+1) = S_(j+1).* We show μ_* ≤ y + 4e. If * is one of the r arms with the largest values, then * ∈ A_(j+1), so z_* ≤ θ_(j+1) and μ_* ≤ z_* + e ≤ y + 4e by E1 and (N7). If not, v_* ≤ y and μ_* ≤ y + e. Now an arm i ∈ S_(j+1) outside U has μ_i ≥ v_i − e ≥ y − 3e ≥ μ_* − 7e. So k_(j+1) ≤ |U| + 1 + 7Σe ≤ r + 7Σe ≤ 2k_j/q + 7Σe. ∎

**Claim C.** On E1 ∩ E2, if 𝒦_j ≠ {*} (1 ≤ j < B), then k_j b_j ≤ 784 a² Σ² ζ. In particular b_j ≤ G_Σ.

*Proof.* Put V_j = k_j b_j and X = aΣ√ζ. V_1 = N b_1 ≤ 4αN² ≤ 16αΣ² ≤ X². Let 𝒦_(j+1) ≠ {*}; then 𝒦_j ≠ {*} by Claim B. By (N5), p_j ≥ b_j/(8k_j) = b_j²/(8V_j) (for j = 1 also, since p_1 ≥ b_1/(2N)). With b_(j+1) ≤ a b_j, Claim B gives

 V_(j+1) ≤ (2a/q) V_j + 8√8 · aΣ√(ζV_j) ≤ 0.181 V_j + 22.63 X √V_j,

because 2a/q ≤ 1/(2Ξ) ≤ 0.181. If V_j ≤ 28² X², the right side is at most (141.91 + 633.64) X² ≤ 784 X². Finally 𝒦_j contains * and another arm, so k_j ≥ 2 and b_j ≤ 392X² = G_Σ. ∎

### 13.6 Regret

**Block 1.** Each arm gets at most b_1/N + 1 ≤ 5α pulls, and Δ_i ≤ 1/Δ_i. The cost is at most 5αΣ. If T < 2N this is the whole regret (at most T/N + 1 ≤ 3 pulls per arm).

**On E1 ∩ E2.** *Safe pulls.* An arm i ≠ * in 𝒜_j, j ≥ 2, has Δ_i ≤ 4√(Ξ/c_(j−1)), since every arm of 𝒜_(j−1) had at least c_(j−1) samples. So c_j ≤ 4a c_(j−1) ≤ 64aΞ/Δ_i². The safe pulls of arm i over all blocks number at most its last target, and the total cost is at most 64aΞ Σ.

*Other pulls* of block j + 1 ≤ B go to S_(j+1) ⊂ 𝒦_j ∩ 𝒜_(j+1). If 𝒦_j = {*} they cost nothing. Otherwise every arm of 𝒦_j, including *, has at least p_j samples, so Δ_i ≤ 4√(Ξ/p_j) for i ∈ S_(j+1). By (N5) and Claim C the cost is at most

 b_(j+1) · 4√(8Ξ V_j)/b_j ≤ 4√8 · 28 · a_(j+1) √Ξ · aΣ√ζ ≤ 317 a a_(j+1) √(ζΞ) Σ,

and b_j ≤ G_Σ. The sum over j is at most 317 a² κ √(ζΞ) Σ.

**On E1 without E2.** Block 1 is covered above. Let j ≥ 2. All pulls of block j go to 𝒜_j, so block j costs at most 4b_j√(Ξ/c_(j−1)), and nothing if 𝒜_j = {*}. Put y_j = b_j² Ξ/(Σ² c_j) for j < B; the cost of block j is at most 4a_j Σ√(y_(j−1)). We show, with n_j the number of i ≤ j with a_i > √(2a),

 y_j ≤ (64aΞ)² a^(n_j) as long as 𝒜_j ≠ {*}.

For j = 1, c_1 ≥ b_1/(2N) and y_1 ≤ 2N b_1 Ξ/Σ² ≤ 32αΞ. For the step, 𝒜_j ≠ {*} contains an arm with 1/Σ ≤ Δ_i ≤ 4√(Ξ/c_(j−1)), so |𝒜_j| ≤ 1 + 4Σ√(Ξ/c_(j−1)) ≤ 8Σ√(Ξ/c_(j−1)) = 8Σ² √(y_(j−1))/b_(j−1). For j < B both terms of the minimum in the definition of c_j are at least 1, so c_j is at least half of one of them.

 (i) If c_j ≥ b_j/(8|𝒜_j|) ≥ b_j b_(j−1)/(64Σ² √(y_(j−1))), then y_j ≤ 64Ξ a_j √(y_(j−1)) ≤ 64aΞ √(y_(j−1)), which is at most (64aΞ)² a^(n_(j−1)/2).

 (ii) If c_j ≥ 2a c_(j−1) (that is, the second term of the minimum is the smaller one), then y_j ≤ (a_j²/(2a)) y_(j−1). The factor is at most 1 if a_j ≤ √(2a), and at most a otherwise, in which case n_j = n_(j−1) + 1.

This proves the bound on y_j, with n_j at most the number s of indices with a_i > √(2a). With at most 2Ξ blocks, the cost of the blocks j ≥ 2 is at most

 2Ξ · 4aΣ · 64aΞ a^(s/2) = 512 a² Ξ² a^(s/2) Σ.

This bound holds pointwise on E1, so the contribution to the regret is at most

 33.1 aΞ² (aΞ)^(−2s−4) · 512 a² Ξ² a^(s/2) Σ ≤ 16948 a³ Ξ⁴ (aΞ)^(−4) Σ = (16948/a) Σ ≤ 2825 Σ.

**Off E1** the regret is at most T with probability at most 1/T, so this costs at most 1. Adding the contributions proves Theorem 6. ∎

### 13.7 Scope

The bound needs a unique best arm (used in Claims B and C and in step 6 through Δ_i ≥ 1/Σ, and in the count of nearly tied arms). The horizon T and the batch lengths must be known, as in Theorem 5. The value of ζ counts all long jumps (see Section 13.1). With many long batches κ grows with their number, and then the bound can be weaker than that of [645]. The constants are not optimized.
