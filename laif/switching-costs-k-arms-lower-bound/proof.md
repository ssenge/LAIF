# Proof: a lower bound with the factor K for bandits with switching costs in the stochastically constrained regime

References: [653] (Theorem 1 gives the upper bound, Theorem 2 a lower bound without the factor K) and [654] (the multi-scale random walk, its Lemmas 1 to 5 and Corollary 1). Numbers refer to the reference list of the root README.

## 1. Setting

K ≥ 2 arms, T ≥ max{K, 6} rounds, losses L_t(x) ∈ [0,1] for arm x in round t, bandit feedback (the player sees L_t(X_t) for the arm X_t it plays), switching cost λ ≥ 0 per switch; i* denotes the arm with the smallest loss. For a player let M′ be the number of switches counted with the first pull as a switch (the first arm is not free in the analysis; the true number of switches is M′ − 1). The cost is R = (Σ_t L_t(X_t) − min_x Σ_t L_t(x)) + λ M′. The regime is stochastically constrained with all gaps ε if L_t(i) − L_t(i*) = ε for every round t and every arm i ≠ i*.

## 2. The sequence and the facts used

σ = 1/(9 log₂ T). The multi-scale random walk: W_0 = 0, W_t = W_{ρ(t)} + ξ_t with ρ(t) = t − 2^(v(t)) (v(t) is the exponent of the lowest set bit of t, so ρ(t) clears that bit), ξ_t i.i.d. N(0, σ²). The best arm χ is uniform on [K], independent of W. Put L′_t(x) = 1/2 + W_t − ε 1{x = χ} and let L_t be L′_t clipped to [0,1]. Q_0 is the law of the player's observations when ε = 0 (all arms equal), Q_i = P(· | χ = i), and F is the σ-algebra of the player's observations. From [654]:

- (F1) The width w of the walk (the largest number of rounds s with ρ-edge crossing a given round t, as defined in [654]) is at most ⌊log₂ T⌋ + 1 ≤ 2 log₂ T.
- (F2) For a deterministic player and every arm i, d_TV^F(Q_0, Q_i) ≤ (ε/(2σ)) √(w E_{Q_0}[M_i]), where M_i is the number of switches to or from arm i (with the convention above the first pull counts; this is a small adaptation of the first claim of Lemma 3 of [654], whose proof gives it), and Σ_i M_i = 2M′ − 1 ≤ 2M′.
- (F3) For ε ≤ 1/6: E[R] ≥ E[R′] − εT/6, where R′ is the cost with the unclipped losses L′ (the term λM′ is the same on both sides).
- (F4) E[R′] ≥ εT/2 − (εT/K) Σ_i d_TV^F(Q_0, Q_i) + λ E[M′].
- (F5) (Lemma 1 of [654] and a union bound) The event B = {1/2 + W_t ∈ [1/6, 5/6] for all t} has probability at least 1 − 1/T, and on B the clipped and unclipped losses agree.

## 3. Theorem

Let K ≥ 2, T ≥ max{K, 6}, 0 < ε ≤ 1/6, λ ≥ 0, and C := ⌊K / (2916 ε² (log₂ T)³)⌋ ≥ 1. For every randomized player there is a deterministic loss sequence with L_t(i) − L_t(i*) = ε for all t and i ≠ i*, on which

 E[loss regret + λ · (number of switches)] ≥ (1/12) min{λC, εT} − (2λ + ε).

## 4. Proof

*Step 0.* A randomized player is a mixture of deterministic players; it suffices to bound the cost of a deterministic player A averaged over (W, χ), and then to pass to a realization (Step 5).

*Step 1 (capping).* Let Ã follow A until A has made C switches (counted as M′), and then keep playing the current arm. Ã is a deterministic player, M̃′ = min{M′_A, C} ≤ C always, and Ã and A play identically on G^c, where G = {M′_A ≥ C}.

*Step 2 (the capped player cannot identify χ).* By (F2), Cauchy-Schwarz and (F1),

 (1/K) Σ_i d_TV^F(Q_0, Q_i) ≤ (ε/(2σ)) √(w · 2 E_{Q_0}[M̃′] / K) ≤ (ε/(2σ)) √(4 log₂ T · C / K) = 9 ε (log₂ T)^(3/2) √(C/K) ≤ 1/6,

since C ≤ K/(2916 ε² (log₂ T)³) and 2916 = 54² = 9² · 36.

*Step 3 (cost of Ã).* By (F4) and Step 2, E[R′_Ã] ≥ εT/2 − εT/6 = εT/3 (the term λE[M̃′] is nonnegative); by (F3), E[R_Ã] ≥ εT/6.

*Step 4 (from Ã to A).* Let p = P(G). On G^c, R_A = R_Ã. On G, R_A ≥ λC (the loss part is nonnegative and M′_A ≥ C) and R_Ã ≤ λC + εT (the loss part is at most εT because the gaps are at most ε after clipping, and M̃′ = C). Hence

 εT/6 ≤ E[R_Ã] ≤ E[R_A 1_{G^c}] + (λC + εT) p, so E[R_A] ≥ E[R_A 1_{G^c}] + λC p ≥ εT/6 − εT p,

and also E[R_A] ≥ λC p. The larger of the two lower bounds is smallest for p = εT/(6(λC + εT)), where both equal (εT/6) λC/(λC + εT) ≥ (1/12) min{λC, εT}. So E[R_A] ≥ (1/12) min{λC, εT} for every p.

*Step 5 (a sequence without clipping).* Always R ≤ (λ + ε) T, and P(B^c) ≤ 1/T by (F5), so E[R | B] ≥ E[R] − (λ + ε). The event B depends on W only, so given B the best arm χ is still uniform and independent of W. On B the losses are unclipped and every gap equals ε. Removing the first pull from the switch count lowers the cost by λ. Averaging over the internal randomness of the player, some realization of (W, χ) in B has cost at least the stated bound. ∎

## 5. Consequences

(a) For λ = 1 and all gaps equal to Δ = ε, the cost of every player is at least (1/12) min{C, ΔT} − 3, which is Ω(min{K/(Δ² log³ T), ΔT}) as soon as min{C, ΔT} ≥ 108. The upper bound of [653] (Theorem 1, valid for λ ≥ √(K/T)) for equal gaps is O(min{K log T/Δ² + K log T/Δ, K^(1/3) T^(2/3)}). Hence for (K/T)^(1/3) √(log₂ T) ≤ Δ ≤ min{1/6, √K/(600 (log₂ T)^(3/2))} (a nonempty range if and only if T ≥ 2.16·10⁸ (log₂ T)⁶/√K and T ≥ 216 K (log₂ T)^(3/2)) the dependence K/Δ² of regret plus switching cost is necessary and sufficient up to a factor of order log⁴ T.

(b) The bound has the factor K that Theorem 2 of [653] (order min{1/Δ², K^(1/3) T^(2/3)}) does not have, and it holds for every player; it is larger than the bound of [653] when K exceeds about (log₂ T)³. For Δ below about (λK/T)^(1/3)/(14.3 log₂ T) the minimum is εT, and the version of [653] for players with a worst-case guarantee remains the relevant one.

(c) Section 6 treats one family of unequal gaps (one near-optimal arm).

## 6. One near-optimal arm and K − 2 arms with a larger gap

**Theorem 2.** Let K ≥ 4, T ≥ max{K, 6}, L = log₂ T, 0 < a ≤ b ≤ 1/6, λ ≥ 0 and C := ⌊(K − 1)/(2916 b² L³)⌋ ≥ 1. For every randomized player there is a deterministic loss sequence with a unique best arm, one suboptimal arm with gap a and K − 2 suboptimal arms with gap b in every round, on which

 E[loss regret + λ · (number of switches)] ≥ (1/4) min{aT, λC} − (2λ + b).

*Proof.* Use the walk W of Section 2 with the unclipped losses L′_t(x) = 1/2 + W_t + d_x, where d_K = a, and for the hidden best arm χ uniform on [K − 1]: d_χ = 0 and d_j = b for j ∈ [K − 1] ∖ {χ}. Q_0 is the law of the observations when d_j = b for all j < K (arm K has d_K = a), and Q_i = P(· | χ = i); then Q_i is Q_0 with arm i shifted by −b. Let A be a deterministic player acting on the clipped losses, and A′ the player acting on the unclipped losses that applies A to their clipped values; a switch count M′ counts the first pull. Let B be the event of (F5); on B clipping does nothing, the gaps are exactly (a, b^(K−2)), and the cost of A is the cost of A′.

(i) The known offsets d_x of Q_0 (not the true d_χ) are removed by a bijection of the observations given the actions (Y_t ↦ Y_t − d_(X_t)), so A′ is equivalent to a deterministic player facing 1/2 + W_t − b 1{X_t = χ}, and (F2) applies with ε = b: d_TV^F(Q_0, Q_i) ≤ (b/(2σ)) √(w E_{Q_0}[M_i]).

(ii) Capping. Let τ be the round in which the switch count M′ of A′ reaches C (if it never does, put Ã = A′). Let Ã play like A′ in the rounds before τ and the arm K in the rounds from τ on. Then M̃′ ≤ C − 1 + 1 = C, Ã is deterministic and its actions are a function of its observations.

(iii) By (F1), Σ_i M_i ≤ 2 M̃′ and concavity, (1/(K−1)) Σ_(i<K) d_TV^F(Q_0, Q_i) ≤ (b/(2σ)) √(4 L C/(K − 1)) = 9 b L^(3/2) √(C/(K − 1)) ≤ 1/6, because C ≤ (K − 1)/(2916 b² L³).

(iv) The loss regret of Ã under Q_i is at least a (T − N_i), where N_i is the number of rounds in which Ã plays arm i (every arm other than i has gap at least a). Under Q_0 the numbers N_i, i < K, sum to at most T, so the average over i of E_{Q_i}[N_i] is at most T/(K − 1) + T/6 ≤ T/2 (K ≥ 4), and the average (over χ) of the expected cost of Ã in the unclipped game is at least aT/2.

(v) Let G = {M′_(A′) ≥ C}, p = P(G), X the expected cost of A′ in the unclipped game. On G^c the two players coincide. On G, the cost of A′ is at least λC plus its loss regret before τ, while the cost of Ã is at most λC plus its loss regret before τ plus aT (from τ on it pays a per round and at most C switches in total); so on G the cost of Ã is at most the cost of A′ plus aT. Hence aT/2 ≤ E[cost of Ã] ≤ X + aT p, that is X ≥ aT/2 − aT p, and X ≥ λC p. The larger of the two bounds is smallest for p = (aT/2)/(aT + λC), where both equal (aT/2) λC/(aT + λC) ≥ (1/4) min{aT, λC}.

(vi) Back to the clipped game. The unclipped regret is at most (b + λ)T always and the two costs agree on B, so E[cost of A on B] ≥ X − (b + λ) P(B^c) T ≥ X − (b + λ) by (F5); conditioning on B (it depends on W only, so χ stays uniform and independent), removing the first pull from the switch count (−λ) and passing to a realization of (W, χ) in B as in Step 5 give the claim. ∎

*Remarks.* (a) For a = b this is the bound of Section 3 with K − 1 in place of K (and the constant 1/4 in place of 1/12). (b) The loss sequence has a safe near-optimal arm K: failing to find the best arm costs only aT, which is why the minimum contains aT and not bT. (c) For comparison with the upper bound of [653] at this profile, the switching term of [653] is of order λ log T (1/a² + (K − 2)/(a b)), that is λ K log T/(a b) when K a ≳ b. A player that is not required to be best-of-both-worlds can keep its pseudo-regret plus switching cost at order log(KT) (1/a + K/b + λ (1/a² + K/b²)) on oblivious stochastically constrained sequences (random-order block elimination; sketch only, not proved here), and Theorem 2 shows that the term λK/b² cannot be removed for any player. The statement for players with the adversarial guarantee of [653] (Open Question 1 there) is not decided here.
