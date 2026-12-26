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

(a) For λ = 1 and all gaps equal to Δ = ε, the cost of every player is at least (1/12) min{C, ΔT} − 3, which is Ω(min{K/(Δ² log³ T), ΔT}) as soon as min{C, ΔT} ≥ 108. The upper bound of [653] (Theorem 1, valid for λ ≥ √(K/T)) for equal gaps is O(min{K log T/Δ² + K log T/Δ, K^(1/3) T^(2/3)}). Hence for (K/T)^(1/3) √(log₂ T) ≤ Δ ≤ √K/(600 (log₂ T)^(3/2)) (a nonempty range once T ≥ 2.2·10⁸ √K (log₂ T)⁶) the dependence K/Δ² of regret plus switching cost is necessary and sufficient up to a factor of order log⁴ T.

(b) The bound has the factor K that Theorem 2 of [653] (order min{1/Δ², K^(1/3) T^(2/3)}) does not have, and it holds for every player; it is larger than the bound of [653] when K exceeds about (log₂ T)³. For Δ below about (λK/T)^(1/3) the minimum is εT, and the version of [653] for players with a worst-case guarantee remains the relevant one.

(c) The bound is for a family of sequences with equal gaps; unequal gaps are not treated here.
